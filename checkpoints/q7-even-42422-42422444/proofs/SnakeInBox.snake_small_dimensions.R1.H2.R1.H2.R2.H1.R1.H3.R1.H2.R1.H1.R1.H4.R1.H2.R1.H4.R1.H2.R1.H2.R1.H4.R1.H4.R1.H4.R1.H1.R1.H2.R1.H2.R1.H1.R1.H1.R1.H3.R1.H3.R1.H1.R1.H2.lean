import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s36065 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3309861) (lf 155653) (lf 155653)) (node (lf 12013838499) (lf 11275272232) (lf 12013838499) (lf 12013838499)) (node (lf 5033746499) (lf 1071967769841221706) (lf 5033746499) (lf 5033746499)) (node (lf 1843297) (lf 7453340386469849055280) (lf 1843297) (lf 1843297))) (node (node (lf 385055) (lf 3490135) (lf 385055) (lf 385055)) (node (lf 96768366002340) (lf 117659824472116) (lf 96768366002340) (lf 96768366002340)) (node (lf 120410282221763) (lf 6051198665889813790732) (lf 120410282221763) (lf 120410282221763)) (lf 59930565173291)) (node (node (lf 117110136283283) (lf 12080021515) (lf 117110136283283) (lf 117110136283283)) (node (lf 16040452263) (lf 12483231802) (lf 16040452263) (lf 16040452263)) (node (lf 123709085556881) (lf 792714904183635988) (lf 123709085556881) (lf 123709085556881)) (lf 7584210993)) (node (node (lf 120407060603027) (lf 6346436651858344083484) (lf 120407060603027) (lf 120407060603027)) (node (lf 135801968320663) (lf 1008922872817385556) (lf 135801968320663) (lf 135801968320663)) (node (lf 48934106603545) (lf 7453250305681208459296) (lf 48934106603545) (lf 48934106603545)) (lf 140204310388927))) (node (node (node (lf 2483101701) (lf 3178801) (lf 2483101701) (lf 2483101701)) (node (lf 11611185315) (lf 1008898683561574440) (lf 11611185315) (lf 11611185315)) (node (lf 117111747289283) (lf 5903633718300100444168) (lf 117111747289283) (lf 117111747289283)) (node (lf 6913024067) (lf 8781532989073698357310) (lf 6913024067) (lf 6913024067))) (node (node (lf 2214731785) (lf 3490145) (lf 2214731785) (lf 2214731785)) (node (lf 129205167038635) (lf 8265105214304626065460) (lf 129205167038635) (lf 129205167038635)) (node (lf 12249124497688531386380) (lf 7674539165976971395084) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 7584194667)) (node (node (lf 100615582834835) (lf 1144034160575987719) (lf 100615582834835) (lf 100615582834835)) (node (lf 132503030833297) (lf 13691191372) (lf 132503030833297) (lf 132503030833297)) (node (lf 6107586627) (lf 8191048005539336503318) (lf 6107586627) (lf 6107586627)) (lf 1007699)) (node (node (lf 88521223397525) (lf 117658213859356) (lf 88521223397525) (lf 88521223397525)) (node (lf 8120508441) (lf 9371981937213971415130) (lf 8120508441) (lf 8120508441)) (node (lf 8120901657) (lf 1071944679627096096) (lf 8120901657) (lf 8120901657)) (lf 3383707))) (node (node (node (lf 1122313) (lf 3506491) (lf 1122313) (lf 1122313)) (node (lf 127005875298467) (lf 8633895976193365557292) (lf 127005875298467) (lf 127005875298467)) (node (lf 1035945575395639430) (lf 7453232278088559411208) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 6913024039) (lf 8191291226307494019142) (lf 6913024039) (lf 6913024039))) (node (node (lf 7674638256168252833928) (lf 3359091) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 59926672416781) (lf 102266795671606) (lf 59926672416781) (lf 59926672416781)) (node (lf 5302214727) (lf 7453340366678639755276) (lf 5302214727) (lf 5302214727)) (lf 69826438291535)) (node (node (lf 1677910025) (lf 810731503863889944) (lf 1677910025) (lf 1677910025)) (node (lf 12550856883) (lf 14630715482) (lf 12550856883) (lf 12550856883)) (node (lf 12544308436063486509076) (lf 909809594007109654) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 8523817079)) (node (node (lf 6375596059) (lf 6641602578033813061672) (lf 6375596059) (lf 6375596059)) (node (lf 105015911276699) (lf 909801899774525448) (lf 105015911276699) (lf 105015911276699)) (node (lf 120410617757850) (lf 7453250308979743342630) (lf 120410617757850) (lf 120410617757850)) (lf 3326223))) (node (node (node (lf 81000833945388945089052676) (lf 3293515) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 335911) (lf 981879284820557868) (lf 335911) (lf 335911)) (node (lf 729157) (lf 7674728314962298044424) (lf 729157) (lf 729157)) (lf 1108016365720846502)) (node (node (lf 1220629) (lf 3359103) (lf 1220629) (lf 1220629)) (node (lf 4228259887) (lf 8486457137089800208438) (lf 4228259887) (lf 4228259887)) (node (lf 16040845519) (lf 675621313871790100) (lf 16040845519) (lf 16040845519)) (lf 140203773485287)) (node (node (lf 720660063086346376) (lf 8043735262827291246616) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 3691405351) (lf 963882478497087564) (lf 3691405351) (lf 3691405351)) (node (lf 103367511432038939215052822) (lf 855768597501820954) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 1144050110474928310)) (node (node (lf 123705863905425) (lf 7527091329569755938856) (lf 123705863905425) (lf 123705863905425)) (node (lf 11732412989545260630046) (lf 936836691275677728) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 105785658223678075989245982) (lf 936839987864404006) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3326235)))) (node (node (node (node (lf 286739) (lf 3260711) (lf 286739) (lf 286739)) (node (lf 15235080355) (lf 7896161319033439420456) (lf 15235080355) (lf 15235080355)) (node (lf 13624713411) (lf 1071978764957499486) (lf 13624713411) (lf 13624713411)) (node (lf 53332287299617) (lf 882802289893998640) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 1187975) (lf 3473755) (lf 1187975) (lf 1187975)) (node (lf 1400875) (lf 128654940913716) (lf 1400875) (lf 1400875)) (node (lf 129207314800843) (lf 7010429357724455305228) (lf 129207314800843) (lf 129207314800843)) (lf 109412288176133265261609034)) (node (node (lf 810733705035423890) (lf 12483354682) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 62125695672361) (lf 9371900854828492554298) (lf 62125695672361) (lf 62125695672361)) (node (lf 1008921229322190992) (lf 882786896731209748) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 13577312605488510795824)) (node (node (lf 119859250954395) (lf 8633832917002489233436) (lf 119859250954395) (lf 119859250954395)) (node (lf 1107986125593821334) (lf 1080980466855444564) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 8120901719) (lf 7453340377673756033056) (lf 8120901719) (lf 8120901719)) (lf 140204243140798))) (node (node (node (lf 4630618117) (lf 3309873) (lf 4630618117) (lf 4630618117)) (node (lf 12148121765) (lf 9371981909726180720680) (lf 12148121765) (lf 12148121765)) (node (lf 116561924366530) (lf 7453178234893030866952) (lf 116561924366530) (lf 116561924366530)) (node (lf 1859747) (lf 909831584239665214) (lf 1859747) (lf 1859747))) (node (node (lf 5436088337) (lf 3359083) (lf 5436088337) (lf 5436088337)) (node (lf 1053937981860438178) (lf 981883682867068980) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 114912724082829) (lf 7674566187574735667212) (lf 114912724082829) (lf 114912724082829)) (lf 7584194605)) (node (node (lf 819738705199775878) (lf 8486204919017992585240) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 8855234388183685070992) (lf 123159530176596) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14295916691) (lf 7453223278585886048278) (lf 14295916691) (lf 14295916691)) (lf 111830139851395718072385586)) (node (node (lf 10537361549) (lf 131951865233436) (lf 10537361549) (lf 10537361549)) (node (lf 1405189057927249944) (lf 1144034160576233562) (lf 1405189057927249944) (lf 1405189057927249944)) (node (lf 52232909840411) (lf 765702102512386084) (lf 52232909840411) (lf 52232909840411)) (lf 3260681))) (node (node (node (lf 756688309946753158) (lf 3244351) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 8486322021408760414342) (lf 126455380754476) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 5973270597) (lf 7010555456314998652936) (lf 5973270597) (lf 5973270597)) (node (lf 6912794663) (lf 1071967769371279434) (lf 6912794663) (lf 6912794663))) (node (node (lf 1812127763) (lf 3539315) (lf 1812127763) (lf 1812127763)) (node (lf 97318390292645) (lf 116560447045686) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449731143) (lf 882782498684698636) (lf 7449731143) (lf 7449731143)) (lf 110621361578709332567638062)) (node (node (lf 2214797333) (lf 8633913979596758794264) (lf 2214797333) (lf 2214797333)) (node (lf 12550824083) (lf 15033368672) (lf 12550824083) (lf 12550824083)) (node (lf 117112082825364) (lf 7453205266386399789082) (lf 117112082825364) (lf 117112082825364)) (lf 8523800679)) (node (node (lf 1318945) (lf 8264916056523206393896) (lf 1318945) (lf 1318945)) (node (lf 1532077) (lf 792710508083281932) (lf 1532077) (lf 1532077)) (node (lf 53332690034767) (lf 7453340380972290916390) (lf 53332690034767) (lf 53332690034767)) (lf 3293461))) (node (node (node (lf 112711552868493) (lf 3490125) (lf 112711552868493) (lf 112711552868493)) (node (lf 3288670245) (lf 9371981911925203976236) (lf 3288670245) (lf 3288670245)) (node (lf 5973352457) (lf 891787498916200456) (lf 5973352457) (lf 5973352457)) (lf 9076870067985174806694)) (node (node (lf 46731190542357) (lf 3506559) (lf 46731190542357) (lf 46731190542357)) (node (lf 7449468971) (lf 981884782378696758) (lf 7449468971) (lf 7449468971)) (node (lf 6510223439) (lf 693635712381304852) (lf 6510223439) (lf 6510223439)) (lf 140203773485231)) (node (node (lf 87971199090824) (lf 8043744270026546003992) (lf 87971199090824) (lf 87971199090824)) (node (lf 3691307031) (lf 1035940072535146572) (lf 3691307031) (lf 3691307031)) (node (lf 122609976533143) (lf 891797394520850458) (lf 122609976533143) (lf 122609976533143)) (lf 1007723)) (node (node (lf 123156108116112) (lf 102265856147496) (lf 123156108116112) (lf 123156108116112)) (node (lf 105015911309487) (lf 909818392046288934) (lf 105015911309487) (lf 105015911309487)) (node (lf 123710025162959) (lf 7453340383171314171946) (lf 123710025162959) (lf 123710025162959)) (lf 3473693)))) (node (node (node (node (lf 1335431) (lf 3195179) (lf 1335431) (lf 1335431)) (node (lf 1351717) (lf 8265105207707556298792) (lf 1351717) (lf 1351717)) (node (lf 14161600707) (lf 7453115184498247565320) (lf 14161600707) (lf 14161600707)) (node (lf 1585320401054597152) (lf 7674755358550294872112) (lf 1585320401054597152) (lf 1585320401054597152))) (node (node (lf 1695879) (lf 3211615) (lf 1695879) (lf 1695879)) (node (lf 90067113590792198824411146) (lf 8633995059783214399540) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1053962173398221003) (lf 7674512144379207122956) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 131407411962059)) (node (node (lf 954862087519273109) (lf 15033491552) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 91882494582086001678942224) (lf 9371927876426256826426) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1080987069898653840) (lf 909808494495481876) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 132507124760752)) (node (node (lf 18143888236565) (lf 98966515908636) (lf 18143888236565) (lf 18143888236565)) (node (lf 3691421721) (lf 1008923972329013334) (lf 3691421721) (lf 3691421721)) (node (lf 66526963769429) (lf 882793493800976416) (lf 66526963769429) (lf 66526963769429)) (lf 3187075))) (node (node (node (lf 73735) (lf 3522869) (lf 73735) (lf 73735)) (node (lf 88859811120682653817520134) (lf 1144006672785539112) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 6912925767) (lf 6125057697579801018376) (lf 6912925767) (lf 6912925767)) (node (lf 15772442819) (lf 8781587032269226901566) (lf 15772442819) (lf 15772442819))) (node (node (lf 11879456909) (lf 3244399) (lf 11879456909) (lf 11879456909)) (node (lf 1417261) (lf 8634112153373526245428) (lf 1417261) (lf 1417261)) (node (lf 114362968260748) (lf 7453232280287582666764) (lf 114362968260748) (lf 114362968260748)) (lf 69826572574827)) (node (node (lf 963870385950048390) (lf 7895963151853741735960) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1466419) (lf 14228062292) (lf 1466419) (lf 1466419)) (node (lf 14698569923) (lf 765694405930991638) (lf 14698569923) (lf 14698569923)) (lf 1859795)) (node (node (lf 10537312397) (lf 8486457122796149047324) (lf 10537312397) (lf 10537312397)) (node (lf 11585104751532957909034) (lf 1144037459111116896) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 12765696389844702937114) (lf 7453367401470543560740) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3244301))) (node (node (node (lf 106507) (lf 3547567) (lf 106507) (lf 106507)) (node (lf 26940786663461) (lf 7822338316140471222316) (lf 26940786663461) (lf 26940786663461)) (node (lf 663623) (lf 7674638242969750470664) (lf 663623) (lf 663623)) (lf 131407143526599)) (node (node (lf 12013707411) (lf 3219847) (lf 12013707411) (lf 12013707411)) (node (lf 11879686309) (lf 126456051843126) (lf 11879686309) (lf 11879686309)) (node (lf 14027448519) (lf 909804096448970764) (lf 14027448519) (lf 14027448519)) (lf 140203907735787)) (node (node (lf 2214797321) (lf 119856968712216) (lf 2214797321) (lf 2214797321)) (node (lf 3557072917) (lf 15436021862) (lf 3557072917) (lf 3557072917)) (node (lf 48934106587159) (lf 738675007189975066) (lf 48934106587159) (lf 48934106587159)) (lf 7986798647)) (node (node (lf 53328528777233) (lf 6862999535715749363752) (lf 53328528777233) (lf 53328528777233)) (node (lf 1417373) (lf 82471224541206) (lf 1417373) (lf 1417373)) (node (lf 69825498701911) (lf 7453376409769309945894) (lf 69825498701911) (lf 69825498701911)) (lf 3277079))) (node (node (node (lf 918828892453732493) (lf 3391829) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 401449) (lf 1144008871808794668) (lf 401449) (lf 401449)) (node (lf 58829174317131) (lf 8191264170624869285896) (lf 58829174317131) (lf 58829174317131)) (lf 991335)) (node (node (lf 46732801122309) (lf 954846692946640920) (lf 46732801122309) (lf 46732801122309)) (node (lf 11879702699) (lf 1053942376416755766) (lf 11879702699) (lf 11879702699)) (node (lf 62128917192781) (lf 720657310145576980) (lf 62128917192781) (lf 62128917192781)) (lf 9372026984762366017710)) (node (node (lf 50031738724379) (lf 8265123213309972791320) (lf 50031738724379) (lf 50031738724379)) (node (lf 30239992635415) (lf 1144026463994839116) (lf 30239992635415) (lf 30239992635415)) (node (lf 999917328870719638) (lf 8781559990880253329434) (lf 999917328870719638) (lf 999917328870719638)) (lf 2089087)) (node (node (lf 2885984291) (lf 112161460944936) (lf 2885984291) (lf 2885984291)) (node (lf 105015844192430) (lf 909820591472197674) (lf 105015844192430) (lf 105015844192430)) (node (lf 140202699612375) (lf 7453376411968333201450) (lf 140202699612375) (lf 140202699612375)) (lf 3211553)))) (node (node (node (node (lf 1597603) (lf 3326251) (lf 1597603) (lf 1597603)) (node (lf 10773096719422698307588) (lf 8634058103580927934504) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 8338874188302428700867) (lf 5903624711100845686792) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123709957996704) (lf 936845485422542896) (lf 123709957996704) (lf 123709957996704))) (node (node (lf 1140957193) (lf 3342687) (lf 1140957193) (lf 1140957193)) (node (lf 90068884532267569981440010) (lf 8486457135990288580660) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 44535388921869) (lf 7453160222693544607756) (lf 44535388921869) (lf 44535388921869)) (lf 130857656139978)) (node (node (lf 84023517438318590189256710) (lf 16107233392) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 132503030849709) (lf 1080966173204283450) (lf 132503030849709) (lf 132503030849709)) (node (lf 5704933443) (lf 1071938082557329428) (lf 5704933443) (lf 5704933443)) (lf 1007735)) (node (node (lf 1279039888305635348) (lf 100066027552796) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 8120623129) (lf 1080981566367072342) (lf 8120623129) (lf 8120623129)) (node (lf 66526426865689) (lf 909815091565248544) (lf 66526426865689) (lf 66526426865689)) (lf 3293443))) (node (node (node (lf 1122439) (lf 3359035) (lf 1122439) (lf 1122439)) (node (lf 100617059377319) (lf 810742498980167724) (lf 100617059377319) (lf 100617059377319)) (node (lf 127008023044291) (lf 6494001586253917896712) (lf 127008023044291) (lf 127008023044291)) (node (lf 1851556) (lf 891820484265033796) (lf 1851556) (lf 1851556))) (node (node (lf 14026940553) (lf 3342703) (lf 14026940553) (lf 14026940553)) (node (lf 24741897609229) (lf 1053941276905127988) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436465227) (lf 7305703363693911605260) (lf 5436465227) (lf 5436465227)) (lf 69826572574767)) (node (node (lf 1677910037) (lf 6862999526919656341528) (lf 1677910037) (lf 1677910037)) (node (lf 12282405043) (lf 126458199326806) (lf 12282405043) (lf 12282405043)) (node (lf 48933972254741) (lf 855766398478565398) (lf 48933972254741) (lf 48933972254741)) (lf 991349)) (node (node (lf 4228128799) (lf 1035913684256079900) (lf 4228128799) (lf 4228128799)) (node (lf 12819325083) (lf 1080992561483350122) (lf 12819325083) (lf 12819325083)) (node (lf 122610245001371) (lf 909817290588504100) (lf 122610245001371) (lf 122610245001371)) (lf 3211535))) (node (node (node (lf 1155085) (lf 3260743) (lf 1155085) (lf 1155085)) (node (lf 3288670247) (lf 8634031084182186917932) (lf 3288670247) (lf 3288670247)) (node (lf 581641) (lf 855758701897170952) (lf 581641) (lf 581641)) (lf 135805726941351)) (node (node (lf 14161207443) (lf 3441021) (lf 14161207443) (lf 14161207443)) (node (lf 792728653582860428) (lf 139650191573046) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14966972619) (lf 999876089399148556) (lf 14966972619) (lf 14966972619)) (lf 132507192058063)) (node (node (lf 88520954929301) (lf 131951596797976) (lf 88520954929301) (lf 88520954929301)) (node (lf 99517816152213) (lf 16107110512) (lf 99517816152213) (lf 99517816152213)) (node (lf 52232641372183) (lf 765696604954247194) (lf 52232641372183) (lf 52232641372183)) (lf 17114783927)) (node (node (lf 10625756950164884619280) (lf 810740299956912168) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 34638576148511) (lf 84670247796762) (lf 34638576148511) (lf 34638576148511)) (node (lf 69825364451407) (lf 7674755353052736733222) (lf 69825364451407) (lf 69825364451407)) (lf 3195163))) (node (node (node (lf 385041) (lf 3539285) (lf 385041) (lf 385041)) (node (lf 92919941079177) (lf 7822257255745224917044) (lf 92919941079177) (lf 92919941079177)) (node (lf 99740291233317385788735498) (lf 999873890375893000) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 991273)) (node (node (lf 86321931657363) (lf 11275395112) (lf 86321931657363) (lf 86321931657363)) (node (lf 11745452199) (lf 123157785346106) (lf 11745452199) (lf 11745452199)) (node (lf 123709085573325) (lf 747678907909849108) (lf 123709085573325) (lf 123709085573325)) (lf 9372022478413690945710)) (node (node (lf 85232590831888008332066826) (lf 9371954879332323426328) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105015642841239) (lf 963886876543598676) (lf 105015642841239) (lf 105015642841239)) (node (lf 9076798001593970114710) (lf 7453223284083444187168) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 14093884496544902529086)) (node (node (lf 3422904355) (lf 123156577386536) (lf 3422904355) (lf 3422904355)) (node (lf 1144019321196298414) (lf 909831586588475454) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 1144037465621479638) (lf 909820589123387434) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3178789))))) (node (node (node (node (node (lf 286725) (lf 3162407) (lf 286725) (lf 286725)) (node (lf 15235063971) (lf 139649252048936) (lf 15235063971) (lf 15235063971)) (node (lf 6644359235) (lf 114357464399952) (lf 6644359235) (lf 6644359235)) (node (lf 53332690018385) (lf 855780692129726512) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 647199) (lf 3359067) (lf 647199) (lf 647199)) (node (lf 92919873962120) (lf 119858847760436) (lf 92919873962120) (lf 92919873962120)) (node (lf 129206375243971) (lf 6124985642184786214924) (lf 129206375243971) (lf 129206375243971)) (lf 59930564976683)) (node (node (lf 117108525703317) (lf 954862086109429812) (lf 117108525703317) (lf 117108525703317)) (node (lf 16040583343) (lf 139650460008506) (lf 16040583343) (lf 16040583343)) (node (lf 132505178579089) (lf 7453340371076686266388) (lf 132505178579089) (lf 132505178579089)) (lf 62129856716849)) (node (node (lf 120409073868947) (lf 6715371533333206204444) (lf 120409073868947) (lf 120409073868947)) (node (lf 855784546461073558) (lf 9371954912317672259668) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 6510288983) (lf 765699903489130528) (lf 6510288983) (lf 6510288983)) (lf 140203773386943))) (node (node (node (lf 4630585349) (lf 3211569) (lf 4630585349) (lf 4630585349)) (node (lf 12148056227) (lf 8634112146776456478760) (lf 12148056227) (lf 12148056227)) (node (lf 13758931139) (lf 7453160220494521352200) (lf 13758931139) (lf 13758931139)) (node (lf 1892579) (lf 7453376422963449479230) (lf 1892579) (lf 1892579))) (node (node (lf 3288473609) (lf 3514795) (lf 3288473609) (lf 3288473609)) (node (lf 129205167055019) (lf 963869284357554228) (lf 129205167055019) (lf 129205167055019)) (node (lf 12249124496039062568972) (lf 693631314334793740) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 7315742797)) (node (node (lf 118207768879251) (lf 6198808653873847435288) (lf 118207768879251) (lf 118207768879251)) (node (lf 132503030800529) (lf 139651667968076) (lf 132503030800529) (lf 132503030800529)) (node (lf 14430150867) (lf 7453205264187376533526) (lf 14430150867) (lf 14430150867)) (lf 1007667)) (node (node (lf 88521223397517) (lf 123155772080156) (lf 88521223397517) (lf 88521223397517)) (node (lf 1405152774043533336) (lf 1053962167626055770) (lf 1405152774043533336) (lf 1405152774043533336)) (node (lf 1794139) (lf 6494001601647080685604) (lf 1794139) (lf 1794139)) (lf 3178761))) (node (node (node (lf 2751668233) (lf 3522875) (lf 2751668233) (lf 2751668233)) (node (lf 127005875364007) (lf 112161729380396) (lf 127005875364007) (lf 127005875364007)) (node (lf 1035945575865442438) (lf 7674593206973476683784) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 7449927751) (lf 999907975236354118) (lf 7449927751) (lf 7449927751))) (node (node (lf 1204243) (lf 3424627) (lf 1204243) (lf 1204243)) (node (lf 11068532859376786292772) (lf 8633913996089433210934) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 6375989323) (lf 855760900920426508) (lf 6375989323) (lf 6375989323)) (lf 69826438291503)) (node (node (lf 48929945346057) (lf 100065759117336) (lf 48929945346057) (lf 48929945346057)) (node (lf 12282388643) (lf 139652607492186) (lf 12282388643) (lf 12282388643)) (node (lf 117112149942421) (lf 936831191771381782) (lf 117112149942421) (lf 117112149942421)) (lf 8121147495)) (node (node (lf 4228112407) (lf 6715389554328785485864) (lf 4228112407) (lf 4228112407)) (node (lf 105015911211163) (lf 666609718516678668) (lf 105015911211163) (lf 105015911211163)) (node (lf 999919527894007962) (lf 7453277330577507614758) (lf 999919527894007962) (lf 999919527894007962)) (lf 3178773))) (node (node (node (lf 81000834017446539126980612) (lf 3342667) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 2751782921) (lf 8486511174787770613804) (lf 2751782921) (lf 2751782921)) (node (lf 5973254153) (lf 882780299661443080) (lf 5973254153) (lf 5973254153)) (lf 1071983720075411622)) (node (node (lf 15944596496403) (lf 3383707) (lf 15944596496403) (lf 15944596496403)) (node (lf 7449485359) (lf 954863184614424630) (lf 7449485359) (lf 7449485359)) (node (lf 1712209) (lf 6125012668180596998164) (lf 1712209) (lf 1712209)) (lf 131407411994831)) (node (node (lf 87971199107220) (lf 8265096191712208519192) (lf 87971199107220) (lf 87971199107220)) (node (lf 3691405335) (lf 8634058123372137234508) (lf 3691405335) (lf 3691405335)) (node (lf 122609976631495) (lf 8191210137324945391642) (lf 122609976631495) (lf 122609976631495)) (lf 991351)) (node (node (lf 88521156264080) (lf 8264961092519480180776) (lf 88521156264080) (lf 88521156264080)) (node (lf 11732696719070832476190) (lf 87968782680096) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 123710025195735) (lf 999890383050309670) (lf 123710025195735) (lf 123710025195735)) (lf 3375389)))) (node (node (node (node (lf 548899) (lf 3309863) (lf 548899) (lf 548899)) (node (lf 12013887651) (lf 8265096200508301541416) (lf 12013887651) (lf 12013887651)) (node (lf 14161584323) (lf 5460866824533992112136) (lf 14161584323) (lf 14161584323)) (node (lf 1585320401457315920) (lf 7453376415266868084784) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 1433745) (lf 3490139) (lf 1433745) (lf 1433745)) (node (lf 32438747504683) (lf 131953475846196) (lf 32438747504683) (lf 32438747504683)) (node (lf 129207314768067) (lf 7231790286609372577804) (lf 129207314768067) (lf 129207314768067)) (lf 109412288176133265261609002)) (node (node (lf 954848893111279762) (lf 14227767303) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 62125695672337) (lf 963872582892437562) (lf 62125695672337) (lf 62125695672337)) (node (lf 1080978823360118928) (lf 7453376399873705295892) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 132507191877809)) (node (node (lf 981886983818403986) (lf 756690507358601244) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1107989974220062870) (lf 1144030862041350228) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 5973401625) (lf 855771896036704288) (lf 5973401625) (lf 5973401625)) (lf 140203706269886))) (node (node (node (lf 2483200005) (lf 3375413) (lf 2483200005) (lf 2483200005)) (node (lf 810742502202319010) (lf 1053934679835361320) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 1630279) (lf 693629115311538184) (lf 1630279) (lf 1630279)) (node (lf 15772475619) (lf 8191264200311683235902) (lf 15772475619) (lf 15772475619))) (node (node (lf 5436219409) (lf 3391851) (lf 5436219409) (lf 5436219409)) (node (lf 1053944579064430763) (lf 9371927873127721943092) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 112713566560397) (lf 720652912099065868) (lf 112713566560397) (lf 112713566560397)) (lf 7315497005)) (node (node (lf 963853893275631750) (lf 8855139800492854706200) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1080961229026328720) (lf 126458065109076) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14698602707) (lf 738672808166719510) (lf 14698602707) (lf 14698602707)) (lf 2023651)) (node (node (lf 88521223348365) (lf 10469965852) (lf 88521223348365) (lf 88521223348365)) (node (lf 1531963) (lf 1035951067651424352) (lf 1531963) (lf 1531963)) (node (lf 50033349713947) (lf 792723700276658212) (lf 50033349713947) (lf 50033349713947)) (lf 3293449))) (node (node (node (lf 83572548509830) (lf 3277119) (lf 83572548509830) (lf 83572548509830)) (node (lf 8486322024707362447494) (lf 128654404042796) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 581701) (lf 7231916385199915925512) (lf 581701) (lf 581701)) (node (lf 56631493189671) (lf 999913472794493008) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 5570256915) (lf 3252619) (lf 5570256915) (lf 5570256915)) (node (lf 11879686315) (lf 117659958689846) (lf 11879686315) (lf 11879686315)) (node (lf 7449862223) (lf 7453376395475658784780) (lf 7449862223) (lf 7449862223)) (lf 110621361578709332299202606)) (node (node (lf 1677893641) (lf 112160387203096) (lf 1677893641) (lf 1677893641)) (node (lf 6863008549520194945170) (lf 139653010145376) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 117112082825364) (lf 7674566195271317061658) (lf 117112082825364) (lf 117112082825364)) (lf 8523800663)) (node (node (lf 18144022470681) (lf 8486276985408123666472) (lf 18144022470681) (lf 18144022470681)) (node (lf 1532061) (lf 909804098395127820) (lf 1532061) (lf 1532061)) (node (lf 69825498701915) (lf 7305793449980110340134) (lf 69825498701915) (lf 69825498701915)) (lf 3162391))) (node (node (node (lf 94568470151309) (lf 3408207) (lf 94568470151309) (lf 94568470151309)) (node (lf 335909) (lf 1053936878858616876) (lf 335909) (lf 335909)) (node (lf 663561) (lf 8191246156226359771144) (lf 663561) (lf 663561)) (lf 8121098343)) (node (node (lf 46732801155093) (lf 3539327) (lf 46732801155093) (lf 46732801155093)) (node (lf 4228243495) (lf 1008906380142968886) (lf 4228243495) (lf 4228243495)) (node (lf 62128917192783) (lf 6125039689778361270292) (lf 62128917192783) (lf 62128917192783)) (lf 140203773452495)) (node (node (lf 1269787) (lf 8265105198911463276568) (lf 1269787) (lf 1269787)) (node (lf 7986405415) (lf 1053954471044661324) (lf 7986405415) (lf 7986405415)) (node (lf 135804653068439) (lf 7674755346455666966554) (lf 135804653068439) (lf 135804653068439)) (lf 1007707)) (node (node (lf 123156108083344) (lf 8043618178033072422952) (lf 123156108083344) (lf 123156108083344)) (node (lf 140200551866551) (lf 909818392448942118) (lf 140200551866551) (lf 140200551866551)) (node (lf 140202833862871) (lf 855777393594843178) (lf 140202833862871) (lf 140202833862871)) (lf 3490077)))) (node (node (node (node (lf 1597575) (lf 3244331) (lf 1597575) (lf 1597575)) (node (lf 29139809902627) (lf 8486466136592473571368) (lf 29139809902627) (lf 29139809902627)) (node (lf 15235342531) (lf 630578720528236552) (lf 15235342531) (lf 15235342531)) (node (lf 123710025113761) (lf 909823887658270768) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 1695919) (lf 3244383) (lf 1695919) (lf 1695919)) (node (lf 90068884478223274941366282) (lf 918833288083767348) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1053962173263995074) (lf 666609716570521612) (lf 1053962173263995074) (lf 1053962173263995074)) (lf 131407411962027)) (node (node (lf 1237015) (lf 15436144742) (lf 1237015) (lf 1237015)) (node (lf 11216124826914795126800) (lf 1008908579166224442) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1728595) (lf 8781559987581718446100) (lf 1728595) (lf 1728595)) (lf 132507124760752)) (node (node (lf 18143888236557) (lf 8043591149838238384156) (lf 18143888236557) (lf 18143888236557)) (node (lf 8120623157) (lf 1035945570093285462) (lf 8120623157) (lf 8120623157)) (node (lf 53332287332377) (lf 7453376406470775062560) (lf 53332287332377) (lf 53332287332377)) (lf 3195139))) (node (node (node (lf 188423) (lf 3178809) (lf 188423) (lf 188423)) (node (lf 88859811120685952419553286) (lf 98967589650476) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 56630151012419) (lf 6493992579054663139336) (lf 56630151012419) (lf 56630151012419)) (node (lf 15772442787) (lf 999903577189843006) (lf 15772442787) (lf 15772442787))) (node (node (lf 14026940557) (lf 3260783) (lf 14026940557) (lf 14026940557)) (node (lf 26941055131685) (lf 8855473082258443518004) (lf 26941055131685) (lf 26941055131685)) (node (lf 112713499443340) (lf 747674509863337996) (lf 112713499443340) (lf 112713499443340)) (lf 69826572574823)) (node (node (lf 1253401) (lf 8486258962213521129496) (lf 1253401) (lf 1253401)) (node (lf 3691421747) (lf 139652204838996) (lf 3691421747) (lf 3691421747)) (node (lf 14698569875) (lf 7453277321781414592534) (lf 14698569875) (lf 14698569875)) (lf 1859763)) (node (node (lf 720662262378037388) (lf 954848890963263516) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 11585104751532957909018) (lf 1053968764695822438) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 12765696388194831515674) (lf 7453376408669798318116) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3260685))) (node (node (node (lf 221195) (lf 3457347) (lf 221195) (lf 221195)) (node (lf 2751782949) (lf 918828890037256236) (lf 2751782949) (lf 2751782949)) (node (lf 5436399625) (lf 792708307113869320) (lf 5436399625) (lf 5436399625)) (lf 131407143526567)) (node (node (lf 14161191059) (lf 3375485) (lf 14161191059) (lf 14161191059)) (node (lf 97318390243469) (lf 128655075131446) (lf 97318390243469) (lf 97318390243469)) (node (lf 14966989007) (lf 8191264172823892541452) (lf 14966989007) (lf 14966989007)) (lf 132507192090831)) (node (node (lf 48930482233353) (lf 123155503644696) (lf 48930482233353) (lf 48930482233353)) (node (lf 11363716796102272647188) (lf 139653412798566) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 52232775721031) (lf 7453232287984164061210) (lf 52232775721031) (lf 52232775721031)) (lf 7986667575)) (node (node (lf 10625473221738958618640) (lf 98967321215016) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 102266662387868) (lf 891797396467007514) (lf 102266662387868) (lf 102266662387868)) (node (lf 53332690001951) (lf 7674737338654227218470) (lf 53332690001951) (lf 53332690001951)) (lf 3293463))) (node (node (node (lf 112161730035853) (lf 3424597) (lf 112161730035853) (lf 112161730035853)) (node (lf 3288670217) (lf 100067638165556) (lf 3288670217) (lf 3288670217)) (node (lf 58829979623499) (lf 8781559980984648679432) (lf 58829979623499) (lf 58829979623499)) (lf 843817)) (node (node (lf 83417800140907063963435012) (lf 810733703893778460) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11879702695) (lf 1080963974181027894) (lf 11879702695) (lf 11879702695)) (node (lf 7584096337) (lf 7453223277486374420500) (lf 7584096337) (lf 7584096337)) (lf 8855513644349823500462)) (node (node (lf 32437673615379) (lf 8634058094784834912280) (lf 32437673615379) (lf 32437673615379)) (node (lf 34638307581975) (lf 8043744303011894837332) (lf 34638307581975) (lf 34638307581975)) (node (lf 1108007568553951382) (lf 936833390794637338) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 69826975227999)) (node (node (lf 2886000675) (lf 116559507521576) (lf 2886000675) (lf 2886000675)) (node (lf 139650796044470) (lf 909823889604427824) (lf 139650796044470) (lf 139650796044470)) (node (lf 140202699612367) (lf 891806190613872682) (lf 140202699612367) (lf 140202699612367)) (lf 3244321)))) (node (node (node (node (lf 106663500726406) (lf 3375405) (lf 106663500726406) (lf 106663500726406)) (node (lf 10773132748219717271556) (lf 981877085797302312) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1613893) (lf 7453151213295266594824) (lf 1613893) (lf 1613893)) (node (lf 15101198496) (lf 999895880608448560) (lf 15101198496) (lf 15101198496))) (node (node (lf 2214731789) (lf 3375457) (lf 2214731789) (lf 2214731789)) (node (lf 129204361732267) (lf 954862085102796852) (lf 129204361732267) (lf 129204361732267)) (node (lf 59928551710733) (lf 675616915825278988) (lf 59928551710733) (lf 59928551710733)) (lf 130857656139946)) (node (node (lf 84023517546404981246148614) (lf 983047) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 132503030849705) (lf 1144016568390189114) (lf 132503030849705) (lf 132503030849705)) (node (lf 5704933395) (lf 7010456384819777716246) (lf 5704933395) (lf 5704933395)) (lf 974947)) (node (node (lf 1279039888305635340) (lf 102265050841116) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 3557105689) (lf 1144031961552978006) (lf 3557105689) (lf 3557105689)) (node (lf 8120967257) (lf 8191264183819008819232) (lf 8120967257) (lf 8120967257)) (lf 3318163))) (node (node (node (lf 1237127) (lf 3391803) (lf 1237127) (lf 1237127)) (node (lf 127005338443943) (lf 100067101294636) (lf 127005338443943) (lf 127005338443943)) (node (lf 127008023109831) (lf 7010510420318724866056) (lf 127008023109831) (lf 127008023109831)) (node (lf 15168209060) (lf 936856480538820676) (lf 15168209060) (lf 15168209060))) (node (node (lf 11879587985) (lf 3408241) (lf 11879587985) (lf 11879587985)) (node (lf 59926403964965) (lf 9371999930721760002100) (lf 59926403964965) (lf 59926403964965)) (node (lf 5436465223) (lf 7453277316283856453644) (lf 5436465223) (lf 5436465223)) (lf 69826438324327)) (node (node (lf 18143619768329) (lf 98966247473176) (lf 18143619768329) (lf 18143619768329)) (node (lf 12550840499) (lf 128657222615126) (lf 12550840499) (lf 12550840499)) (node (lf 12544308436063486623812) (lf 8191210135125922136086) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 958549)) (node (node (lf 6375612447) (lf 1053928082765594652) (lf 6375612447) (lf 6375612447)) (node (lf 12550824107) (lf 1144042956669255786) (lf 12550824107) (lf 12550824107)) (node (lf 122060489244874) (lf 8191264186018032074788) (lf 122060489244874) (lf 122060489244874)) (lf 3244303))) (node (node (node (lf 42333143965709) (lf 3342663) (lf 42333143965709) (lf 42333143965709)) (node (lf 26940786663433) (lf 954857687056285740) (lf 26940786663433) (lf 26940786663433)) (node (lf 5973352517) (lf 8781505937789120135176) (lf 5973352517) (lf 5973352517)) (lf 131407143297191)) (node (node (lf 12013756563) (lf 3473789) (lf 12013756563) (lf 12013756563)) (node (lf 1433647) (lf 8633995060882726027318) (lf 1433647) (lf 1433647)) (node (lf 16040714443) (lf 1071933684510818316) (lf 16040714443) (lf 16040714443)) (lf 132507192058031)) (node (node (lf 84122774184073) (lf 10201530392) (lf 84122774184073) (lf 84122774184073)) (node (lf 12148056213) (lf 17046683768) (lf 12148056213) (lf 12148056213)) (node (lf 103367511432038939215151174) (lf 7453277323980437848090) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 16577781975)) (node (node (lf 88521223381137) (lf 9371756729744811786280) (lf 88521223381137) (lf 88521223381137)) (node (lf 69823216705591) (lf 84670650449946) (lf 69823216705591) (lf 69823216705591)) (node (lf 105784551419033653416149022) (lf 909818390100131878) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3244315))) (node (node (node (lf 647185) (lf 3359063) (lf 647185) (lf 647185)) (node (lf 97318121824393) (lf 837768494790950964) (lf 97318121824393) (lf 97318121824393)) (node (lf 113813212455107) (lf 5534689831825006821388) (lf 113813212455107) (lf 113813212455107)) (lf 1925227)) (node (node (lf 99516071190675) (lf 11274616843) (lf 99516071190675) (lf 99516071190675)) (node (lf 12819226795) (lf 126456320278586) (lf 12819226795) (lf 12819226795)) (node (lf 132505178595533) (lf 7453250299084138692628) (lf 132505178595533) (lf 132505178595533)) (lf 1974385)) (node (node (lf 85232590957989897477251082) (lf 1035911485232824344) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 100617327796375) (lf 8265123246295321624660) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332287348821) (lf 738678305724858400) (lf 53332287348821) (lf 53332287348821)) (lf 14093884496544902398014)) (node (node (lf 6644129827) (lf 126455112319016) (lf 6644129827) (lf 6644129827)) (node (lf 1597507) (lf 107760394633284) (lf 1597507) (lf 1597507)) (node (lf 1144037465621479630) (lf 8191264189316566958122) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3195173))))) (node (node (node (node (node (lf 155659) (lf 3211559) (lf 155659) (lf 155659)) (node (lf 11476983971) (lf 8486421100596199784488) (lf 11476983971) (lf 11476983971)) (node (lf 97322144410151951708749891) (lf 999913474338046032) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 53332690018337) (lf 7453367408067613327408) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 647215) (lf 3391835) (lf 647215) (lf 647215)) (node (lf 96768366002312) (lf 123157382692916) (lf 96768366002312) (lf 96768366002312)) (node (lf 129207314784459) (lf 6272559594774731063308) (lf 129207314784459) (lf 129207314784459)) (lf 61030076801099)) (node (node (lf 117110136316053) (lf 12214919222) (lf 117110136316053) (lf 117110136316053)) (node (lf 1450033) (lf 918836586618650682) (lf 1450033) (lf 1450033)) (node (lf 132506252353681) (lf 855765298966937620) (lf 132506252353681) (lf 132506252353681)) (lf 7584194641)) (node (node (lf 102265051635858) (lf 92369446043676) (lf 102265051635858) (lf 102265051635858)) (node (lf 1107989974220161190) (lf 1035944470581657684) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 66526963769431) (lf 7453277327278972731424) (lf 66526963769431) (lf 66526963769431)) (lf 140204243271902))) (node (node (node (lf 1409392645) (lf 3244337) (lf 1409392645) (lf 1409392645)) (node (lf 11611218085) (lf 8855473075661373751336) (lf 11611218085) (lf 11611218085)) (node (lf 14295802051) (lf 675614716802023432) (lf 14295802051) (lf 14295802051)) (node (lf 1925347) (lf 8781541996272953114686) (lf 1925347) (lf 1925347))) (node (node (lf 5435957257) (lf 3539297) (lf 5435957257) (lf 5435957257)) (node (lf 129205167022243) (lf 9371909858729212428340) (lf 129205167022243) (lf 129205167022243)) (node (lf 12249124497688531337228) (lf 6125039685380314759180) (lf 12249124497688531337228) (lf 12249124497688531337228)) (lf 7315742765)) (node (node (lf 118209782161559) (lf 6862891440528599253016) (lf 118209782161559) (lf 118209782161559)) (node (lf 797232803100295312) (lf 117661971955796) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14698586323) (lf 720658409657204758) (lf 14698586323) (lf 14698586323)) (lf 811091)) (node (node (lf 10805813403) (lf 126454307012636) (lf 10805813403) (lf 10805813403)) (node (lf 11511308763640348606488) (lf 9371999951612480929882) (lf 11511308763640348606488) (lf 11511308763640348606488)) (node (lf 52232909905995) (lf 7453232293481722200100) (lf 52232909905995) (lf 52232909905995)) (lf 3211529))) (node (node (node (lf 79790579942186610048679940) (lf 3162431) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 6715398561535624495238) (lf 117659287601196) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 8486466157489704943750) (lf 747672310840082440) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7449927719) (lf 936859779073704010) (lf 7449927719) (lf 7449927719))) (node (node (lf 1543675923) (lf 3473779) (lf 1543675923) (lf 1543675923)) (node (lf 11068532857727317475340) (lf 837769594302578742) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 7449731147) (lf 8781505939988143390732) (lf 7449731147) (lf 7449731147)) (lf 110621361578709332567834670)) (node (node (lf 5972893719) (lf 102264782405656) (lf 5972893719) (lf 5972893719)) (node (lf 12282388627) (lf 126458870415456) (lf 12282388627) (lf 12282388627)) (node (lf 14295908548) (lf 999881586957287446) (lf 14295908548) (lf 14295908548)) (lf 8121147479)) (node (node (lf 6375596055) (lf 6862963506918730334248) (lf 6375596055) (lf 6375596055)) (node (lf 855786745484361882) (lf 720652914045222924) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1826911) (lf 792724799788285990) (lf 1826911) (lf 1826911)) (lf 3195157))) (node (node (node (lf 81000834017453136398098442) (lf 3391821) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 3288670245) (lf 1008900882584829996) (lf 3288670245) (lf 3288670245)) (node (lf 565257) (lf 7453376393276635529224) (lf 565257) (lf 565257)) (lf 1108012517094375590)) (node (node (lf 29139004465171) (lf 3408255) (lf 29139004465171) (lf 29139004465171)) (node (lf 3154468903) (lf 963870383869182006) (lf 3154468903) (lf 3154468903)) (node (lf 53331750412365) (lf 7453178241490100633620) (lf 53331750412365) (lf 53331750412365)) (lf 131407411994799)) (node (node (lf 84122707067016) (lf 8486457120597125791768) (lf 84122707067016) (lf 84122707067016)) (node (lf 4228309031) (lf 981896877006602316) (lf 4228309031) (lf 4228309031)) (node (lf 118211661586583) (lf 8781505947684724785178) (lf 118211661586583) (lf 118211661586583)) (lf 991321)) (node (node (lf 1008894837687255184) (lf 8486322021404397453352) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 11732696719070564040734) (lf 909817292534661156) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 123710025195727) (lf 7453277332776530870314) (lf 123710025195727) (lf 123710025195727)) (lf 3391773)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326247) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15235113123) (lf 8486457129393218813992) (lf 15235113123) (lf 15235113123)) (node (lf 15235326147) (lf 5682227753418909384712) (lf 15235326147) (lf 15235326147)) (node (lf 1585320401457315872) (lf 7674737344151785357360) (lf 1585320401457315872) (lf 1585320401457315872))) (node (node (lf 1695889) (lf 3539291) (lf 1695889) (lf 1695889)) (node (lf 58827831877675) (lf 12080578612) (lf 58827831877675) (lf 58827831877675)) (node (lf 981897982156300482) (lf 7305577262904345001996) (lf 981897982156300482) (lf 981897982156300482)) (lf 109412288176133265261412394)) (node (node (lf 954862087250813074) (lf 14228185172) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 62125695639569) (lf 9371909862027747311674) (lf 62125695639569) (lf 62125695639569)) (node (lf 8855446076609906966672) (lf 891794095985967124) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 16175186128)) (node (node (lf 119859250946194) (lf 94568469331996) (lf 119859250946194) (lf 119859250946194)) (node (lf 9076653868811560468630) (lf 981902374564741206) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526426882073) (lf 8781505950983259668512) (lf 66526426882073) (lf 66526426882073)) (lf 1148553160883421374))) (node (node (node (lf 4630683653) (lf 3424565) (lf 4630683653) (lf 4630683653)) (node (lf 88858040197222780681601030) (lf 9371999924124690235432) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 6912794691) (lf 7453205256490795139080) (lf 6912794691) (lf 6912794691)) (node (lf 15504007363) (lf 8781560010671462629438) (lf 15504007363) (lf 15504007363))) (node (node (lf 9731940489) (lf 3441003) (lf 9731940489) (lf 9731940489)) (node (lf 1053944578930204834) (lf 1008905280631341108) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 114912724033677) (lf 7453223273088327909388) (lf 114912724033677) (lf 114912724033677)) (lf 1957999)) (node (node (lf 7896026202252887867526) (lf 702645112806801432) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1080961229026295952) (lf 128657088397396) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 14430134467) (lf 7453232285785140805654) (lf 14430134467) (lf 14430134467)) (lf 2023635)) (node (node (lf 10805813397) (lf 139648446742556) (lf 10805813397) (lf 10805813397)) (node (lf 34638576050203) (lf 1053965466160939104) (lf 34638576050203) (lf 34638576050203)) (node (lf 12765696389844703002698) (lf 8781442902787499622436) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3178765))) (node (node (node (lf 92368641532038) (lf 3309887) (lf 92368641532038) (lf 92368641532038)) (node (lf 8486322024707295297670) (lf 11543707692) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 4765294601) (lf 7305703361494888349704) (lf 4765294601) (lf 4765294601)) (node (lf 61029808136231) (lf 1071971067906162768) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 10134659219) (lf 3449251) (lf 10134659219) (lf 10134659219)) (node (lf 11611234469) (lf 119858981978166) (lf 11611234469) (lf 11611234469)) (node (lf 100949364644900102929465414) (lf 891789697939456012) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 110621361574202983892762670)) (node (node (lf 48929945329673) (lf 116558433779736) (lf 48929945329673) (lf 48929945329673)) (node (lf 1482805) (lf 128658296356966) (lf 1482805) (lf 1482805)) (node (lf 14295793812) (lf 720660608680460314) (lf 14295793812) (lf 14295793812)) (lf 8523800631)) (node (node (lf 53328528793629) (lf 774711502937882664) (lf 53328528793629) (lf 53328528793629)) (node (lf 1482925) (lf 909804098797781004) (lf 1482925) (lf 1482925)) (node (lf 53332690034719) (lf 7453367402570055188518) (lf 53332690034719) (lf 53332690034719)) (lf 3211543))) (node (node (node (lf 112160656195725) (lf 3342673) (lf 112160656195725) (lf 112160656195725)) (node (lf 2751766537) (lf 9371999926323713490988) (lf 2751766537) (lf 2751766537)) (node (lf 729097) (lf 7674755336560062316552) (lf 729097) (lf 729097)) (lf 925799)) (node (node (lf 29139004465157) (lf 702645113813434392) (lf 29139004465157) (lf 29139004465157)) (node (lf 7449468967) (lf 8634112154473037873206) (lf 7449468967) (lf 7449468967)) (node (lf 6510223437) (lf 7453205263087864905748) (lf 6510223437) (lf 6510223437)) (lf 140203773452463)) (node (node (lf 32437673631771) (lf 963853891194765336) (lf 32437673631771) (lf 32437673631771)) (node (lf 7986405399) (lf 9371999943915899535436) (lf 7986405399) (lf 7986405399)) (node (lf 135804116066455) (lf 909811793030365210) (lf 135804116066455) (lf 135804116066455)) (lf 1007675)) (node (node (lf 1335331) (lf 8633913988392851816488) (lf 1335331) (lf 1335331)) (node (lf 140200551866543) (lf 855777395541000234) (lf 140200551866543) (lf 140200551866543)) (node (lf 140202833862863) (lf 8781505956480817807402) (lf 140202833862863) (lf 140202833862863)) (lf 3522845)))) (node (node (node (node (lf 1335443) (lf 3260715) (lf 1335443) (lf 1335443)) (node (lf 29140078370853) (lf 963862687287787560) (lf 29140078370853) (lf 29140078370853)) (node (lf 14161633475) (lf 5534689829625983565832) (lf 14161633475) (lf 14161633475)) (node (lf 15101313232) (lf 8191264192615101841456) (lf 15101313232) (lf 15101313232))) (node (node (lf 113261375783046) (lf 3277151) (lf 113261375783046) (lf 113261375783046)) (node (lf 90068884532267570048622602) (lf 8043735278220454035508) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1053962173398212802) (lf 8191020978444014092300) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 131407411765419)) (node (node (lf 47832447000599) (lf 15435874315) (lf 47832447000599) (lf 47832447000599)) (node (lf 11216124826914795094032) (lf 1053944575440011322) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 5839167571) (lf 936830092259754004) (lf 5839167571) (lf 5839167571)) (lf 16174940336)) (node (node (lf 15944730714125) (lf 8486313007608072929308) (lf 15944730714125) (lf 15944730714125)) (node (lf 3691323417) (lf 9371981935014948159574) (lf 3691323417) (lf 3691323417)) (node (lf 8120901717) (lf 891800693055733792) (lf 8120901717) (lf 8120901717)) (lf 3227907))) (node (node (node (lf 319495) (lf 3227961) (lf 319495) (lf 319495)) (node (lf 88859811120685952352403462) (lf 7527082324569524437036) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 56630687948871) (lf 7453223270889304653832) (lf 56630687948871) (lf 56630687948871)) (node (lf 15235326117) (lf 1071961172301512766) (lf 15235326117) (lf 15235326117))) (node (node (lf 10805715081) (lf 3285391) (lf 10805715081) (lf 10805715081)) (node (lf 26941055131661) (lf 1035926878395613236) (lf 26941055131661) (lf 26941055131661)) (node (lf 114362968211596) (lf 7453250294686092181516) (lf 114362968211596) (lf 114362968211596)) (lf 62129856897103)) (node (node (lf 18143619768341) (lf 756688308335345688) (lf 18143619768341) (lf 18143619768341)) (node (lf 3959857203) (lf 119861129461846) (lf 3959857203) (lf 3959857203)) (node (lf 8043744303020015894674) (lf 792716003695263766) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 1728691)) (node (node (lf 2214846491) (lf 8043744272225569259548) (lf 2214846491) (lf 2214846491)) (node (lf 11585104749883086422042) (lf 1080990362460094566) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 122610245066955) (lf 891802892078989348) (lf 122610245066955) (lf 122610245066955)) (lf 3293453))) (node (node (node (lf 352267) (lf 3211591) (lf 352267) (lf 352267)) (node (lf 22542605918217) (lf 9371864818334892130348) (lf 22542605918217) (lf 22542605918217)) (node (lf 729159) (lf 8781442887394336833544) (lf 729159) (lf 729159)) (lf 127008828350631)) (node (node (lf 10403111059) (lf 3391869) (lf 10403111059) (lf 10403111059)) (node (lf 11879686285) (lf 131953610063926) (lf 11879686285) (lf 11879686285)) (node (lf 16040730831) (lf 8781559983183671934988) (lf 16040730831) (lf 16040730831)) (lf 132507192090799)) (node (node (lf 5972959257) (lf 126454038577176) (lf 5972959257) (lf 5972959257)) (node (lf 12148170917) (lf 15704457322) (lf 12148170917) (lf 12148170917)) (node (lf 52232775720983) (lf 747682206444732442) (lf 52232775720983) (lf 52232775720983)) (lf 17114783975)) (node (node (lf 87046200935750735069642768) (lf 8486313014205142695976) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1564735) (lf 909811794976522266) (lf 1564735) (lf 1564735)) (node (lf 52232909938767) (lf 891803991590617126) (lf 52232909938767) (lf 52232909938767)) (lf 3326231))) (node (node (node (lf 139275) (lf 3473749) (lf 139275) (lf 139275)) (node (lf 335881) (lf 819754096281436212) (lf 335881) (lf 335881)) (node (lf 58829979639883) (lf 936823495189987336) (lf 58829979639883) (lf 58829979639883)) (lf 991345)) (node (node (lf 83418980732527781374738436) (lf 10470088732) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12819243183) (lf 1144014369366933558) (lf 12819243183) (lf 12819243183)) (node (lf 6510223377) (lf 738671708655091732) (lf 6510223377) (lf 6510223377)) (lf 9372026984762365821102)) (node (node (lf 50031738740763) (lf 9371927857734559154200) (lf 50031738740763) (lf 50031738740763)) (node (lf 65425170161703) (lf 8265105231896812109908) (lf 65425170161703) (lf 65425170161703)) (node (lf 1108003719927611542) (lf 999883785980543002) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 69826438225983)) (node (node (lf 3422871587) (lf 117659019165736) (lf 3422871587) (lf 3422871587)) (node (lf 139650796044462) (lf 909823890007081008) (lf 139650796044462) (lf 139650796044462)) (node (lf 140202699579599) (lf 8781541985277836836906) (lf 140202699579599) (lf 140202699579599)) (lf 3277089)))) (node (node (node (node (lf 872488965) (lf 3457325) (lf 872488965) (lf 872488965)) (node (lf 95119098552483) (lf 8486511172588747358248) (lf 95119098552483) (lf 95119098552483)) (node (lf 46734412128323) (lf 666607517547266056) (lf 46734412128323) (lf 46734412128323)) (node (lf 1859683) (lf 1071953475720118320) (lf 1859683) (lf 1859683))) (node (node (lf 3288473613) (lf 3408225) (lf 3288473613) (lf 3288473613)) (node (lf 102815948431523) (lf 9371900851529957670964) (lf 102815948431523) (lf 102815948431523)) (node (lf 44535388872717) (lf 6125012663782550487052) (lf 44535388872717) (lf 44535388872717)) (lf 130857655943338)) (node (node (lf 84023517546408279848181766) (lf 1106040) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 97318390276241) (lf 126457528238156) (lf 97318390276241) (lf 97318390276241)) (node (lf 6107619411) (lf 7453178242589612261398) (lf 6107619411) (lf 6107619411)) (lf 974931)) (node (node (lf 1279038238836817932) (lf 7822257242551085383708) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 8120606761) (lf 1008926171352268890) (lf 8120606761) (lf 8120606761)) (node (lf 6510288921) (lf 8781559994178788212768) (lf 6510288921) (lf 6510288921)) (lf 3350935))) (node (node (node (lf 1368199) (lf 3440955) (lf 1368199) (lf 1368199)) (node (lf 127005875314855) (lf 7527091331768779194412) (lf 127005875314855) (lf 127005875314855)) (node (lf 963883583311200390) (lf 7231871349203642138632) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1605796) (lf 8781560015069509140550) (lf 1605796) (lf 1605796))) (node (node (lf 14027071633) (lf 3457393) (lf 14027071633) (lf 14027071633)) (node (lf 59926403964941) (lf 1080962874669400116) (lf 59926403964941) (lf 59926403964941)) (node (lf 6376005711) (lf 7674638245168773726220) (lf 6376005711) (lf 6376005711)) (lf 61030076833871)) (node (node (lf 2214797335) (lf 8043591147639215128600) (lf 2214797335) (lf 2214797335)) (node (lf 12148170915) (lf 14362280022) (lf 12148170915) (lf 12148170915)) (node (lf 12544308436063486623764) (lf 7453376400973216923670) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 958517)) (node (node (lf 2080595991) (lf 1080949680529866780) (lf 2080595991) (lf 2080595991)) (node (lf 12550824091) (lf 1144046255204139120) (lf 12550824091) (lf 12550824091)) (node (lf 122060489244826) (lf 8781559996377811468324) (lf 122060489244826) (lf 122060489244826)) (lf 3260687))) (node (node (node (lf 42334217805837) (lf 3195211) (lf 42334217805837) (lf 42334217805837)) (node (lf 3288670247) (lf 8486466138791496826924) (lf 3288670247) (lf 3288670247)) (node (lf 663621) (lf 7305793433487435923464) (lf 663621) (lf 663621)) (lf 135805189808295)) (node (node (lf 14161240211) (lf 3506557) (lf 14161240211) (lf 14161240211)) (node (lf 3288719403) (lf 918834387595395126) (lf 3288719403) (lf 3288719403)) (node (lf 14966972615) (lf 5903633724897170210836) (lf 14966972615) (lf 14966972615)) (lf 140203907735759)) (node (node (lf 88520954929289) (lf 139648178307096) (lf 88520954929289) (lf 88520954929289)) (node (lf 99517749035156) (lf 8634031101774372962380) (lf 99517749035156) (lf 99517749035156)) (node (lf 103367511432038939215151126) (lf 792718202718519322) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 16577781943)) (node (node (lf 123705863938201) (lf 6863008542915004121128) (lf 123705863938201) (lf 123705863938201)) (node (lf 69823216705583) (lf 909815093511405600) (lf 69823216705583) (lf 69823216705583)) (node (lf 105785658228184424664121374) (lf 8191264187117543702566) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3277083))) (node (node (node (lf 385035) (lf 3408215) (lf 385035) (lf 385035)) (node (lf 97318121808009) (lf 112162266251316) (lf 97318121808009) (lf 97318121808009)) (node (lf 120410416455883) (lf 5682263784414951669772) (lf 120410416455883) (lf 120410416455883)) (lf 61030211084363)) (node (node (lf 117108257235091) (lf 11543085063) (lf 117108257235091) (lf 117108257235091)) (node (lf 16040452267) (lf 128655343566906) (lf 16040452267) (lf 16040452267)) (node (lf 132506252353743) (lf 765693306419363860) (lf 132506252353743) (lf 132506252353743)) (lf 7584211053)) (node (node (lf 85232590957988797898440714) (lf 1080947481506611224) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 105015642742935) (lf 981901275053113428) (lf 105015642742935) (lf 105015642742935)) (node (lf 5973401685) (lf 7453232291282698944544) (lf 5973401685) (lf 5973401685)) (lf 14093884496544365527102)) (node (node (lf 11208532131) (lf 128654135607336) (lf 11208532131) (lf 11208532131)) (node (lf 4765294659) (lf 936857581996605510) (lf 4765294659) (lf 4765294659)) (node (lf 1144037465621446862) (lf 8781559999676346351658) (lf 1144037465621446862) (lf 1144037465621446862)) (lf 3227941))))) (node (node (node (node (node (lf 286731) (lf 3227943) (lf 286731) (lf 286731)) (node (lf 12013854883) (lf 918826691014000680) (lf 12013854883) (lf 12013854883)) (node (lf 13356277955) (lf 1071971068376105040) (lf 13356277955) (lf 13356277955)) (node (lf 53332689952801) (lf 7674728336952530599984) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 81605370723245044590002182) (lf 3440987) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 96768365985928) (lf 126455917625396) (lf 96768365985928) (lf 96768365985928)) (node (lf 129206509461699) (lf 6493920523659648335884) (lf 129206509461699) (lf 129206509461699)) (lf 61030076604459)) (node (node (lf 117110136348821) (lf 12214255627) (lf 117110136348821) (lf 117110136348821)) (node (lf 26941055115281) (lf 954865383637680186) (lf 26941055115281) (lf 26941055115281)) (node (lf 1080987069898670284) (lf 7453367392674450538516) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 7583965233)) (node (node (lf 119857237680274) (lf 8486258964412544385052) (lf 119857237680274) (lf 119857237680274)) (node (lf 1107989974220161174) (lf 1053958869091172436) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 53332287348761) (lf 792721501253402656) (lf 53332287348761) (lf 53332287348761)) (lf 140204243271870))) (node (node (node (lf 2483134469) (lf 3260721) (lf 2483134469) (lf 2483134469)) (node (lf 12148088997) (lf 1035920281325846568) (lf 12148088997) (lf 12148088997)) (node (lf 14295867589) (lf 5903651732698609958920) (lf 14295867589) (lf 14295867589)) (node (lf 1859779) (lf 7674755366246876266558) (lf 1859779) (lf 1859779))) (node (node (lf 3288604689) (lf 3424615) (lf 3288604689) (lf 3288604689)) (node (lf 837765199746654370) (lf 8265123228703135580212) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 114912724082885) (lf 7453205258689818394636) (lf 114912724082885) (lf 114912724082885)) (lf 7584194637)) (node (node (lf 118209782145171) (lf 85772107743256) (lf 118209782145171) (lf 118209782145171)) (node (lf 1080961229026328744) (lf 119860995244116) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 14295916739) (lf 8191075027137100775446) (lf 14295916739) (lf 14295916739)) (lf 679987)) (node (node (lf 10537361557) (lf 128653330300956) (lf 10537361557) (lf 10537361557)) (node (lf 1405189058061467672) (lf 1080983765390327898) (lf 1405189058061467672) (lf 1405189058061467672)) (node (lf 52232909905947) (lf 7453250307880231714852) (lf 52232909905947) (lf 52232909905947)) (lf 3227913))) (node (node (node (lf 92919001391241) (lf 3211583) (lf 92919001391241) (lf 92919001391241)) (node (lf 8486285992611741450374) (lf 123156845821996) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5436399685) (lf 7453250292487068925960) (lf 5436399685) (lf 5436399685)) (node (lf 7986798631) (lf 999910174259609674) (lf 7986798631) (lf 7986798631))) (node (node (lf 1812111379) (lf 3506547) (lf 1812111379) (lf 1812111379)) (node (lf 11068532859376786243596) (lf 112162400469046) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 6375989319) (lf 7453367388276404027404) (lf 6375989319) (lf 6375989319)) (lf 110620845065368920025317422)) (node (node (lf 18143619751945) (lf 7822257240352062128152) (lf 18143619751945) (lf 18143619751945)) (node (lf 12550824099) (lf 128657893703776) (lf 12550824099) (lf 12550824099)) (node (lf 14295908500) (lf 6125039693076896153626) (lf 14295908500) (lf 14295908500)) (lf 8121147447)) (node (node (lf 6375858207) (lf 8043555127638289121320) (lf 6375858207) (lf 6375858207)) (node (lf 1532085) (lf 720652914447876108) (lf 1532085) (lf 1532085)) (node (lf 53332690034775) (lf 7305766428382346068006) (lf 53332690034775) (lf 53332690034775)) (lf 3227925))) (node (node (node (lf 112710479126669) (lf 3457357) (lf 112710479126669) (lf 112710479126669)) (node (lf 26940786647049) (lf 1035922480349102124) (lf 26940786647049) (lf 26940786647049)) (node (lf 729169) (lf 7674737322161552801800) (lf 729169) (lf 729169)) (lf 1108016365720617126)) (node (node (lf 29139004497941) (lf 3441023) (lf 29139004497941) (lf 29139004497941)) (node (lf 4228243499) (lf 9371909859828724056118) (lf 4228243499) (lf 4228243499)) (node (lf 62127843434573) (lf 7674539170375017906196) (lf 62127843434573) (lf 62127843434573)) (lf 140203773485263)) (node (node (lf 87971199107208) (lf 954846691940007960) (lf 87971199107208) (lf 87971199107208)) (node (lf 4228309015) (lf 1008918474770874444) (lf 4228309015) (lf 4228309015)) (node (lf 135804653068487) (lf 7453376403172240179226) (lf 135804653068487) (lf 135804653068487)) (lf 1040507)) (node (node (lf 123156108116120) (lf 8633895973994342301736) (lf 123156108116120) (lf 123156108116120)) (node (lf 96114251522628260181950494) (lf 909817292937314340) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 140202833862875) (lf 792726998811541546) (lf 140202833862875) (lf 140202833862875)) (lf 3440925)))) (node (node (node (node (lf 1204359) (lf 3162411) (lf 1204359) (lf 1204359)) (node (lf 8338730055520019054755) (lf 954855488033030184) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13624729795) (lf 5903588682303826657288) (lf 13624729795) (lf 13624729795)) (node (lf 1585320401457250336) (lf 891809489148756016) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 1433735) (lf 3162463) (lf 1433735) (lf 1433735)) (node (lf 58827831861283) (lf 139650057355316) (lf 58827831861283) (lf 58827831861283)) (node (lf 1053955576194228418) (lf 7453151215494289850380) (lf 1053955576194228418) (lf 1053955576194228418)) (lf 109412288167125515646877738)) (node (node (lf 954862087519248530) (lf 14227767307) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 11215841098488869093392) (lf 981886981401952314) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1080987069898670224) (lf 7674755343157132083220) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 16175186096)) (node (node (lf 1286173) (lf 8486276978811053899804) (lf 1286173) (lf 1286173)) (node (lf 3691421737) (lf 9371927891819419615318) (lf 3691421737) (lf 3691421737)) (node (lf 6510288981) (lf 7453367399271520305184) (lf 6510288981) (lf 6510288981)) (lf 3162371))) (node (node (node (lf 4630814725) (lf 3506485) (lf 4630814725) (lf 4630814725)) (node (lf 88859811084653856798556166) (lf 1080956277599633448) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6912860231) (lf 720650713075810312) (lf 6912860231) (lf 6912860231)) (node (lf 15504007331) (lf 936853182003937342) (lf 15504007331) (lf 15504007331))) (node (node (lf 10805715085) (lf 3457387) (lf 10805715085) (lf 10805715085)) (node (lf 1053944579064422562) (lf 9371954894725486215220) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 114362968260804) (lf 738667310608580620) (lf 114362968260804) (lf 114362968260804)) (lf 62129856929895)) (node (node (lf 963870386017198214) (lf 92369177608216) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 1080961228892078224) (lf 131955623329876) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 14430134419) (lf 7453250300183650320406) (lf 14430134419) (lf 14430134419)) (lf 2023603)) (node (node (lf 10805813389) (lf 8043735265026314502172) (lf 10805813389) (lf 10805813389)) (node (lf 32439015923739) (lf 1080987063925211232) (lf 32439015923739) (lf 32439015923739)) (node (lf 12765696389844703002650) (lf 7453340379872779288612) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3195149))) (node (node (node (lf 92369178402950) (lf 3350935) (lf 92369178402950) (lf 92369178402950)) (node (lf 1384489) (lf 139649520484396) (lf 1384489) (lf 1384489)) (node (lf 5973352519) (lf 7453277314084833198088) (lf 5973352519) (lf 5973352519)) (node (lf 108203214782563297027211302) (lf 1071978764487606360) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 10403094675) (lf 3187075) (lf 10403094675) (lf 10403094675)) (node (lf 11611234445) (lf 123157516910646) (lf 11611234445) (lf 11611234445)) (node (lf 14027448523) (lf 7674755338759085572108) (lf 14027448523) (lf 14027448523)) (lf 132507192090855)) (node (node (lf 5972893717) (lf 117657945423896) (lf 5972893717) (lf 5972893717)) (node (lf 3557187605) (lf 131956831289446) (lf 3557187605) (lf 3557187605)) (node (lf 1761367) (lf 7453223280784909303834) (lf 1761367) (lf 1761367)) (lf 7986798679)) (node (node (lf 53328528777241) (lf 9371720700947792756776) (lf 53328528777241) (lf 53328528777241)) (node (lf 1482909) (lf 936825696562053132) (lf 1482909) (lf 1482909)) (node (lf 53332690001999) (lf 7674728331454972461094) (lf 53332690001999) (lf 53332690001999)) (lf 3227927))) (node (node (node (lf 112161729937549) (lf 3375445) (lf 112161729937549) (lf 112161729937549)) (node (lf 3288670217) (lf 1080958476622889004) (lf 3288670217) (lf 3288670217)) (node (lf 1663051) (lf 909801897425715208) (lf 1663051) (lf 1663051)) (lf 7584145449)) (node (node (lf 46732801187861) (lf 810731504870522904) (lf 46732801187861) (lf 46732801187861)) (node (lf 7449600047) (lf 8855473083357955145782) (lf 7449600047) (lf 7449600047)) (node (lf 7583965261) (lf 7674566191972782178324) (lf 7583965261) (lf 7583965261)) (lf 9372026984762366017742)) (node (node (lf 32437539397651) (lf 9371909843336049639448) (lf 32437539397651) (lf 32437539397651)) (node (lf 34638307680295) (lf 1080976068808933452) (lf 34638307680295) (lf 34638307680295)) (node (lf 1108007568553951430) (lf 8191264180520473935898) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 208915397509228)) (node (node (lf 2617548835) (lf 837761897721184296) (lf 2617548835) (lf 2617548835)) (node (lf 140200551833775) (lf 909820591069544490) (lf 140200551833775) (lf 140200551833775)) (node (lf 122610245099727) (lf 7453367404769078444074) (lf 122610245099727) (lf 122610245099727)) (lf 3178785)))) (node (node (node (node (lf 1597587) (lf 3309867) (lf 1597587) (lf 1597587)) (node (lf 88253503491431971867082756) (lf 8486484150990983086120) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 15235375299) (lf 5682263782215928414216) (lf 15235375299) (lf 15235375299)) (node (lf 15101313184) (lf 8781560002974881234992) (lf 15101313184) (lf 15101313184))) (node (node (lf 1187857) (lf 3318163) (lf 1187857) (lf 1187857)) (node (lf 90068884532266470469812234) (lf 8265096207105371308084) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1679437) (lf 8781316788803793485836) (lf 1679437) (lf 1679437)) (lf 129207851638955)) (node (node (lf 84022336846697872777953286) (lf 16107044871) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 97318524526761) (lf 9371999934020294885434) (lf 97318524526761) (lf 97318524526761)) (node (lf 6107603027) (lf 999880487445659668) (lf 6107603027) (lf 6107603027)) (lf 958547)) (node (node (lf 18143888187405) (lf 810733702887145500) (lf 18143888187405) (lf 18143888187405)) (node (lf 8120623145) (lf 1053959968602800214) (lf 8120623145) (lf 8120623145)) (node (lf 5973385241) (lf 7674755349754201849888) (lf 5973385241) (lf 5973385241)) (lf 3260675))) (node (node (node (lf 581639) (lf 3277113) (lf 581639) (lf 581639)) (node (lf 100616656707747) (lf 8633886968994110799916) (lf 100616656707747) (lf 100616656707747)) (node (lf 98531217821735768159698950) (lf 8781388844198808289288) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1851588) (lf 7674737355146901635140) (lf 1851588) (lf 1851588))) (node (node (lf 11879456905) (lf 3309935) (lf 11879456905) (lf 11879456905)) (node (lf 59926672416811) (lf 8855491096656953032756) (lf 59926672416811) (lf 59926672416811)) (node (lf 1695823) (lf 765688908372852748) (lf 1695823) (lf 1695823)) (lf 69826572574799)) (node (node (lf 13745439023113) (lf 774702706844860440) (lf 13745439023113) (lf 13745439023113)) (node (lf 3959873587) (lf 123159664394326) (lf 3959873587) (lf 3959873587)) (node (lf 1744981) (lf 7453340372176197894166) (lf 1744981) (lf 1744981)) (lf 135255098540210)) (node (node (lf 2214846487) (lf 963856090218020892) (lf 2214846487) (lf 2214846487)) (node (lf 12819325099) (lf 1144040757646000230) (lf 12819325099) (lf 12819325099)) (node (lf 122610245066907) (lf 7674755351953225105444) (lf 122610245066907) (lf 122610245066907)) (lf 3162383))) (node (node (node (lf 614411) (lf 3227975) (lf 614411) (lf 614411)) (node (lf 2751782949) (lf 8486457131592242069548) (lf 2751782949) (lf 2751782949)) (node (lf 5973270537) (lf 7453340364479616499720) (lf 5973270537) (lf 5973270537)) (lf 135805726941383)) (node (node (lf 12013723795) (lf 3416479) (lf 12013723795) (lf 12013723795)) (node (lf 11611185293) (lf 12214796342) (lf 11611185293) (lf 11611185293)) (node (lf 13893198023) (lf 936825694213242892) (lf 13893198023) (lf 13893198023)) (lf 140203907735783)) (node (node (lf 5972893705) (lf 128653061865496) (lf 5972893705) (lf 5972893705)) (node (lf 12148170901) (lf 139653681234026) (lf 12148170901) (lf 12148170901)) (node (lf 48934106488855) (lf 7453250302382673575962) (lf 48934106488855) (lf 48934106488855)) (lf 17114783959)) (node (node (lf 10625756950164884652048) (lf 8855247895680004816936) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 34638576148527) (lf 909811795379175450) (lf 34638576148527) (lf 34638576148527)) (node (lf 69825364451415) (lf 8191246172719034187814) (lf 69825364451415) (lf 69825364451415)) (lf 3162395))) (node (node (node (lf 253969) (lf 3490133) (lf 253969) (lf 253969)) (node (lf 97318121824421) (lf 102266661453876) (lf 97318121824421) (lf 97318121824421)) (node (lf 99740291179273090748661770) (lf 8191291192222633558024) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 925737)) (node (node (lf 83418980840614172431630340) (lf 954848891969896476) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 16040468655) (lf 116560715481146) (lf 16040468655) (lf 16040468655)) (node (lf 101553901350691461298487312) (lf 7453232284685629177876) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 9372026984762097385646)) (node (node (lf 85231410240267290920763402) (lf 1008889887468552216) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105015642841255) (lf 8634040113371674230868) (lf 105015642841255) (lf 105015642841255)) (node (lf 1108007568553853078) (lf 1071941381092212762) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 14093884496544902529118)) (node (node (lf 6644097059) (lf 119858042454056) (lf 6644097059) (lf 6644097059)) (node (lf 139650796011694) (lf 909831586185822270) (lf 139650796011694) (lf 139650796011694)) (node (lf 1008928926708973774) (lf 7674755355251759988778) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3293473)))) (node (node (node (node (lf 1409359877) (lf 3522861) (lf 1409359877) (lf 1409359877)) (node (lf 11342749859) (lf 8634085125178692206632) (lf 11342749859) (lf 11342749859)) (node (lf 5704884293) (lf 5682272789415183171592) (lf 5704884293) (lf 5704884293)) (node (lf 7181492323) (lf 7453367415764194721854) (lf 7181492323) (lf 7181492323))) (node (node (lf 5435957261) (lf 3440993) (lf 5435957261) (lf 5435957261)) (node (lf 129204227498147) (lf 8043744285419708792884) (lf 129204227498147) (lf 129204227498147)) (node (lf 12249124497688531386436) (lf 7453178237092054122508) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 129207784521898)) (node (node (lf 84023517546408279781031942) (lf 983051) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 132503030833321) (lf 128656551526476) (lf 132503030833321) (lf 132503030833321)) (node (lf 5839151123) (lf 693636811892932630) (lf 5839151123) (lf 5839151123)) (lf 974899)) (node (node (lf 1279039888305586188) (lf 116558702215196) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 8120606745) (lf 1035947769116541018) (lf 8120606745) (lf 8120606745)) (node (lf 66526963769369) (lf 999887084515426336) (lf 66526963769369) (lf 66526963769369)) (lf 3482023))) (node (node (node (lf 1630343) (lf 3473723) (lf 1630343) (lf 1630343)) (node (lf 100617059360931) (lf 8486322023603420708908) (lf 100617059360931) (lf 100617059360931)) (node (lf 1035941177349128326) (lf 7305658325498614562824) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1892455) (lf 936857580050448454) (lf 1892455) (lf 1892455))) (node (node (lf 14027202705) (lf 3482023) (lf 14027202705) (lf 14027202705)) (node (lf 26941055082509) (lf 1144013269855305780) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449747535) (lf 792710506137124876) (lf 7449747535) (lf 7449747535)) (lf 69826438324303)) (node (node (lf 48930482233367) (lf 8486313005409049673752) (lf 48930482233367) (lf 48930482233367)) (node (lf 12148170899) (lf 139652339056726) (lf 12148170899) (lf 12148170899)) (node (lf 12544308434414017740820) (lf 7674755344256643710998) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 2023543)) (node (node (lf 4228112411) (lf 1144000075715772444) (lf 4228112411) (lf 4228112411)) (node (lf 12550758555) (lf 909801899371872264) (lf 12550758555) (lf 12550758555)) (node (lf 122060489179290) (lf 999889283538681892) (lf 122060489179290) (lf 122060489179290)) (lf 3293455))) (node (node (node (lf 80999653353768227677749252) (lf 3244363) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 2751782921) (lf 963864886311043116) (lf 2751782921) (lf 2751782921)) (node (lf 5436383241) (lf 7453367386077380771848) (lf 5436383241) (lf 5436383241)) (lf 1108016365720846534)) (node (node (lf 7748434236364146507923) (lf 3539325) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3288719399) (lf 8265096208204882935862) (lf 3288719399) (lf 3288719399)) (node (lf 16040714439) (lf 7453160227091591118868) (lf 16040714439) (lf 16040714439)) (lf 140203907735727)) (node (node (lf 88520954912905) (lf 918817894920978456) (lf 88520954912905) (lf 88520954912905)) (node (lf 1499191) (lf 954875279242330188) (lf 1499191) (lf 1499191)) (node (lf 103367511405016791359471638) (lf 7453340374375221149722) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 16577650871)) (node (node (lf 123705863938193) (lf 100066832859176) (lf 123705863938193) (lf 123705863938193)) (node (lf 69823216705567) (lf 909815093914058784) (lf 69823216705567) (lf 69823216705567)) (node (lf 105785658228184424395685918) (lf 8781559997477323096102) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3293467))) (node (node (node (lf 385031) (lf 3424599) (lf 385031) (lf 385031)) (node (lf 792726454291169416) (lf 116560312827956) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 129206509478091) (lf 5903624713299868942348) (lf 129206509478091) (lf 129206509478091)) (lf 61030211084331)) (node (node (lf 117108525670547) (lf 12080701492) (lf 117108525670547) (lf 117108525670547)) (node (lf 12819226791) (lf 131953878499386) (lf 12819226791) (lf 12819226791)) (node (lf 132506252353741) (lf 7453277320681902964756) (lf 132506252353741) (lf 132506252353741)) (lf 7584211025)) (node (node (lf 85232590957989897410068490) (lf 1143997876692516888) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 135802505322647) (lf 8634085149367948017748) (lf 135802505322647) (lf 135802505322647)) (node (lf 66526426882133) (lf 747685504979615776) (lf 66526426882133) (lf 66526426882133)) (lf 140204310388959)) (node (node (lf 11476967587) (lf 131952670539816) (lf 11476967587) (lf 11476967587)) (node (lf 5033730115) (lf 936859781019861066) (lf 5033730115) (lf 5033730115)) (node (lf 1144036915530088654) (lf 999892582073565226) (lf 1144036915530088654) (lf 1144036915530088654)) (lf 3260709))))))
set_option maxRecDepth 524288 in
private def p36065 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3d2c043500f85ca3c3a806c0bf20152e862188ba090bb234442e500b85e20252804c36504690c861908094a00f1dd42f04f4d810e3d3408c5005807a0bcc04a4fff837e014c7ff500386ca3c3a800c4d30bfd3ffe06483731f093ff614c800902ed1a163428e6e9ff700740314ff99f0e204a7fbc50301291f063e080869feb00c409d81189fe71edc0434f139e2608ba7f8c1411e493f7e7ef80869fdf00c412a802100893fb61d683e09fd73e1c4124fe9895a01b27f3c40708793f9609d80a104b60b7c792c0311eb6225c405822d0012000c7924f5b80621eac3e98f5a9e973d2c1194fe38eea0f927f0c08707ca3f7e3de884b916a212a7eec2b106493f6e06481bd00aa0eb41b981771f8e3d443ed4f31801a021c79887929fb3225c40b4fd785ee1be27eac1bf00a63f5242dc84f10b53f561f08177109a3f4e44b87de9ed73dac0434fd183fe08aa7e7c7b9010d3f3617b870c9f133e240e94fcb83fa08aa7e4cf870f613f1e064811685230eb41484fc58a3a171c2d74f07807a3c1a7e1c2f507e93f0602a82909f7f239441dc8d710753ef67a887f29f7722d440a4fb985263ede02f8fb5902e225c3da4fb381620b4c192486d81620b4c035479d8f3a21b27d8c8970f313ebe17982449e0f0bcc783488591ae22127d6cf5110251efe3df80869f57220445188e890e3235c4384eb9901e3ae41874fa984720e123bdc74b0ba21dea7d3c39316a93e9601c8f5e9f470cdc1ed83b29f4302bc7a34f9f82ba013a7ceca610bae297a7cdc4d501293e661a882169f2f13842fd4f95815a01aa7c9c2931f23021c79888109f1f233c4074f8d83e6193411a4f8b9196201a7c4c7f31f0f232c3d34f7f806a096c7bf4f858066021c7a6811e9f0702ac043483991c620e27c0c8111eae0c427bfc01f00893df646887ae9ef73c2c1884e6f8e521dbc73788c09ef31edc407808702ea0a627bbc8e10ef53dd639c8ef111c31dbc73788e08f431e844708eac9ee702cc0354f7180aa00d40f98f63052620147b7c8d110213d2e7a588069edb00d47b14f6b8f6e233c3d6479d810e1e743e047bb8f76021a42bc8cb10ad3da62fd856e9ecf200c7b14f6589b217fa7b1c1f3045d3d860d581e29ebf04cc02545598802156421b4f5d8066007404c81411e813d6e0228001022d0c4e05584bf06253d6602f830f0f5e3d5e46888229eab133c04a4f539e9a021a7a4cf49010d3d4646587ce9e9f029c7864f4d8f9e3d2e46587ba9e931ef475881168627021c38187bf06261e6e3cd88289e8f06ac0354f4580660d4409c83a3022e20cc7a1c8cf0f953d060228f09810e3c243d14f3f916a1f72790cf2110053cf60de81169e7700e40254f39919e200a79bc03900913cd646887d89e67021c3ec8f3191a21ee23c8c7910fde0752797c05505ba029c7954f2d806a096411681d31006233c3f74f2b83a6021c78487ee9e5303340944f278fa222d44044f25822e0114791c7cb1e43233c3d14f1f91a21f1278ec15d00953c6e0f88f1986a200ac10b4f178f36202a78ac2ff071122ae47288d711553c4e40580870f361efa788c2fb05553c3e0f9822c9e1b0c3c785c08710423c2646787b69e0f07f4122404f8072013a45ec03d05fe07f4123479f8f3e22f2782c01904553c0e27184ae9e0313742ff4eff89ba185277ec6d70f0d3bee10382090e6d3be60e7860c9def04941c44ef580ce12d2779c17103313bc63a08eac9ddf02f40f44eed8e9e10c42ad4eeb8406006a774c74d0ef53b9e305887111ae2272772c5231dc7040c2a34ead8ece1dea416c76f1d5a20b2461c8c30e511f9e3f38873919a21ca770c0db0e6d3b7e44588a310813b76437888391c6220a76dc0bb06493b662d78729110e23344614ed78ab621bc43dc8e310f53b56466882c9da7083417e82a89da31d4c2c381150ab93b3e17d82a69d9b0be41544511884e12ba283c507011a1442765c73b0afa145429d4ec9802e10a2166c1ff059a0a9a763c5690ac6037a762c039016e09f4024435986b203440844ec389ae103c24a4ec182b23afe06681089d7b3af463a845118d13af6233845518cd3aee18888031d73233c4104eb789ba15a42fb4845919e21120f2c08d03c93ad601f843f0eb610f2759c039016a057c0254eb1916a1f42757c09100353ab646688d88407080410187368ae31d6c2b8803f09ae10fa755c03f09ae10f2754c4d909293a9e53783c916313a9605a815d03c53a8e386871505ee3a8627080949d3f034c29a4e9d8e561cc42b94e9b89a617da74cc0170816103408783590e6d223e467888e9d2f0564066810a9d2b29341e48b009d27184c748c4d30a1d3a3e01c80b704fa0132746c0bb065515de2bb872d0ae13a2e113863c9d1315cc2b8875b1d0d39ee2048e7a9d0f1344742c03f080e10fa741c03901720132740c61309a617ea73fc03909a210fa73ec0390172012a73dc4a71cf3133c2464e7789a210f273ac223003539ce2d68e718ede220c737c8e311a539b617e82aa9cd70814153468d8ed61a8c239868c9cd31dac3558e67858639963b7881d117e236a731c7350e5a08f41c44e618ed611cc2d94e5f91c6238272ec0dd030d396e29385290035396610282f90499395e3b585c70a3a16b272ac6a7093d2cde2c4859b166d394e59e85831691394627784f316cd) (ReplayFast.packedGroup 6 0x33dc137801f018e01143d188cf0fae203c0bb818f2055419e01d8129019a33dc137801f01860eb40df80a3006202bc02a8fed03e23694832818f02ee1f6c46587a7008a05346ed5065815e418e16b806a9fdb030c1d6805505c20a648208811031e23440358823202505260a48d5b1fda370a822c03b02ba04a27f6cde505d63d7e02981f3075a0a6440888d1108e06fc1b28fec829304dc8228f5f1aae1f2c6c09063196a064c1b289990292056c0d941498076250c0a48129019a33ea831cd81014e355c0df803505c202b41b28259009604cc0ad8cfb0322074c3f987f5119622d44038827046641363368314809700ec0254f5f85c201540f987cb1ebe413464f8d49056a0a4c40888d11046096482d5061813a0ad40c98816a0bf030c066904120bb41740c98191191d4176653819519d9205e02a83ad0532205c44b87b52082000402f505b85c2413a7afc1f3006a0b8401d80ad209a35240dc80a706ca0964787880711963d7c82b504d83e6015401a82e1075a0a6440988cb100e0d9482650039026232c403803505c2400a827c0a7061d40561498817112e1ed480a805ea0670d94819504180aa06fc1d6904102ed41161708dc11aa601540df83ad0f9635f40538ffd19620ad40c98295102e225c3da87df20b93ff605383ad037e0b8401d80ad208a0ac4035818f0fb23d7c0e947d980aa1fd43f888b511a220543ec8ffca08b0b841d680a7015a06fc02a803b052a204446887f11046211c1878fed049e0e5480b81d3032233da7abcf5710213ede7db82948f9700ec0ae80b5009504de09b87cb1b9238046af8de91a6e0b7c0de81f30fa2362405390451982064c1b4813d1e5941166af87d11b12029c0f980c9037a014c16f80ad06d2096409e8f2d20aa07cc16f803500720a4c7b88813102218fc46588d10f9e1ee408c80870a9e10d425b84431c451f460f980c9037a014c16f80350fa2330415a82931026232c403836920991f460f982df006a0da412c8f0f101222d440387d11196045c40981390526340c1588fa08f971f2c6ad8dc31bca34cc02981bf075a0bac0f9837320891f2e828905b209e355c6978cb5013a1f2c6c08193027a41660df8fc71f7a074a3e5c039016a3d7c3e5504f85c201540f99059209e347282ec05f000205da82cc1f300aa00d4170837320ba0dcc0f98055006a0b841d690590531417664f82b50526416682c8812a0b70b846e08d531a5a32c402a81bf075a032415a8295102e225c3ef8177032606546be90539d6633da828d0390092355c69787cb028a37e23e5c3731f8e1f2c467883304b20e9c3b28df89e8f19ac18a404985c2414468e81c306e60124829905b014e3522024c1f300aa00d40568039026601241278f0f100e232c4098293056204f409c8f471a91416e1b981c303e600d417090531a92415c82cc8cb100e413282bc055015a1fcc40981d3052641560c78ff0a0a707cc02a8035015a0964787880b100e225c46587d31026045c14980c505623d1e7a38ce4a0a307cc02a82e1209f0eb414c88131196201c01a82e1205a413612c8f0e9f8f06fc01a83731f8d40e605680391b82354c6968055075a06fc81c80ab014e37646be8ddb209e3d7c826504f9a5a03241d680ad05c2413c815504d819200cc40988171196225c3e787df023205fc2a785550b46377474dc6131d3540e669680c91b820eb4170903902664134827c18f205a3f52826c039015a012412782e100d640ac1588eb8a07334b401981bf1b820eb405682e1209a063c81590391025413669680c9006606fc1d6805502ee1f6c81cc8cb0f9e40b47e34137826e40e46af504b814601140118e1f056201bc2568f679c4e11a47144445806a3f9c22287a30c7e233c7b35049802e14440874fe7808a008c7f38e1ea08f003c00b843e826f04dc6e18dc11882354c696902d1fbd40ae02a82951fe30ac40354fdf9fbe06fc01882e11f8e1f3c46588491fd93f7e0a18dda9e4b175c2ea8fdf07cd04de815902d05d600d47f88c291ab6355c68e80a304b601540f981c31fca3c3c7928d49100e04dc4658ce510263e8415882929fe30bac02981bf1fe20eb40f990458532204446888471fd93fc67f88de4a08700fc2224ff185d606fc6978c4704b63fc2820c7dd053140fe2fd85fd207b14ac2e04fbb8da21e2a3eecfbb0fb940ee05e850aa05740ac81c81bf205a40ec6e18dc1188234b4170826f014605047f68f5b109b225c426503b837e0bac818903b189e34cc65d814101323c9281dc2eb037e40cc6978c471fe3028c7f8503385d600d40df8fed20663c3a7e9cfd3101540c612c9030a07337247008c571a6e0b7c051825b028240de0de903586d23c92819c80711962122818c25f189d40be81685bf159940b61b283671a5940ae6a98d5f1852356c68e82eb04b60dcc051814103863c92431c84f10c53ec646787d69f0700347d8880a8f23029c02b8f830c121e443db5029818a04d408b4f45818a3d12026c0390099409e067801aa04b048406f4f919f220a62811c2fd0df116ae2d58e6ea01300d48045021816a3cea3dec7bd010d3e0e25c8f829fb700d47ed501f817e40762688094a03702fc26980949ed73dac0315019849e013278ec03b1e39405e0ad804890ab3cd442a5015831e078a809c2b1061d40467de81d89e97)) (q (ReplayFast.packedGroup 6 0xec80b48b5919a230a453c8cd114d21fe466887e9147235c464486591ae21923f2c8d70fc91e564658794906b232c41a47fd91961ff23e3c8cb0f8d21464678ff28f1f233c3c7484390a2210a418c8511061207e428881e8fdb21443f648a191462282445c8a311152206451888090ef228c43b4869914621a23f5c8a30fd5101645f8404915f22fc4574867917e219a3ccc8e30f3122a647188a8909f213c45c4899909e226244bc897116d200644b8800912b22d444a4837916a20da3fac8b50fe91e4e46887928ff723443fd476f91be1dba469c8dd0edd232646a876e918f234c3b748c591b61dba460c8d90edd1ca6464872890d7231c3944853918a1ca23ccc8c10e51133643584cc880b214c202400d8f3200323cbc79700191e563ca800c8f271e4c006478f8f1e0032787c0a100623e22755c3ad037e0b9c1f04147806206d4051814704b6007c0c88f889d2700d48074e77819200cc79e481d836a207272cc03d1f5d20a63b58fc48ef71d9c3bd480f807e39da403c0bd1d25091601e8244849b00f41264249807a0922123c03d048d092e01e824a887f00fc21f412f807604ba098c03b026104b601d812c825700ec0954441807e1102221c03f088510f601f843c9007103c75547d7807a39623e7c1ab02be41a23e2c0ad007240640258d530baa02b46e0906f010d1e9e16b8da4810f04cc05680391b860b7402a8eb9010e07c40c790631b4917560568f3a86271c043838ddf1bb204a61818f9a810f03240de8033061e3c344128829096e232c44b80950f9e1f7c181811902f2377c2a785d50b460c4c6ee8dd90c2617da025c137010e37247008d5f1bd20b7c02981f302523624053804b19820ad412c8eb8809738040948d89014e357c0da8de903e6014c16f803517f22fdc0258c5704b60f8c681907f026638a475c82b108d2389c059904b00d61e9c0c788cb0fe6074a1f1c25b014e06d40f9805305be00d406381470322007c7bf87a3119e1e3c3eb8803101e00341f1881c809738040948d89014e357c0da8de903e60b7c01a804b0266056c68182590322074c82b87f5119622d44038827209a3d8a025c0ad009504a66f481f31abe014c70082df1e52340c0948cc1013a0ad401281951f7104a66af8f291a06031c6f481f300a6380416f803517f22fdc057814918ae028c12d801f025204cc7bf87a30f4a233c468878f1006203c3e2800d1ec63c3c14986210ea20d8415882b70f6f01ac0c787af81ea146473741299e52340c6af814918ae38040518de903e6014c16f8035007604a409780d901ae41a40c785c10f5e020c0e08e2b0ad638a439b814d1efe1e8c4678f790c4a25ca3d7c7af029a38a23d7c01f04b6028c06381f300a60b7c01a8bf917ee3dfc3d188cf0f1e1f5c401880f001a05dc1f1c1791ec63c3c14986210a420ebc3a882b71cdd05260578f1c810f04dc0a483e320e20b8404387af1aa630a464f8d571a92096c02882b503e60a4c7ab905a8f5f06fc3d780350f6e311c65a8d810146096c00e819302a23e267c480448f6f014c17083ad03e60a643db825b20051ede1708c2d20c230423d7c05305c237046208d7d19620eb40518193003a0ad47db4087a0e6355c65a8c471e5233ec0a581951b82311c12d80a3006a06fc029801f05c23dfc3d187a50f4e233c46888cb0f6e1ebc412808700c20c5424b84b70df6139c81d8df6a0e70b8402a90731aa630a464f81f30146096c15a8eb99d720a4a839c0551e520b840df83ad210a07cc14c8813119641ca843cc1b032a3042842c055196233dc15a80c7032a0a543ee81769e5300ec0ac8f2887c705241f190719ab6370c7f6cde500a60eb417581f31fd9207602980c7032205da1f1c149026e00ec17083e31aae370462381bf0146096c40e8d8120e233ec066907f026637e41b289df15a609fc8429087016611a46fb508780d6063c796869f03da4202842c21d21071a7c840c631003541fe066907d807604a283dc4ad0a1541c6051814703223e247bf481d9b82096c05182e1015e2074099815919f63dfc3d388cb104a0c3c837c2b120cf06bc035481d9b8200ec09480cd19f637e40a683651285202e45f881c87c70b840a4813720ce0f8c099881120e230a46a480a304b606e46b6836520de202c4018897119e1fdc41981d920f3166c1d3507183e6015417083ad1fdb0a6440988cb20e12046620846d1bb50f8e83c83e3185235241b2815112851ee60dc825b014607cc01a805505c2051c7bf87a30f4e233c46587b7101e1fcc4128087052607640e98315056213ac0c78f731ad50f8e01d87b91e520f8a3dcc2e100aa07cc1d68299102223443dc88131196201c3ca81bf006a031c8208191185a028c12d801f010e3d8c00684b70c7e0fec216843f1b250f8e170805503e60eb414c881111a2211c41187b91026232c40381bf006a00ec60d80a304b6021c7b1831507c612dc31f86fb0d6a1dc468986f701163fb4094507985c200ec6208d531afa028c0df83ad20ee3ca467b5077828e064483ac7d903a5419e02a82e1029204dc83381f320d604cc0ac90731196204c14c83ad185233948368f2120dd41ce1709071900e41be01a836520623c3a836c0a31efd41ae0d79069815e078a833c0af00aa0b840a481371882354c01880a3037e0eb4833813302b2) (q (ReplayFast.packedGroup 6 0x6fc02981f30532204c40a8f6f1f163cfc425823507ce1d247b58d850326026c0bd88171f9e176415e86c11f1323843bb4f6b9c0207cc0eb8cff05ce0eb41af829910263e2c116824f20620e2e05a815f1e6d075e0ca8f5c829b012414a804b06be05341c58d571bd232d46c081bf032609640eb8c47003a054478741d7996a36046ab8193013a06fc0298bef17e23dac7c4819304b2027416f80031eb20b0400481bf00a608cc79e880510123ce47be8f350fea2084030817903ae074c47185c909e205547d7c8d31f4722843054f8984b23e247c6c1551bf13e260e987f30fee20d43cd83a70cd6238a7b5c25905be00d41168f2d10123c5c79c81331e761fd43df88210172075c7b588e2829b0a5412c804b052a0e2c6ab8049196a0e0c04e87cb188e00740a68f170f5601147bfc1571bf13c2605e8508829b37a465a8383188e0b7c1af822d046600240f78da71eea053467d8159019a04ac3af8385035a0d620a6c09d037e014c16f803502960534784906c9eeb063c0ca8cfb02b23dd27bcc86911a5133620f853a829b007404e82df1eb20b040df8bef17e205343d187a50f563ec44228f7d0f3605e41f280610d821924266414d829a0112266c31507ca139c2ec88a309990e2e14a82df0092012c1af81f30716327c15a8f7905250e2e0f982df07163de64098f8b04b208b2423cf8b1d250e2e14c8293075a0ad46604049852a01241c58e011fda356a1c5c049052a012c1af838b1aae37a462381bf04b6028c4238d81028e33ec7bc81331bf211a46fb80b31efe000c7878045031e1eac7c6806a9eff0b7c1168f2d1e72063c4108f8900d53de60a8835f119a34bc12d82df1efe08b400181ef1ef23c3a7c6c79b1f130ac482d4f7f86be233469780a310123c5c3fa87ab03a63fbc7bcc18f1eea369a423c0a304b637a40df805305be00d41af83830076211c099812102b233ec83687a30f563ce442288510f3608b411983e5096e0c540f6863f0ee21b0437d8dfd21061bba423c35f108e07bc7bbcda71ec706bc832484787c633ec12d82df045a3c5c3d587b9029b05346fc47b9a0da33ec1f1c1ab20d10e2e14a82df009200d4025835f00aa07cc1c587b918ae2fdc5fc8d5f1b12096c05188cd036a0f8c7498d371a0620144048f1700763dbc3fa87ab0f7e0a4c25b82b31b5e211c09981251fce38a422b8e22908f3dd40c7815101463d8c0ea80b309d2389a3dcc1f305be0d7c3dc825b18520eb475582991ede211a3dcc1f305be0d7c749880510123dbc3fa883705320a4c1d682b3185235246a780a30f7223340dc8ce51a3a3ddc09981d920f235b27bbcf75031e074c0a98d6c9eeb03341ac8f7182561d7c1c2438b83e60b7c1af8f7118ae096c74988051e2e3dbc3d5829305623e841c58d029ee30d7c81881f305be3a4c4028f171ede1eac14c8293075a0ac46148fa119ca0e2e0a5906c80930a54025835f009238046ad8de505ce0eb40df81f3026f3dd414c404980920a54025835f026e0e2c6c08259014e355c0da82df0baa04cc0ad8cfb0322074c3f987f71f1620d43cd8f4784663d1c1d34f6b89d637da1c5c2df015a07cc1c58d5f1a9206e405382591d263e2c7d29056871709641c54f5d818e394a1c5c1f305be3a4c4028f6f05320a4c1d682b11b123e540da818f0baa04cc7964049852a012c1af80491c02356c6f282e7075a07cc14c88131f1608b41278f9f07070e0c397838a809302b40248de91e3a4142024c0ad1e3a01223e8c765074d012614a80491a6e1f446af429580960d7c6a98dc91b82370c1d682e71eba32c415a8295102a212c7554f5d9aa637240df8dc105ce0eb46e1804b06be3dac62080a31fbe34b401d8f711afa0f847ae8849108e33dc41a8f6f019a0a6414a81ed00120ac400d8fd5031e40ac03980b320920d340a8826f07453dc66a98fdf1a5a028c0df82e7075a3dc4099815919ee09bc00f83e1008a3e1c4244f71a0d23dc40d58cf69ee33dc48344f75902a212c1f04f719aa6031c17383ad031e3f527b5cd531b92370417383ad1b86012c1af90391ffa35f475287cf031e33dc0638fd49ec700c48254f5d836a41da792c1c71e493cb60538f2c9d730b7475c481785ce205a7acc0511eb13d2e0288f6a9e2700d47894f3d806a3d2a774c7671eed39560288f5c8ae315c42b94e5385ce4102148c0550521238e170831491bf132c80348dd85d63ffa46dc0371f191566261855891b31d9c7ba48d7966e394a46ac1b72051234601f901e919f06dc7fa48cd836e3f92465c0511ff523261728f7091871db47d148bf8ece3ba2022c03100891a3e3b4868e8d171da434546898ed21a222d8c76b0b6116b63b585ac82ef014c0bb422d806a08b2031c05100c50a5e02a829685270154149417980a605e20bfc05302fd017e028805e88ef015c23b4437806e10da0bdc05302f508c601a8230846b00d411a422f806a08ba119c0350465047e019811e823300cc08c411b8066046a08ec0330239045e019811680c30144030406580a2019245cc4f11ca90d4e39e83528a831cec2a0453f8e7614fa29ec73b0a790a6602a829888f3015c23c47778ece1dda1d8c76d076116ce3b585b28b5f1dac2d743b58eda0ed21d9c76d076514ee39d853a8ef31d9c3bc477d8ece1df214ac055052905f6029817c916f) (ReplayFast.packedGroup 6 0xd7c6cd8d930ad204c25efc46b1b2d2f763c185fe8fbb05dc3ee82988f4f021c0068bdf17ba028c03181f3006a0b7402a804919da031c836801f0f461e9479c8f8f0f1e3c7c1168f6d05260a64310835f0ea20ac415b83af0f4e1eba818d07d002a3ff6142822a8f4f0eac0c7816d00d6214404580b307f2365c25f84bd1b3a1e0c6cd4087801a018c05787a702663d840a580a3010e3d8c6794be789be3a123d3d06b1ec61e9a5f2c4ad1a1d1ede83690311a2211a422b8d0f1d0e342a3d3cffd03e600d416e80551ed634a40ac87a719e60ac415b80c720da007c3d187a50f1e3ce478f822d1eda1d441b0862117ce2f9405787b6a063028c83680450046341a7fec0a305ba0acc1b647a7814607cc16e836d052633cc4098f8720d9003603181f300aa00343d38ffd194e0ad404e8eb89ffb04cc7fe8097013a3cec6084ffd83e601548148ffd182140a60999020a01f07cc02a8ccf1ffb0ad475c47a7801a04cc3d385d51859211e42388129feb0fcc1f887571fcf0c0c3c247a7801a04cc3d383e31fcd1e9e0578fa4886b192425d8f12801b018c0068097013a10d46538c111e3a405a21ac00d015601ec04b806305ba012421a8c2d1b2e00e43d388c91eda0c2c406884f0d8e3fd23d3c0390c9219146c98d9d09a23a5a21ac063086a3d8c3d34ff98d9231ca3d3c1f305ba30d4159829310263e2c116835f0f4e306c7948ff88f4f1e9c61a44359d66018c7b184349b9b3dac69f4c5f8eae1e1221ac43502ba3dac69487a719bd10d604b8f3a801b018c0f982dd1b9a00346538c2d056a0a4c4098fd91f161ed4116835f086a3ff47b5907f1a4510d6653905d1ff633b2006c1f3006a0b7402a900f18220ad446482930c7e204c7ec8f511f161ed4116835f203e3ca461181bd019204643df854f086a12dc632904307f6101c006802918bd407e60890871ff6306a807ceb3201d406640488370745403e05a8f3b02ba405c15a900ea02f3dac64c500f83e60b741498fd90f6a3dac66f8c99200f00940ca805ea0070c0c7ffc4df01293fee012805e9b9b018c6e68ffb185a02b479d8ffd82b63fb27fdc0af0356078c0af81591ff33dac6114dcd80c607cc0248dcd185a02b47fc8f81056201bc6cc8ffb095a11846c74ffb88ce365a7c0c2dd1f020a4a7fcc0ad00721c1c3808d971feb04a46ce4ff3896e1ad404a83031b393fb67b58d229b9b37347f3cc1b0f4e3d8c61a4fe58d3a2cb27efc78306060fda6e6cdcd1f8b0ac40d78f949a7b39fc69e4fb999be3dae1b48f5b9d263c9c73b4e978606025272ac30307e137360318bf383e6015475c406384e2018a275c88110d50ea6056804c86270d7c1d583f083f3220c2e485ac80c7018c6be80a703f2310418980a7036a05445f982b109d6008c6e683a9031e01ac059846b1bb10ea60a88031014e0b7479781d3096e1fdc3cd83150df611ac1d444eb8062029c16e8055008a3c3c3d187a90f56063c42887f50f3601ac0ec8315016613ac6ec4bf385ba01541878eb9104a000c5f5cf8700892fa60da8191003e3c3a3e2c0b30aa312b403743a99bb202cc83d436d83e200841b1c2931ff201120fcc0631afa029c02481f9062732c40c982b505ba01547ac80031d7107ee01381f100be3ed414941f99afa029c0da8beb17d20b7405685d502660c4c070815b1bb634b40fc82b11f2a063c0e987f70f360d8c18a41f98192029c04381b505ba01541878eb9104a209c0fc81fb1ea220d43fa8117023207641b685510b0a1e641d4882b06a50c4e6be80ad0072029c0da82dd19ee06440e987f70f360c4c18a436380720c4a1acc2b1031e3e52043c05505663d6a031c049010e32c415a809d00c62fcc12780b5071633dc0ca80c7004a017c3d887c71ea23e7c79b8d2d026639dc1c780f280c732c404e82b505ba018c67b8195004a3d62031ccb1013a0ad45f58be905ba3acc620801d06b204cc0ac80451a5a376c3d187a50f5606f406487c51e863e3c7be879b06c60db408c829300c60c442a881fb0d4e39ba1acc01d1ed6369404e82b505ba3f14044808b017a376472a8d2d019a3ca4095837f1f7203341ac8e970a46080c39b8545081a006a72ac01d037a050472a87c5097a12fc1af8ddd1bbe1e0c1fb4fc5803a078c7dcc18f00be1ec47c3804502ae376a7dbcf2300893dae04e82b500aa3d6e0f88eb8810f09c40434bf384de3102043cbf3010d3806206840b0e6d2fd6099835f007205746968033037a39dc75887bd096e02541f783031bbe132c25f8ddd1bb2184c81f4bf386be2fd467b87a717e52fd616e8fa10f9e0f8c1588c41026605640518d2d037a3d6c73b8fd91d620a4c3d4800300891f160228f231ced021e0438c4104de021c62087c517e73d8c6d247c581460b7401082b303e21e9c1498cf710260f8c7c381330089155e3ab85eb0f09021e13880490f9e33dc0638039015e0b74043818f029234b40de81390f8a01ec0558dd91bb60c4c5f981190a9e15542ab8ddd1ba23a6c40785310b812fce3e687d31e6a225c0bb83ab07e20fcc18187710d92377a3d3c2dd05660a56015814c810f1f3c67b80af05ba3e54834806d056205746968087015637642568dcd005a1e9c0a6c1f106a20a4c10b804b8ffa204a024c04b06be0a5401a8049029a38046ad8de517e62fd465d82e7075a)))) (q (q (ReplayFast.packedGroup 6 0x3ff6203843c9e5f0964623801d008a1e9478f8f7d0f463ce416f90371a5e3cbc11681ed001207bc6d38ffd19f60334095856920d337e4818c4571be13ff6623801d032a03cc02f834d05623ff274dc259188e007402287a51e3e3df43d18fb105be40dc6978053006a0f544288e9b02b237e467d80c7032a05e40bb80f301ea018402f8517069e14e435583b1107e2104433888b093e12f42d64e9b806a0b7c0298259188e007402287a310a212dc79c8fb1206e34bc797822d0466002431f90310256005c066904319f637c40ca84bb098e05e46fb8dfb0b463a6a818c63f188e40c46fd84bd098e37dc6f88e871bde118c6fc50318ad219246f84f2f988e007402287ab0f361e9478f835f20fa3ca40618cfb032a03cc1a88f2f1b4d0f8e006806305be355c12c87cf188e40dc697804907c6056467d801f20da40c43d2504d86fe0de439b503184b22f7c7bb495789ba255a809c2df0c8a1c043634bdf8ff607bc1a8821a8f73101442943e385be096462390371a5e00ec0578bdf038237ec7508dfd0f720f8c83487a30f4a1eac67d818f1e723c7c3cd80c7003e03cc1a88da71e5e08cc31f864d028e37c2750c3031d41051e26e81469e5f0d341af901320612f7e05782df04b240dc697803b00a600d4797815919f6031c83687a31f62214425b904d012a37dc1818dfd099613246fd8df10c2615a45ef85f69e5f02bc16f8259206e34bc01d8053006a0f543dc83e320d21e8c3d28cfb031e3ec44288f1f018e007c0bc8177096e03cc07a8517012a0d3c18183b11bfa210426590708f9f00346ab80b51e5e1f3a846c3511d73017c07987c70f611f3e00687cf196a018c6ab804907aa40840ae815f1a5e3ae467d508b86d239dc824cf2704653ae60128195018e09645f78bf105be0da473b87cd0fa63c7c79a8f1701e603d40bc8177045a08cc1a78517076207dc323904a8f9f02d40248063001a09646ab82df1d721f3c797c1bd0d691f3e3e78cfb018e02d40298bef17e200d41ea8f2f045a08cc00181f703ea3e9c7e787bb1e3e3cd47a881171a5e0574834818f02f205dc07a86470762145c8254fa7807212dc04a83030c8a37f2797c0b510123ac408b86b49d7302d41b486b59e3a34ba006c06303e6003415a809d00aa096475c400d801a1ad25f9c15b1e751ad61b190491ad9051e2b48442801b018c024800d028e1ad40aa8cd08d6b1ad43d38c108d6b096480b81b503921ad40c7905d02b6422a35ac259014e0b7c01a8f2f03a61fcc3fb87ef1f161e6c7b683150d6a335418187ae828f0034031804917e63e9c0a8825b014e07cc02a81471d720ac481c80b308d64232847c40720f542362368e44a083137421e414784b606d405381f300aa00d47b581471d72337c158803b208202cc68784691a214106035806f031e3cbc7879041004612b46834fa79f4e403e0aa8c6e9f4f029c12c81f300aa3ae415881b51ed6308c01d8fa7031e01ac0598c6d18de182480781d8a117033483e810906be0d3480cd0191d253e9e12c80a705be00d479781d3096e1fcc3fb8f8b0f363db418a863f0d6a1bec63983031f4e02543c180b318e212f463650899c92132c72350858f063e9a841c3691ced2fce056806304b22fca0fdc2b903f541fe063881d01e60cd41d840639aa6018c6e0507b8ad210f283cceb10f2d41de2368e12a0e713442845063a0c612ec01f8e0aa0e3222c2d64bdf97be07a2826d04d097600fc6f8506b9072231a832c40708513ef6302855503aa3ef408c4ebb85be19143808ebb045d418e25b84bf20c302541818e16a0a319143248e172006382a826c4b7097e02541818dfca097210c3944fa786061bda5f9c00d00c63cec5f982b100d60f3c1b1813317e60ac4035818f036a07cc16e8f2d1f4e2a22824c76516a92fce0538bf2a08312dc68784bf1d2e344a80ac4bd18e61e0c638500f81160b743d787ee9fcf0d7c1f847b79fce0fc21b1c6250d3d0036031825900190ade2039042810f0ac4037400d80c607cc16e800d0146021c15b8ca7056a007414988131f0e3fcc02242b7810e00340318049056e022c05e80a303e60b741b1900f0f6e0ad41498f811fb21ed427788ca86c7028c0f982dd06c640543d18f391f1e08b4149835f056a3ca480b5015808a0074667846919a10d8e16e8363179b1e8c3d7c1f320810d8e051906d008a007464742b7810e0034051806303e60b7415b87af0266056480b82b5003a0d8a3dbc15719a11ebe0f990150f4f11b466842b7810e0034051806303e600d416e80550f4e04cc3db82b7056a2f2c5e68c8f018e007c83687a30f4a3e1c79c8f8f0f1e3c7c1168f6d053218841b583610f5e18fc1fd84b7086610fc66547af8f7605b43d749578ad2410a3dbc13303e60b7446482930c7e204c7c387b68f4f021c006806303e6405464787a706be3a4c78b87ab12ae41b23d3c06303e6003480a808712ae1e9a80ac0a305ba015415a801d2029255e0a58c8e8f4f01240f183cb07e20c0c34e8956810f00340438ff30f4d2f7e2d18bde9fe7055c6cc4bdf831e05e23d3c087001a018c02487a717be3fca820cf391f1e40fe116831305312f7e0598bde9fe73dac69180cd1b323fcc81dc2b1207306c40354ff38076028c0f9803505ba015446482931f02204c7ec8ff31f161efc11681c108ae) (ReplayFast.packedGroup 6 0x3e42408cc6d1f2a333a016c02d1021370e1278da49b83024c2844da585a20c926a9c5a302fd34b630981e8997732c43d180450002000c7294cb1875a0b9c7d88f8f0aaa002414c488f85aa01aa304c283064915561d681bf02ed00b6006802d04d632ea14bc2e7075a223a016cd531b8218246be802d1962003465d809b032606d401382b900be08663d987f503a500b60068d531b8218246be802d1b9206d401c89dd1a6636940f8821900f201ec0548dd90516377414b8dc302b634b46ed80c90aaa04643e68f6f05260ac46f2c1b11f29370e6998da503e2354c6f78cf6852f063c0c88f9519ee0ac40ad8d2d052e376a145c2f5203508666998da5036a02dc01c8dc304320ba46ef828b19ee056c6968ddb01923ef46f2428b83e2031c015835100c61f0c3e48fb11002207414582169a670bd467f42199b860bd405b803903e2381467b815b1a5a08646994e0583e237be063802b06a2018c10dc7c91002086a6e1c2f5036a02dc01c8053031e06447ca886d19ee0ac46d2815b03e234b46ed8dc3010a0ba46ef82971bcb3a846ee4297819206d42aa860502321f343ea8f6f11320a5c0b885da9b8700cc1498f6f1f9e086625b8094809707c4149804b0431356e37b86f50c561a7a699c1b500a600cc06487bd0fba3ac41d58fe71ced00b617383ad005a32c40c9809b111d00b61d682e7016e2774699802d19ee056c696902d01923f52016c3ad018e20741ac8e530fb636940f680030f8e09f40164d33875a0b9c0c78191205633dc40a815b10962fd68168eaa911f06d483a4609801a37046a9860917ea32c4447815d02be34b467b8d3300f232ec29cc0250a7134ce0ca80c91bb60bd405b80391a660ba46ef8d5b1b4a09f419687651456361636980949ab7009415c908c9a6707ec65dce8f1b49223e17a80b71d8a078c0f58da5031e1804447809f1cfa3762447c2b9004e07c40fd805f0102021417487b10f5a377c7a887fd1f1e223c10b829706a20eac67b83f107ea0d7c3b887831cee377469685df019a153c0954bf585ea02dc4ee815f19ee2fd403c8cbb1b4a33fe13e8fb2997700ac627cfc502992fd66ed8039012a2fd41748ddf09aa137c6ec844f1ba12fd66a9815d1a5a03240de80330072025425b80530f7a2fd43df8f3f07e23f641d58c4f2055277605b8f3a8c1337046a9800d1b920eb43048cb11976369413e838b1f3e33dc1c1902d032a27741e58982997707c40eb90528c13354c6e481bf1b820eb4006860902ba057c696902d19ee032408b83590f9a369479a886d189f063c0bb46099b82354c6e4800d1d8a36941ac8cf7086b0b547d0435983e20b9c063802b1ca60d640a6402d81e60b4c1a6822a801b00340168435189e055c7094435a05236140aa8e1287c7213c406402d801a00b483b8c4e8583033409841479e723db2024c03b025100b60068dc304c200341f18d851b863794024802d012e026c0548cbb1c22384c6f2803920a22324158806f095a118470240ad8c7e10fa016cdc31ab63dac6998d85036a07cc02982e5006a10d40ad8cff018e06443ee83ab005a384c04680b91c22182422d844f03aa381470587ef080e2144160843c805b056c67f8e13015a32ec012803905ca051c01684551c15051e01a8fcf10a23c7c3f780f50b1e0752056c03903e60b9401a80ad1bde382c01688511e261fbc31f81d5028e181470a402d83e60b9401a84b720c6025470883031c2e132c70a81470ad218fc4078f6d07f6101c4028793005a38126f7c1f305ca00d46f787bf1e263c5c3268e931c2e0d7c72a4def896e132483044359b86356c7b58d331b0a06d40f9805305ca00d42ea8cbb03263cec04680b91c2237bc21a8e0a9bdf2fac160856910a2385470987ef0c0a07525f5c12b002e10f25efcf7d0fe10f8e05a83e30f9f093c0264539857205321f1c00d1bca370c6ad8f6b0f9634ca160c4bb097a382c2b48e1480c700ac1a880f2801b003403182c106c33dfc62342c1a0523e346c0406380c6003412c8d5700920f8c6c081b50582311c1b08cb5003a064c787436185be09640da84e706c237da273c4691bf10d8605380b306c2063c0e98f0f0fee008c3cd8def061e021e256808686c302cc035806d056212b41878def104a008c5f542c19b02355c0da80a704b20b7c1ea8bdf0326074c3f987f71f1620d43cd8f471aae360405382df04b21f3c8418d2f036a064c0e987f30f8e1fc47be8f35006a014c3f788510fee1e6c18a830f0582139c1af83611e5d139e0c9815b19f637e4063802520fe018407a883f09ce14e4433849e9e5f355c6c08193036a2fbc5f8907d018605dc74dd06b07612f7e16f82590f9e420c69781b5014e014c01a8cb5015a2f7c74d815b19f606440e987f30fde3e2c4288fa704653a6e2ea8cb497bf32d416f82590f9e420c69781b5014e0f541b085d502b633ec0c881d30fe21fdc79a879b103a0c3c18a83b10d5220fc40582c500562f7a3e7c1b5014e1f4c7a1879b0fde0c3c0e982b1031e064c7ca8cb487c7018c00682591aae0b7c02483e3012e028c62386b50072422c32286491bfa400c6f843e38092018c00682591aae0b7c3e78c47206e34bc1f18cb5003a01143d28f1f1d3607046fd8f2f02b237e467d80c7032a03d429c8def188e41b4818507189c24212836c4dd211d)) (q (ReplayFast.packedGroup 6 0x3c9469147b59e3a0bd417281f31e5e093c1c5832505620a4c4098fd91ea21ed48038f8da106337a797c2f505ca1ebc3d68e1103f60a54694827d07160c9466f82b11ff538460c7819503c6057c7dc4147828e384479781471c22329c7b0c1b511a93d1e368869c9c2300e417a82e503e6015401a8095096e3d1c1278e11036a1efc7ec8fdd05253d1e01c82f5012a12dc17288d5036a07046cd8ea1051613746ce8d971b2619347b6880d109e1bfc3634f2f84a63a3c6564e119a66334e1298d789963094c69448d58072205e17a87ff812a12dc3ec4149836a06f4691414780720bd40a3815d1d4a3b140f58149195a1ff41298095096e17b43ec81c119a51ff61e583f48fb30b940f98055006a1eec3df8f8b1fb240fa0a3c2f505ca051c0c78295193206ac7b18cdf1a52031c12987c780c60a5e3d787c2852b0bd417281f3037a03243ee83ab07e20d7c7ad82971ced051e17a82e503c6057c0a38c9919be21b47ca8d290562094c14a414785ca07cc01a81bd028e405c8418297849e1f341928f6f05620a4a0a3c03900aa3e5404a82b1096e3e4a065c02d05ca07cc02a8035001a032c05b80b1017602fc6148c57185a30446ec8c6d075a064c3ec87dd053232c40ea80011ede1eb47e784e500c1032e016800d0196357c61481471a9206e414b8c9f0f8e34743fe836503a605ec3f947fd83e6063c0cb8ce5019a22dc0ad824f04fa04246a7834d06ca009c15c8217074620dc3ff47c786e6051c6a481b91ada098474988091d621fd441b811d03b216141d34297828e35240dc82e503e60d9482b817b9f1605ea0fcc2e503e600d446a802b018a1f343e98f1f1ede3c5c0798293042a3a4a0a3c2e5028e063c14b8c9f03f207ec68e8e111a9d0a5e0d58ce506ca0a5c68e815d1f3e3b141278d4f1d260d444048837074a1d946b6429786ca06ac67281c3018a045c3e98f1702f70984749414785ca07cc0bd8c9f03f234740ae8ec51a9e0ae40a341f985ca07cc1b981c303f233941c5824f04fa3a4c6a7880505723dbc14941f985ca07cc02a8035004a031408b87cd0fa63ac43c98f170f7a0fec11a84b7086618fc21f8d6682f70b940f9886d1f2a353c158814784a60a4c1b28846819700b417281f300aa00d400681470f8e37643fe8297177e2f0462b8c2d075a394c40b87d90532032c15e81d5102a3dbc79f8fcf118e07e40bd429785ca07ec14b8e8f1b5d0a5e17281fb03e6075c7ed8f471ec2056c76282971af11ff602c82e503e6063c0c9905d185a36241d6829910263d443fe8fc71a46417c0ad88b71d8a04241278d79069a009c15c82168f8f0b940f98055006a37743e38c57075a06fc0eb88171fb60a6460d82b11846204c40a8f6f1e523e2c4258fcf06be08d41f38e930d82093c6398eb785ee0c923e3c2e503f61f1c6d7827d1f3e3e323e3c2e503e60eb472981d71fb60a6406188131f161f1c0ae90451d8a0d7c6798e93049e0e2a6eec05905ca07cc0c781951022315c84383ad0532204c7a88fc7184605640f148119022340c1c5824f1ed63a9469b481185ca07cc1d6829910263d447c58fc71d4a1f1e66f838b049e40b47494147805a0b940f98055006a00344088ddd1bb2051c62b8c2d075a3f6c3ec82991846075440a8f6f0076180479f8fcf02f612dc2d185c918e23adc04a8c6505ee13246394147828e330414b8ca6828f00b40068fa717e637647978fa71b120b940f98055006a340c06381471c5a0bdc3e3829305620c94195827d0e1636bc71380630f863c7c7d888510fe205e425e84bb1f7a07523e3c8130f8e018c67f8dae828f3cbc68180c7009a0b94127827d028d3ef62d186011c563adc7114fa79e5e3e367928d369eff0bdc7d94f2f85ca07cc1d68e531fb60a6406388131f163d1c7978f61852e33b27a3c2971a453776408802d03e6377462b8c111ca63f6c0638c23183637be0ac8f609bbb204401682e503e637bc66083ad1ca63f6c14c80c3018e32644099045191e22dc7c5835f1bb937be0d78dee828f36bc0318645028e1f0a792c7cf1ed5385e06387c71ea2018c6678daf1c2309f47cf4e0b85ca07cc1d68e531fb60a64063881319be3e2c70b8f9e9bbb093c7494811805a0b940f98055006a20447088dd91bba315c1d68e0a9bbb0b940f98f251bb93cbe70b88b69e4b063c17281f31f2a0ac414988131ea23c946c481911a062fcc6674f25831e3e54158804d1cab07cc172829310263e2c70bc24f1c2b0d947494e119022063c01682e503e6015401a8def18ae0eb40df8e0b8532204c7b78f511f9e3f1c25b8c231c0b00ec04a4def805a0b940f9800d1bde33041d6829910263d447e38ea5193137be17281f310da3e54158829310263d447c58ea5199e3f1c8168d2904a63a4a667d0831a6d20460c7802d001a20446678c1105aa2372667c2e503e6333c6eeccc120ba0eb414c88131ea23f1c5f98c98999f063c6674dd9837e06d46c448dd831e01aa408c00d05ee0b940f98055006a07a4408861311ba315c6398c71075a06fc2658f9091bb003417b81e90c260b9402a80351d4a0e0c6678cc119aa334c64c83ad205a40bc2658f2511b9204600682f700aa20446ee8ccf18ae37646394ccf9f2a0c5c0264811801a333c16a8810826f0eb40df8365026d377602a8cc119aa37661d681bf097e) (q (ReplayFast.packedGroup 6 0xbd405b80391a5e0da484187d31e2e08b411882ed0c9237f47ff8df0828f00340118c47005a051c0a4c25307b1051e0118de9001a311c05b8d57005a052415e81471b4e09f46d2414786ca0bac0f7822d10123ac47e38d2f106e02dc0a383a2857b008c65a8de9005a00341b280b71aae024c17b8dfd057a369c13e83e31b02064c82c89851a5e22dc0d943e384fa3e7c1c1869d13cd0af60df82eb00a600d40f78027045a20144048f171d621efc7e384bf099613246978df71bf637c42b48beb101e056c1fd8cfb018e1e4a0a4cc471bd202dc6ab82bd029233fc6d342bd988e0af41ecce8f1b4d0af617b8dfd0126311c1b281bf05d602dc029803503de08b440288091e2e3c7c75887bf1f8e132c2648d2f1bf637c42b48beb009a056c18b8cfb11ba05ce063806282930d9417581ef045a202475888371f8e0e8c697814786a2032e5f98cfa804700b400680cb028e008c0a48c9f04be00745eb8bd507aa0b940f980450f463ce47c78e9305320a4c19b83b3057a41aa0a4c25f004605243d18fef008a353c00f886d036233920a4c2f505ca1eba011c25f004607040da82f505ca07cc02a803507c60f640a48ca71b36007402287a31e723e3c7498f6d05320d7c31f83ab02e60fe43c7878307f6367432689571b25107626e904287b30f641f1c02303820f8c20e836d00761114145846b086511167b18dba88673d8c6db441d816207040da82f50292366c01d8e05051613746cb84531b250f8e17a82e5179a3fba011c25f00460b9417a8bcd07c51016416835287c7011400e87a687b30bd417280bb0f5e1e8c022801d003e405c7978c8e8047097c17280230f4607cc7c7829907563ce4749835f05ea0fc2011c25f1fde0114011801f01620f6443682d300de06c4683846b17c90f6605882f50ffe3c921b6cf631e49051e0658147001a00b41b68d5f04be327c00e80450f463ce470a436d9abe0db412f81b91a920f643d18fef008a353c00f886d035633921ecc2e503e63ce47c78e9307b20a621b6cd5f06da352412f80b105ca07cc1b28e93100a20247b787f5052641540e9436d9abe0b940f9825f06ca3a4c4028f171ede1eac14980450562007c7d08ce483f71d5c2f58788828f032c016800d028e02c405d80bf1ece376417281f3075a0a6412f8432828f032c016825f028d075e64c81d719bd051e065802d05ca07cc02a8035001a07ec1b681bf1bb22fdc5fc81471982007402287a30f4a3ce47c78f7d1e3e3a4c7b6829906be1d441d7816d02e63ca4030878f1a06188407a8519083a214c3248404828f06fc6ec82e503e6051c7d08d03018e007c02287a30f4a3e3c78f829902da018c7b18dae86db003401680cb03f60b940f98055006a0f8c21982990eda0eb41d78bf71982007402287a30f4a1ea479c88511efa3c7c3fa8e931eda12dc1af875106da340c7948d89032601840ea84970c021394713850d0e161914716436d9f620db2219c2e500aa00d44098f6f1f0e3e2c7e780451eda12dc011801d085e18fc6638e8519950f8e006802d019607ec17283e3028e10cc6c48be92072340a219c03b05ca07cc02a80351f42340c063801f008a1e8c79c88510f1e3db425b83fb0866025471182f7088a38b42b484cb1c550f8e17281f300aa00d41d68cbb0532063c4098f6f10da3e1c7c58fcf1fde01147b684b7004610bc31f8db11d0a36ca1b6c0c7032a1e3c0bc806101ea18842198521083a1ee20fdc2e503e60db469b83ad19760a640c788131f0e3fbc0228d29003a07ea1b6c2e5206d07ee4368c98828f0ac4169836d1b5d032e016800d0196051c6148817016e0bd417281f303f60c94158829310263e2c749835f07920fc20fdc3e31a3a1b1404180b705ea0b940f9827d03f635240dd8d6f0fde3a4c7b6835f0c8a0fdc3c18d7083f7353c752818f03f606bc64f48d58dce1e121f1c3e3102f094c7478d4e87c702dc17281f30d8a020c0e28d6f07c61fbe17a8805101a3dbc427829905260eac15883f506561dc43c186fb0d9235c2362c0b711a90f8e1b48e92828f0bd40a3808d016e02c405d80bf182230b4636819307c6308c13081b505ca1ebc3ec87ef097e12ec25e81d518e6319463886010ad21e0c2fe43e3836a0bd417281f300aa00d406487dd07560fc41fa835f1cee3ac43de84bf2029051e130814707c630b40da8219184600ec40b43e3828e0b9410c8c2300760bd43da8f1d182207ec61a8dc3028e3d840e08c7105ca0bd410c8c230f5e1eb401d8f1d07c61bec19582b11e5e407a1f1c2e51f7a07a43fe87710f0631cc32286c507c63db27dec61318da119c6374f6185ea051c10c8c230fff00ec3ff4f2f82b206b60d681e29e3b0bd41728f63012a30d425b82530fb207046388ea109ba31cc632864d11923db4158880d0656213c37d86c68f6b0b940c781e302b2306c843886d186a094c0158ff1029908661308f6a828f0bd4172814700b21ed478e8f2f03f63d8412788b7043206d47478d7884330b940fd8e8f049e35e4679802504323f7402f4f6185ea3ee47b08d789f7300e413e88b7036602544c482d106521b4c34e4f2f80b20bd417281f3031e064c82e80cd116e056c127827d021235e41a6802705721ebc3fc82169e3b1ed41728f1d03f609847974fa78c4a18da797ce8f1e4b3dac6944f1d8326) (ReplayFast.packedGroup 6 0xe2c7628d4f057239520a3c0cb00f504de29c8e931a9e202413e8eb11f3e3474062811680f733947478d4f06ca0d44129901880c3008c016800d00c2098403d817b026e025c608809b185a027c63682f503e63dac6118f2902b20d7c0f18e930ffa3e2c3b88146826f098404b81f517e604da0fac09702be06b20ebc5230a8905ee03d80cb04c20bd404b8f6b184637bc61680a918da01244688c7318ca0526326903b119103d604b87ce81970b546f2407b85ea07cc03b8079019601ec60d90871822031c04f87dd18da0eac1f883f506be1dc40bd814680f70bd40f9807500ee01e404b803500f6417407a80c70fba1db41d78261026e3ee40a4809b179632b40158173029a1f0c15d8fb11e721e3c0bc8e931eda14843a886211cdd052665385391af104de80b809b1fd901ee17a81f300f601e404b813702ba3a9476287fd0ee20f441e58e8d064a0fc437d824f06be3a4c402880d1ede213c14986c90292335415c8dbc82931b74702413785ea07cc03c8097026e093c19282b10526204c7a88f8d0292027c0ca82951d0634fa0a4d083193104de03c8097202e384414a8cdf0a723a3c69440cb85ea07cc03d807700f2025c0658bbf1782306c0638137029230b43ee80a9075e31b41308f6b184600ec024828b11a231cc6388c650c9a3db44648805101a3cd442d884f02f21b1c36685d70b4e1aa43b98437080639ba0a3c07b00f2025c40988b105260ac419586fb0e163fe209bc2f51ec630d412987af1ed61f0c61187b502e5032e04b87cf012e01e406582f503e6051c70281d7015204dc10c804911a2086c15882931192204c40a8f8b1e7e3a4c1af83f1075620740fa421b85ea01bc27d832a84330bd403c8d0f1a6636dc14b8172826f0bd404b88dd032204dc158804911a223240facd130c9a342a0ebc2f519da34cc0638d790056053415888dd0f8d051e0f9807500f200d47f680a91b9a3a3c79281471ed6337c0b980c700561f0c79c878f1eda0fec31f86491a79051e7b58146826f06440548d0e819706bc1d1406180c200b40f9802300f2032c04b81370f9e3dac5f98d36826f07cc03c8097075a0a6440988151f16212c70a824f116e2fd2065c13718ad018601681f3004601d403c8097001a01840eb80cb03ea3d7c6818d89018e02a47138e8f1b5e094c0f980350056053403182b10f8601bc79c878f095a3db41fd8e1f0c7e39fc1fe8e2283eb03d40638e531982026c6c440f599da026c64740cb805a07cc0068023012e01e403081d703ea032c0ae8ec5043203d40638e5304a636ba10cc1f71a06330429c8dae83ef07cc0e940cb8196086469b41f583e6382c6818e1710263f1414941d798ae3d7460d40cb83e63f6c0eb4061831e0184065905d10da03d40c88cd281eb094c67940cb80c2093c0c78ddd019603d47cf8c1081eb093c4368f9f04a630d2065c1f301ea032c0f9886d1f2a0ac414988131ea2333c7e38cb0819733040658c9881eb07cc62b8c2301970eb47e38fad053101860c781f501963774030827d10da3e7c80b40cb83e6074c07a406183ea063c6ee80611d4a032a0fac1f318ae074e1d68365108e0a62065cf250196405c0158f9502fb0ac40a641499836064461641479a46064466f40f59a0606446c440cb98ae308c1b98f5a80c3204460d4023805a0034182802317e22fbc065814704be05f407a8cb5003a01143d28f7d00be018435581490422399a0d8c6dd0f090526011800d005a032c0a3825f01ea32d400e804502fa1e947be805f056201040a480bf09ce37da0a4c2f50c1103d607a8cfb036205220bec0f519f6097c6ab818f029232d400e8193008a36043d180bb03c63d0c0ac84e4829302c444740f584be0f546ab8305018e007c02287a30f4a3ec47be8f1f029205cc07980f5069e074c65a805f00c21aac161881b1072220c1d8817702fa070428b85ac83a7355c12f801f008a1e9478f814902e6369c3d18f43210634bc7c382f500a600d4058886d05a63d8c7028d81096e06d43dd82ed06561ff436e8dfc8293097c00f80450f4a1fec0c78195196a02c4436806b1b4e0ac40f78f98828f032c0118d57005a00346f482eb04be0d940a38da7206e34bc0df8bef060a052467d81d3196a007402287a30f4a3ec479c8f7d045a00240fa805f02f239a403041f5832636047ba8f2883a70bac12f8365028e369c169886d1f42063c6c08f0f03a6000c3f98f8b04590526175825f06ca051c81b8d2f037e014c5f78bf1006a0c14063801f008a1e8c3d28fb11e7221447be8f1f045a08cc25b81f703ea19143238dfd05ee052465a819500c205e402f80f50d56145c161881f0e51052601d80b10129051e0f78fef1e4208b2065c023005a0034623814702920bd462380b71aae0af465a80cb064a086c11844e5a10634ba118c3d11309086e0ca819319f60e2c6c040cb816e09f46d382311a5e032c01381ef06a2065410d8172846309f46d3802703de014c01a80c906d2420c3e687d30f263c5c1fd822d04620bb431f86491bfa37c4222c4df087d0af662380b71aae0af40da81bd0d6a360215ecc471a66369c17a80b7057a381422280cb096e07bc17a8053006a031c015835100c61f0c3e48fb110a220040bb82ed042e0eac6fe82b107ea1b741954445831e0e8e16a8f94857b311c6998da703de))))) (q (q (q (ReplayFast.packedGroup 6 0x2efe381831492af035409848e789ba110a40ac4d7102923760db8f53023922de1e182fb07e122c602e84a5052b0a540ce471b911623a444488af0d621a2438d8776865f02c40374327865e022c193488f8a2a15ec29e48538a2a15ec3bd853d10e6239a423c52b0b7920b60678184903f1cc431b481d8a4a151240bc2fd05992056207843e902302cc037480189561ffe20484288ffb1cac31c47ef8e6618ea3f4c5cb0c191f8e29285468fbb14942a547c98a4a109c2a547c7844e0d723e1c1250f731d7c2bc47b58ebe0e1a3d7c5c50eed1eae73282c48f531cc431b840b08511e9e10f801a8f4b148c2a347a386720d723c9c4850b811dce213863a8e5313fc30d46c98ebe04941c346c58a7a1ad643b88d28caf189434c4647890a16ea310c7eb11a5182643885d10b4f227430545518ebe04942b945398c52006a273c5cb0b6113963f6819c886b145c219c88710e614f2216c2fb07e9100e27886a709410fee314862700350c8629285ba86330c6419043e78dbe1b7404a81df0a0a18621f1c6df0129077e0ef809487b303bc0ce43af915e23121d2c8390fc50e8e44585b08717189431c436d918e0cd441c83b486d7219c4444361866a0ed2189c05700a213c425041d383a640b41b48dc885a7134c2828094857b136c37942bb8a2e16ca14bc2fb07860fe214ac8670fd10956003822e846302bc04a421b875a0f9a10cc491092a102425a41f9843206f40fc42198432346c0e28d628433070c0df81c71a41085e05e8d2c83f307040df8d3a83db07b462482ef18a907de17083e083eb18ac34c41ed85c60b8462d41eb85ee1c2c26a86f283a740b469b41af8bde06b629585ba834303540c2417d8b6e39720bdc7570f0d05ce02f8bdf03a903ce29585e30b7501d60b4907c805b033c0d08184804706140c480dd0b75007e15981f11f010036006801f005a008c1b0402d80ea00b4079801e828f18cc84040f382a23fca043c6510cae1cda03ac02d003e01d40ab8d6c80eb003400f8075005a021c05d81330359021e05d8133028e03cc04382f503c607ac3fe861307a20f2c74683f10e1605ea0a3c46b0296343a079c1410296337a043c2e5010e052c681402d803e03cc016900f185903ce00f8133001a02ec0d680f3028d05363ac8784829317ac30a41479836053c63740f78176078a079c0bb1f4901d600f802d188201d40a88d7c8197104c208873680eb007c099802d188200340a58cf7017606b2031c3cf0215018602a82e7075a3e42016c00d003e008e09989dc803f0034016802300f201840318c470142029404c8d811bee32d421a8d571eee007c17a88d120d1007e12a81ef19f6007c0638de906a20d94116880510123c7c41b80f7074a16546fc406380c2008c03a807700f200b400680631b0203cc04d80cb196903ce6c08d5717de2fc401a8cfb1d1e031c0c88da703de00ac0b987c31f623ce43c7881d02f2148412981ef045a08bc310833706ca0dac82583b080c73acc016802300c2018c65a82611aae01dc03c800d19f6065407982f507b2031c0f781730f863ec479c8177062608b2079c0611aae018c65a8cfb032a0094011809f1bee01e4016800d01e634bc0ae8e7c81e737a406383731f8e1f343e98f1f1e2e03cc116834d03da07bc6d3827d05a208aa031ceb3001a00b4011806100c6355c03c8cfb029234cc6d3802b06a206bc0f78ea51f2a34bc15881472105018e12980631b4d05266f4836519f605240c7814d1b4e07bc0b9822d1e721f0a0a6c27d1efe0f8a0a4cea510da3e546978da705623f1c0f7802b06a2051e10b88010fa5018e0d7886c80c3008c03c8097005a003403080a1014a02640318d491ad6327c12f814705ea234422c8d66828f357c0f983651d2620147b7906f052503d61b980c51d263c9c08b40638046018404c80630f4d021e12f81f680c7008c03080a50142025c016800d00c6097c04382f5086a365c7f6804911a236740a48d92810f018c0118061014200b40f98079010e074c6c4408783e63e84158829310263d447c58e9306be3ca48168cce80c7008c030802d001a03d412f82f5014a02840f9807500f2025c01a806319da365c063801f1fda01244688d9d1b2619347b688c9100a0ac43c983fd0aa2363a031c2f5014a07cc03b8079012e1ebc3e18087018e007c0a388d100c605340c787fd0fba0db41d5803b00920fc4145817b86fe1e120a6c86d1b66115c6dc406385ea01e43d7801f018e1f0c020814d031e018a0a6c2f500f2025c0f181e902ca381427c817d00e1051e219817320aa0532043c2f51a1e23447b58d0b19be0124689844d0c9a341c04388c8826f380421440f58046018405280a1005a07cc03a807700f200d400680f51b1233b46cb83ad018e007c14c87dd1026063c7c5879510da0fec6bc82551eda10b431f807b1b2503d6030802d04be008c0308079005a003407a801f03ee01e404b81af10da01ac0be8dae81eb07cc0e98d0280f7134421f4061804601dc03c802d001a0184614807b193e026c6a4826101ea3acc67240f58a7204dc6a7836904fa3e7c68e407b819601ec6af807919ca051c07a8d49015235ac03d8d5f1a66353c672802b05ea01e404b814d05623e5410d818f1c0a34741b481f8828f34cc6a7802b04a6313a03dc07b028e327c04d8d4902be) (ReplayFast.packedGroup 6 0x136c3894fb19e5e059a7d6c8b5115a1a3a7d2c86f1cbe3e427d1c39313313e7e45a88ac9f331ce439d8a9a9f231acc62048dd806623727c7c94f086225524fec39d13f93e3617e870e9f03081417c82ae9eff022c1578f79802a06127bbc0cf021d3dd66788d150c0e345a1b6c76d06d9139639d80ef09c93db65aa8f6b87262b4a55dc7670ed22aea001c4c500050c1e16e830680030b840004173813605ca030c1bf00c13d6604e8f589b3b097c6ce4bbf81562efa7b3c4d30bf922c635588b08c0712f4301421b85ce086a07ac1c301e93aee12e8eba9da71ccc7694df188b237c26c7c1c11b1d1c6e350871a9ec70bd461a43138d4e0c4a148c2e70521238e05388e291bf071c46f48db85d2236a2acc0370ab13d8613c8fca8ca31d5c3284d498d4235225f7c30117dd31960598c649197026446542cd85f60b32735c2f91cd53d7e029805506c13d762708f5b85fa02527abc73d0eda23127a9c34107093b4e1e283c91da53d3605790669e8307f41244f398e6a0e22783c2771e0d3cbe09782c102d13cae05980709e4f136c17e86950de53c960f7825304593c8e27087830bf50c360f9830c9c3f17c44234ccb99963582656ce1f195a353266eccdd184a04e460e4f218e9e1d143a58bb6982b33740a2814f829e305275ec75d0c46197a6eccdd91d793c7e05b832c9bb311646ec4be9803a2fa2780c5631e0105de06e81769e3b3c9c08e4f0f83de0bac1164efd819a056c0854ed98a4a16f2766c09f097e3d2a762c7371c023a6e317801a9d0b101c40741df83ba077c2f4812a9cd308147664e6785d60d9479e4be981322fa4022414d87ea05341f84e558c62120c34c46f183fa0932377c6ef01261bc2729cc1d02823382411c2651e32208c18745878b02161c2c68b809c5b145c29d4ddd83de37725f2cbe50c2138ae2dc8186859b0edc1664bd7836e029c5eb4e279f823f646364e238a6a1cda70fc1970322328a70bc75f0719384631b8e0b8e62152a466c373119937f631186368f3b176c44c87d489ef1e7427b4dfb88aa118462e4df188ca11b471c4def801e0f341e881089bd307cc7894de585ca3db264cc75f1931208e3fd88229bbb09446d24dd988d611b471f4dcd8c4618e2627c7310e5615d2333c6230c75198e333872b0cc5309e00e8f4098331d043bb4c17890a1a62479c75511e5303e0de8c4e981b303460c8c0b0326305a606cc0d181e06546134c0d832e06446064dbd8a2a14ea048c091007e00ec2fe8dbd0bf5372601f803b1b87148c2ba4dbd8a5615d2610c145184133760a8814b0282337208fc2351e4e047a6ddcead1b6f3e8c47448f3807e00f436b866691db23cc4764db3807e00f46d8c6230cc913ae3a784eb1dd936be28a8eed0c1621ec44d41f7837207da6d3cf230239369616f8f129b3b050481a4d9b855e0f241544d9783de0bb41174d93802600645f8ce5b0a912186757843e8fbf023404587830df11ece204848c8b6f06e47954179818e06540bc44778eb21e1a0bbc5b70319002677d8244800711dc363889710c100061d682b5000605dc000800917e1000e3ef8f3f1fb21ecc148800300bd363e2d4817e97e30b745f84d23837a032408f4d0f806607143df48c98a5a206620b8736861b0b9411a430b88fa06ba183c0370c9a015c34381f3060e3c4c11788c9101a0c2c42786c6860f0c1c14988191ede213c7e7830d0d8d0c1e18483071a1e1b1a481c0bd0c2d23de26d8691082e123a328c5eb0aae07ec3d28cb51a46185479483790a4615bc2a28e870ca21cda478c841111616ba444c8af111123be10c84b091db23b447880ef11dd23ce48188f301d623da481c0e901ce240a6c4c76b066e05c476c4d818dae35f63aa87849af3148c6b8c75f0e6d35be29585bb102a15e240bc62506c6205c34c47ff8ffe18da6b5c62505361a6a6b3c6ab00ba358e46288670949357e3af856e9aaf006c72d854701fe03f40f14d4f8b9616b245ccf7911713526357861f0d1134fe3a8861f1cdd34f63aa8efc9a771cec19b8d3787b6333a699c3d5199d34be2008f309a5b13c47d74d2997ca1832691c5230bd61d5c2b94d2190d621dc29d4d1d90ee21aa68dc6ad0ef1344e35683d50f0d343e44b87be89cb13943b74d0b88e61a22683c28d0d15340e23985ac99ff145c29e4cfb8a2a160429e4cf78eda1ad2679c83110f133b600e804499cb17142d7483f915e20fa66fc6230e6d0ebe1d7868a99ab23843bc479f8f3e1c22669c28d1ab1333e3b68c72999734140ca8cc2998f1a9c4694cc18b9616ba650c1970322328265dc6b50a7532d62f5861699631b443894cad832a32aa653c2f9040a091a64fc2f303fa09dc1234c99824a148c2a285730aea13747424c738d4a0a3474d420b8416083439b4c71910a22743064c6d80aa0b743df4c6590220f440364c57898a10043268436989f03245eb4c49908e12520a1c1430239180e30185de988f0f0c0c24c418e921de261ac0bb012930b626f844298530bc41648c2383fe0a9a60dc017179a396c0854c118a5a159c209873697ef00ec5fb4bf990e622b25fbc03f0aed2fd626f878497e702f40578c9097e30ad402f8fb51f812fbe32d824c97d33f2402f4be59142234a5efc2fb01292f5e0198f4c97ab17ac1f94bcd8c5a2f2e3ae873697830b741878f571f81)) (q (ReplayFast.packedGroup 6 0x1e5a51bca370d561a8c52c4a3796ba1a945284a35946a2a4451b510d8a2e16ba70bc1251c2d442e00c842896c721c4451876b0e421da45b1853a9797188c5e54ba58ed22e92884c5c51489330628b8cc0941b19c45064b63883e2d8a883c59721e941d683a8a72941b19e450651058c52087c31d4b838b362e0a881c58f15d544067948e88a1ff166c5944aada1fa2ab42c78a9aa1fb166c2ca8a9695bf165456f50fba1f20e3e56b838f140143e61ce839313bd305660a8cdca1ef0e7449750f592ee163c4b350f3872224ea878c4d308fa12ba877c39d13e543ae26c85fca1d343ac2c7859b21d1161e875858f0b36259c2c38b78a1d743bc2ca90eaa1df2dd42c48b80a1db10f433150eb8afa2e42874c58316f1439e30f86af0d152ad633a866d15692aae8738aab0b8e2a92873c5d10b962a7a4ebc6750cf2275a872c95702c12a463558a90a1c716842c4896aa1c302342fb43499b1638bc3038e32868f0d1c1a4801aa1bf18a41074391a15a0e4456b50dd8ed61da45d143918722256a825d04b0965436e17882a8a1b31cd439683eb070d2db6204848e94db0d1c314873694ab29b435186a514a929b653686ab16d9432686486a50d4229ba535ca6b0d461a945294a6b94d61aac5b550d78ba216146db8c18a1ab1d7411e86230cc1434e2e88b34a1a32d241c98acea19f0904866c6650cc2137c21e50cb840608aa5d2c7670ed62e9251dc76b14751286278805d094143265dc86a914d5431e00d83471d8943163b390c389da359a860c1cf1a5142fe2ad887f110d42f626790bba032123a85cc6290c6d42de28e85ac96772cec38650b585e61c3a859c75d0c5e1cda858c0b100d542be2eb85cb172142b61c9839f128542ae276860aa153040c70847a7868235e21b8c3710f4d429e233846108aa38da84cc629043e18e21b8c3712132109c40e50978eb61cda847c39914e5415e3528a5a9faf0d041e248aba12e22ac5224fc98a2e3db628a8b8c97f30e4c568437186e21e9a5a3c61d0c6d268626789a0948b1aec3a487769477145c65d49a189fe1242453c9a720ad1e9e80c908f0929169e2e8877686e3426423e85a70f4e1b7c1b88d81121a2cac04a85030ce61c5419189f28c9f1cb43c443718b4e0f241b88bf915110dc67b6873b0f4e1ab41e590671b0211bc3b483710c9e26844c689a5133214543a986a50c3e2d1a327cf6d0f4e1ab48338d8101de193c35288a714760e4c5a84a3b86661da439d861f0ea21a2445688b5072628ce28a8b3c914f2b5c5688acb0c3e14542bf8a448c9f29341c98a3a86e33db43d386ad20ce360423787690e7628cc5438a7315021a9430f87510a2a10c42be8689115a21fc45388b50abe0dc43274f6d8eae387c1dc878897f3419c7b64b4786663e7c3444a4597f21a223ccc3330ea21e623d3c78b0f0a1cb41dc85bc8b4f42642d3906b09022cc453f890d073a27cc3d385398a7218e22d3d099214a169a4d3cfcd0e29169e1e49099079641ac2d3873b090211bc4d189a7135a263447a87690d4a163c46988c515a622bc4d090970a5629144d24b3b9fae1c52569c8a1110221dc3a585150ba23f222d3d099214a169a55dc341148f1d741c445a78b4e2d242d38a4701de2d6c2378abb0ece1cec5aa86a50b1e1dbc46988c5106221dc457853d212e1c9c5a8909b06a52aee1e48a4c948f169c5464a459b9a1d6c77545a787922aec07790a9148a169c5a386a50b2a291a2d3c5910726291c3528ad30682429c40185a71675291e3b3873b0ede234c41888770a7a1504393841b20fa0d4a522ca470b220e4c51d8341214e200c52285a78ba2223c721887108a2169a854c73b16ae293c5a587690d4a234c1c9887715b2223c1a090a7167d2aee1e4909920d6120439d846f15762a3c47f8a3315121a9446288af212e2a1c6e686790f4e274a853c52b1abe1d7c66f881499771cec65d4bd7818a2f5a852c4ff0c29428e27f870ca1430c8c18d80949033105440c509f918a22bc84b509d9b9a198c3888ebd1e0d426e1088dcca1334064847848ea12f187c35d8688946b1a943518a34a12b02fc1924d1b9a361c32849c0bf2009424626d8094a11f133c846c4db0e19128e02e88d310d2128a843c4290c7542165989083a05a29fa840c9ab1f473e8c4c8507f873a27e283ec2110c7941de059806ca0eb0e5c4e9506fa0da123a4f8c39d13e141b62678fb4a0d714cc0c185bca0d3133c247506787d6418e3ac8788a0c30c7c38a46b58d6a150282fc341179941762e88d28a0b3103c26b848ea0af136c37c50558eae1cda80ac08b011a4052829c08d0929414607f801aa097125426784b4a08b03f481250278a8a151c2049026a07f033c084503b805a185a81cc8ff206f24741c98904a06b3b7c1da5031873a27da817c39d140540b61c98ac8a0570e4c566502989b60bf480a501f8eaa19a280cc417081218da80bc20d03fe18e280ac2af00321252807c1250aed401e3988ffb8e5615ba7fcc0d5030d3fce20d863a97f32fe429e48c9919212527f8c621033d3fbe112863c9fdb13cc5f24fdd8e921acc3bb4fdb817e0cb25b9c5cb0ba22dca7eac6b10d762aca6a7c5171a9d3f2629d855b088e182a7e3c01b06923f1629787369f83145c15d8edd0a753ef65d48bb7173610c42e38e429f7314bc09387b89f6b) (q (ReplayFast.packedGroup 6 0x16ec83690ba857f4064249849509f63ed215cc2bf1bce32fc15c8daa857f32bc15982bf196d32be65782b51b512e368d48d70969729fc7168a8296472d2c5c68b22a3fb198c8798802945319e43388a28a2cb06048b24d718a5635c2876d0f321d9394e0498e52a3f70bc417b869aa3f318941e59181a30218e28fbc2f1054d47ce6fe91f31b9947d68d591af0e1d47ce7828428a35b2ae4192c2f506493ade8d78eb69ca70234192420183fe0ab20a5c201045504e6729814b027230928c0c6250ffe4772843c01504552c4e204801a94cb0064843471f8ece3e648d68b130e3e2aa45878a6517452c4e8f985cb16260f6c8c051f3961e0f6c5744c73a032123238fca6b235a172c5898ee90e3e1d246398bb2a35b294c5308a5b235a447253dca7b147147c620a848ca3df04ac1c451ed8e6218ea8adc54b0206479a532c33518e529065208a6495bf166c56f4b67a252471a520cb6717022e743558a40a25346e48944f998e7a3e6285ccf2122b51f161e787c5217218f28f5c1251dee1ed48f4c2ff048d479e8c189d3a1ee24ec1d089d2a1730f443e290b9045543ae87585c0a3cb0c0c37c51e3886237ca8f0c4dd087d477e3388afa9f9b3f3453851dd8c4a195c34f81ff2369471e19c8d709ee3471c5264e0d9ee20e0a703c6a514592b3656685cb159d31466288e07089a38327b4c093087e3da28edc44b18d1476603d84450e21475e299818123ae3db688a85c09cc339847b651d78b7616f424781811d5d47567308f6d16f93ef62fc8fbc97af015c2628bd69b671cbc6d98346a3a71b3c32b51ab8e2a46ac38751d18eba46a439b51cf95ea2eec5b88ba903a711cc0e951c7a38e2cc28e6c67913a5472e35582c680071a1c00151c991521a2a430c40710c146968d289dea38f2b5c5808d3b16a9471603a8160a3870cd466750e38b36438a8e0c53b0a2a46fe54091bd873a27d28ddd0ef14fd46de1c48ecb81b21cda55cc08b07e92a963528cba953b2a747658aa48d6b1cec35a4a7b94f60a3455c4fcd97760a3458d47c587a21f148db80b11f9a0c928dcc75f1f8946de1e887c50e2946d634f86d5054d3f46312869f1fa218e28d9c33d067e006a8d4c3432351459e01e808f22cd46c638991af8116023437c51ad94ca172c53051ab89aa14228d4c3450035469e2698508a34b0f6c4f451a38602091a8d0c5fd09c2467e2698710a33b1ddc3a48b50a3372c041ed8ad6971b13b43084b738ba22e324b5cb7312d5441e2e285baa1eb441c87a859d170142b65a58b3f0b8e2d0a83fd07f15092b6e3518ada8b1b1634856502f951e40bc5ad51998ebe14bc1a28736a32f396c00d80ff0a8d2dee5bd8b48a32b0e748c9c67113f545c633889d4970745c42ca8b82a32304942a885770a5a10fa7decfbd1761463e2e59130a31b357c3af918b8e6a0e128c4c95d16b60e7c54751878e7a0db2881d10315c543fe87f8b310b1e2d2287fc59521fd45c65c5858f176145be5ad859516652dee586916e96eb2d6c4bac67116a525c68b88b4a92d72dd42eb8b7a92d325a44b885d712d525be4ba85c712dd4616214810d067238028c1ca8d14020e6c4ad439595ae28041ca895a96272c1c5878b05223a2c4a586cb410b962d22584cb0d1d962c228c0cae915ba2b8c88e8aeaa2ff09d41388261187145f606880d30e6d45ee1a28384a2f3076c04a517787ea0e128bac18d036545ce5638ac9223a2b328b8cb3f16462d0c59985c7223945be5908b41223a2cc287bc39f21ed45b61ce89fea0ff41fc5a4516b83e6018283ac4ed20e945a65428a8314fa29fc2e5911ca2cf00ec1fa8382a2cb14cc2de50f99506175c5404b958e862e521c7c94f071d41d620f858f1c750e3e1c78a8c929f43e483a458d8b1a15fc2c68599129d458e298848e8b1b2c942c6894ca15b42b459e858112b511ee258821908f63aa25bbc5950b122dda8b0c5891649457e2ca8b26a2bb145c88f50f38eb61982856cb790b16259a847d0ad211e43ca8adc749172545662038440a2af3cec1424d1b8e82239468d4b358a2e145459a511fa23e231a7d5c74b1f561dda8aac08d0bfd454e1f686df0f0d0f9e1f387849cc3145c28e8b7889f3140427c80949113222473051518eb61cdc74dc62d1d35453e859801aa29b10842a54fab9f5615728a5c75b1d89452639385ae87230e445465147951e0e4c56c514586661d3445a4ef78ebe3bda8a1d02b1505450636b8d810e1e0a2c3864e2785ba389a381c0ab0e060b8c7bd486b8ea60ccc435449f8856197a1b5c36b093d44fe3de88950bb544f638e85ae97cb13c45f249698b9617444b450d38b96434a89dc5f308fa16fa89cc4d90bed44de26d8819092944d64448688a267006429a5131a2364432897c473093d44b606590428bf715cc2ba84dd0bf500261808008a25702342fe51298a5a39d24a1c3971285449e3aa8786a24b14b482a4f0388de3c0a891c4d9092144862968736a23f220c2d746098b1e1824765511d883e13b42c78ee79dce38b288dc88710e638b2768c51d0b8e3b4288cc41f1975445e3b387691775445626c848ea227107c76551118ed2228a887c1ff21b52d76397878695b7145c239858f083e13b429d849f1523219c43a4a41883e28ea51ec393147a1aac3518a40947b2b6c3528a3c94b311743054a519e7e) (ReplayFast.packedGroup 6 0x35d471983ad23bd068e07c86370c4e412c06a81a302c50306008806f2132108c06087310e660d241acc01b01f245940c080df0b82048c23e85fc8693030431a86230e661cc4037842308360f2c008909908fe0ab4127853901f22d5c59180df0226048409183f316ea17e452781c91e5e3dc40d9908314aa450c5b184ad21a60d247ba911b167236fc6ff868706b12ce652a90d316712c8e395873301aa2c8c0b5862316ea3dc45b1d08314aa463c8a14b578e561cc487481230bf52d2e090838896470e2491083868007000c6ff82e71c6528f609285510e6a1ed2060c0110c7201bc21183cb213211fc00d80c101f2106c5b18b23169643a40e48a3c969706cc0b484ad159b09f438a4a3d949e46a40908a3d02ca09e41c44a4f9f322b345d28a5516ae42b452786a51a512b367b8908314aa2b34306889d10e22d2c716902a8c1318245b940039bfe390c7278de31c8e19242008002959b172c56683931505030629981810b822004253847d134e03025b1c0f901aa06940b14b2381f2048c51e852f0bf52a76253908d092928f6396872f01bd11fe037862508fe25c6213863688ff004403783cb0c4a18dc31c91dd1002129c23f897103be030604a9179064603024b8c31b0daa1c42037c3d1002201bc84c81a90796077c8cb471f8eba08f486641dfa2ce40e20d4c627084a18da037c01121321ea40378dfd1b9a188c832841b1d92004c3ff91d303be0f2c1a5839103ba452c38f85c1164648240d4827d21c91c7e38f9121057d1c7e38f8a6b174a3984598471f974a420c51e8b351975077e214840700263b241e5834b2296077c2dd91a10bfa09dc36c866283bf25c48b491b080df004438f8a9d03be01bc9028b09a2c20afe9088b3083bf004438f83cb153a459c8c081df057e2c243878715235e13f490b915696130f2c3d4909906362c248bb81a51d92124e58985c0857f1c7c0ef801107962a748b391810f523e640ee8b09057e1c3c24980f30b821ab42e281a702c6044c5b1911714d62cf45ad8b5516622d445468b011a0e3c8428a861f066a3e7a683cd0716a92d8e4ba8b398ce22cac7d58b3896130c8c18d921883bf2a74008871f00df0f2c8c081df00de1c3c38a91af09fa1be48f2823907060a148ab812102ba056c8ba41df80221c7c1e58a9d063645dc8b381de953b004438f83cb23020fcc1c881dd153a0afc037870f0e2a13f437c8301050a2c8c58486170b8a17fc5b1815b224229ac6d491cea24316548414b6382c606cc091818c96470f2c8c082bf03ba1ea407985c112ae069c0b14b09953a1c7c38783cb23021ab41c881dd241e2e947cc8b75161229ac470919c96133e648418c19147a2d8c4724a9d80221c7c1c890390636486a51eca3d14691c7e8fc871f23e9000666c8dff1c3635d4719809d000129568688a848e3f1c7c8ad91888e3f00443d491f907960c8c18d871f22ee10a4203912121d2106c520827d04223e648ad8a55162e228c3b788c1113a20c44398b09153a0cd41a980e102d20724591515b80221c7c18d91f907961ea4191916722ee3b2484c8b130852101c8908a4104fa456c2dd901b1bb1456e18d9177083637642718b7b0c1319c45958b450c122ce2890d1211abd1c7e008831b064647e41e59099207243fc38f91730c6e189c8ad51739d9210a4589834b1c0248543b04a41a31a18f21c8d08f07211c7e5ba91690e3e29028b4d16921a20e4c5669172a1cb43940d951778c7a18dc13b9176a44b0e0c13b863924471ccc3958386a4033cec14151b1a4022d22037c06f102246c2910c23907e942e63a090b88cb3196439b521d8a2e14fa009c0130851077e910831b243a0fd40ef918d8c721ccc395813683bf3b2413b84290706101c09581df2319488618d91672435487e30f8b50a43b186c80d8616a437077430d82d30c2d486604a84fd0bca1862730ce611975485e11c86f8a30318948c050658c4608f48329194a42b06bc04a51958eba1992060c0470181440e023828495bf2b7c881401187a200428c1c629044218e28bbc7330e5645da7d5c5151f553fde27d8ff696e742bc5b98b9ca2b7475c00d5121a34e1c3427086f894cb18a453250cf86823bda5cac75f22412a5e7908b948f8b2a5c7168aa6802300443e28dfd1b9a188c21283cf071e479c115875d1dca433a3e2c3cf00221f14213915b084e207a3e2c0110f8a46548c192150796431a90ac011205e46548c18ee520fe48063b38a8d149a2c8459e88d70e7a1aac27691f38ba23eba863c10303ba185c0d981770a8d004690083cf1b9a37f4311838f23e6421c0a5822b0eba0904211801107120e143328661219a159436d90c707e948061e79200a427333c5cb49439286277e4ef8399125d250e1d08942a42315f459e5201a32a4802907c5c50c2d48364f88a7ca237446c6a74d0796a2293458086bb0c3e341a905c22b239b07f477b5031a0622a0a8cad19523990db6146836c979b0ce45e65209834e10a420585c0a40f1b548fd871285870a3416152058bc6480c0d28616a2c316548b052038bc6211a900cb510ce6280258bc76d0ed22c5a588c76b0eda2c428ffc4251b253f16367869a963f1aac3528b1e9f6b1d6c7e24da98ece2d545988b51148a1cec4704caf8c4a373436791dd0d3639ac8fe42bf857e406488a84938f52)))) (q (q (ReplayFast.packedGroup 6 0x14746724ceb8e621cb48c74cad995a33aa93ac6a3197544d623986a3226a16b28e4c2d11b99206e39787330cbd0b0e161828d2392206a6d1c23d050934be02e84a4994b098c139826d1b4505be2608d2e82db05b40b78f3090ab065465241d5832607522acc55910aa363a925c7550c56492a705c4271c161dca939c0170a6249c60c285c0a4df18a4110877298bf17c462f526d8cd2200c34c51bda37a2cf2935c0c5023549a6126827ea4cf0f8c2ab52658bea06c24b7c50512dd498e4d980eb132d498636f870ea4bf0c6c11c8284a4bb0d3c386525b8db62d1a4bcc6db0e1d25be0f0861a92d325a44b789789e1702ac7855259866a0a341da4cd58e9a1d9c1ed8cd4a4af18ac34d52558c56494e370869aa4a310542da8494a49f45f400d524d905a1702925c6e10cbd49261148dcca48f089431c5245884e1512527ca4f00350d3e270834ea487138426c81f4a4831d5437086609a4f06f40da81c11a4d307e01880a305ba1ef2133cc1f04ce3faa822c5250682060c822523f8a4648f63af81250ae948ee1d6868715f948e629185509daf36f428a8ed6a46f0f6c19b83b09a07147468152358646091c7e2c62b1f8948ce1b2922ea4630bf45a34c9d832e064464e522f85d608ca8c5c72d23152d4e5a98afb07b62b42916c2fd055d48ae2688442a27b09c413582611b4538f62e58e5f110644f43bb4903920618526efc73b1145374671e8dd10c86377a71ec6490c8a38f2671cce3190533ae6498ce9032633c2671cce3032633aa60fc021183d48a618186f4a44f1fd44134851827a05440aa8c24885f00dc21788508233032408c52258c4a47ec80d521b84160a9a90cc3c30045485e1058ecea42b01147f5cfeb061d054e0a98c2b0276347a60fc2670089054e0a9813f183d484606c813096db133c5b6520f866e0eca785c2e31e162efa5e0c1f105662f02904c019002e0d2c700520585ba0c52900c20505f209128fcc0d5025547d626b840f2085477e05f91db84f601328e7c4092229473626584bf0c1546c626586cca3431a04025519d8bce16f2096c0cd02592b1e563839314f9465e0928166a31f1b5c32f518da2ce46a477b5177848208aa8bac54101c20d728b9c23b012945a61138dcca2cf18b421c8664a2cb0ce48e691eaa2c3089c84c8e8b0c720d7420680fb0035105e39885bd0b82105c88a515b89b212328abc7350e5e15ca07fc51501fd452e3b38cd4a24318ac330511ba0da1b4c34c50f9913a239430586ff0eed06b62f881aca1e302f47aa479787fe00bc3cb50e584560f1c76742978fae0a5c32e8784a15b0be404a420d85560a9c1068698a15302cc254806ca11b189434d50838da21c3a81cc2250c7540ae368869a91731a9c45c5029811200ec01c81e902cd3fde48e88ff072624143ae8fbd8ce2244a7d5c695091d3e7e0b888289f070cd41d94f75821e05927b8c0ef0a813da601e803b0e661cac1c44f618da2195a7a4c8711b793cbe4d082189e1f07bc7c18f0e977f0b8c5df421b837e086a796c69520512c463b38b10962f1d9c58b4c1b8032306a69fc7691a7d16ae3b585aa9b5300cc7a44d0785be3cb2607c053181d2dfe2f5861896ef3b2408540438862010c6344b638eaa1bb43c34b57a28234f25a3c0bd1f352b363bf871287c71b741f147e788fa16ea23fc51701d214f43f38ef2869f0bdc61a41df8bce1862060cb770bc6030207fc8c110e614f465d834f08362d1c73740c18b2a166c5bf406f8b9622fa008c08b011a1bd2000c3cf07a20f2c0ef801100de000427f871506463a8c30a4001802201bc84c83cb0002109c0d486370e62152c07f81df003500061e581df018200440379099000237f431b8627030211fc566801b22ca43c42fe4acd989e006c093839088ff01bc0008dfd002218dc31381810c4a030482580670baa11fc8748a9d9be2476c631447fa13218dc31386250036060439587310c7a3da480386091d521bc48ab901b095d060640a807b095d0006060801100de4264211801b00021cc43118635000611fc8b2818123c2170423e85fd0c13049c627447f8e561cc400d847f21d217e422091890c12390c59c84511cfa392a001c00301160c6c79d828688ff3da40018359824e15d48f0857280070934900832305010006008909900de0304211801b000214cc8b281810b8211f41c88b8d0bf90006008909900de0304211801b072246a400191b921d20002001c71f0eba08f4093838880030f2c008909900de030431c8359159a0ab4211801b072246a48c484970df6063c8dc85f90882000454e847f236e0dfc3048003167246bc79d460992d22dcc1cf90f88003108c1c891a9237211042fc9099055a462431c841b00022ae479d8dd909c6182459cce4308b231e2000c5f9072246241c1922503f23d846ec84ad000225a45b9867116470e7c5434acd995e47742538815159a3762527d1a923710d661e58011213201bc06084230036035431c835907221c7c220847f07062ae41fa831b22ad11fe7b082391fee37621acc0dd01aa17ec1a4c75f0721030603780c10347109c85440c18796077c008806f2132030431b87310e66189c1ac8011018218dc31387330e6237f41e5909908fe0ab4037801b01f22d5c0d180df0242048c2208349228e3ef21a4c5f907e63dc452a90d31bfe) (q (ReplayFast.packedGroup 6 0x18fc26e843d0a9e15a463d81b712ae32240528beb181e32143c88c7c9e3b046c63f84dd087a15a463d81b70a9e478431f808504ae0da4801495786e63c74917425784ae09746408e8f190d047608d8c7f09ba10f42b48c7b036e153c8f0863f007202e48098c9712ae32241b98095023a0bf43e98c851e2e0c32809c11b18fe31ec0db929d2541029605280a9202548d608d8c7e9aa70abc24a83ab1aa5476e0aa8c92a043029c051901398fe046c605445988b2302a422c2e310893ffe33889549d8b05046054859912a21625dfc46d192522ce1b38c88908b1c0418a480da37210f208fc03f012a2f7c16d82ff05ea32146418c8703e6047c11780a3101a213c232846b2026322c6488687191e22cc73d483789be410a419c2dd05d2321c64b80bf09aa4012403c0b723b51f4605d8e048f9700f41bd87371c02036472d853488ab0d9c63d411ba522046c1278233816a013208dc7cb023648d46448c7b0466325426e8c930fa20d9c22a47d1823600e405a80950602325c8028c8705b6324c91a8c89106a20944198f43108a070c1b3814507ca2efc08e87711922153c30985fc8467046c91a8c8918f6070c1198c9705de1dd43e8883306ce21141f247d1823648d46448367192611560a287d08467046c05a803906023ffa08dcc93250a4a9408d814388aa323208dc11b2042057463d92a30266093c64188071d0e3a14642863f0a9e20dc6f2929f190e050c468411ba546093c6418039192e19149538c93204204cc0ae8c7b06d208cc2338455101232446468eb11d0e3a1426884070eb643b42a787310e66046c0618ec4a54f322c2308c92a54b119c64852a39926119c7418c90906f07cc16f825d0266057463d8369045a202441b87d0a46b48d4948d287191948d601c80b505fe02542688c912093119c6495003a09204726d2c45d1921201e26f80b500723d6a08fc6490c8a32348018c96800f0eb40bf4005800a001c08f456380aa07cc6d28235849e096c0268c0a8183325c26484cb098a323464a8c8f1926495c76187a50bc617c45c186bf01822eb42c78b86828718fc2a78c8303e6324c63d814319120c0c3ad81c5192a08d439885630cd108d663d81c5192a020c31f854f03e6324c0a18c8905ea321c1818c970eb615d4403929082870b6c04581c306e608d44048eb1023a050c0998f3b181541c62348c0aa02b196c7bf4ecb86fa04c43efc0d71d950dde17f801501b60ddc39b91b90eb609321bbc0c3002e0054089854f05fe00f43298247049a093c1af8377190a405408d87d30f3611147dc8ea120e21f7c04b86fb246a4814643501598f60514649437786ee0bfc10283c3055e1a4c6b891b903193dfe22c8c8c9dc312fc6484d9d8b8217fa3c8c3c302ee00fc26e8bdf012e1e4464380b718163b846ce8c829dc339ac18e9201194e1d741bb86550e6d1e461e1817709ba2f7c3c88c8f100616e480a8567031a1a5c7704791a5460f0c0bb84dd17be1e446494c478cf60aba3c8c033078604fc3c8818f188e3dfc45b80170c564742951c033102a478464780171926311c09f818f0f214a862a7929f0c8a08ca94fc8091d620da408e423385da0da4119529d849e3a0a94dc039016e025294cc6951b354a5e1e4922ca52b015417387baa527324c948c46d1815403616f82e5190e4034642528f8196203a6c9c80f1d0a364c584528d9c02006a945c1fd04f2091a928c45119213c4e1708c889d6b13649284de9806a1f047898863001611e25f5c0551bd12db62538b6c92af00e405c8ea0900f1ab418289570556029c63f870f100d255e26e87010c8a097416f895718fa06d40de8c7f18f615a40ae8bea92af255c6428de5101a213c363867b0d0e323c2dc8ec292af137401c82fb17be0f0c05a817718fe06dc63d85690342255c1bf83d124350aae380864504ba0b7c6ee805500a6001c6428c7d1d7608bc1e182fb05622034155884f0cf61b1a6eec2df1e2637740f98c81059a3212459c40f09ae00fc38086450d5a097416f8bdf190a07cc6f28ebb101220341598eb1109e3204363867b20b2129c64584651816203c79d88b31d6a153c295813318f63bac1b480c30235201e055880719214a261e5818ca50f115464942539d1e094c64048b3992e203c73f854f0ad218fc64a8c9309964a1c64482ef0eea071c36588b3112a177c300860518fe1e940ae8962a50f325c05c84d100762f7c64282e9101e15a464a84cb192639fc31f809505fe0bd464190ed190e07cc315825d045e203442786c70d0e323c82c84a7250b118464552838dfe1c046488c8705ea23428cfc09507c6467c0d8528186461c5405c8286a1eb43d463184531c7543d6223844d18e9258e87a85950b42166c4b1494b929629f41cf8b20a4ff158c2b38efaa4f749ec1254c21984230bc0a08d249843055c610527da3362d6a93dc6f1050d49e659889ab01de2a32890c56d0e6d32968d487b4931b0ae4656898c8f2f3ac43cb40c5818a36a2618c5ed036126c63e68f6f05212656367912084d709ac13a8c30925324a44d880eb132924be652892e8867145c21985ac994b27e40e789849873036c0c24c339872329493c8c39194a30ca61cc26904da095c61c527984ba30c293bd1fb24d31b543874e4188ba38fa63bcc7708b2390284bc523212d463e6e6926899cb) (ReplayFast.packedGroup 6 0x1cdc2b585fc862b15a441b42e98016045c06a8c7d037e01f4641803500a6036406b8021002e1ef41bb8c9505d212ec25c8c8d191e15a404391f485d3005c06b80d90016035463e81bf00a6008403e8c83006a045c3de800f096e02541bb8c95104e202400a8c91203602e46438c0b04b60c5437d82e9191a130464783e10c7e379494c8c8487c31bcc37b86910efe1cda1bbc4c7191a0ba60438444822f003c04b80a5012a1354648400b81aa31f403e8c83001e325c0058097014a025464884d109a6133c6468c95191e16a42a9811684af19ec6cd8c84822f315c42c88de8017325c06a8c7d037e01f4641803500a6008412b82e90f7e1ef43dd8f17112a215c08b854f06ee32343268437001640221bbc54f01aa31f40df80170ad2325464987750c0601ec648411781aa31f40298021037e01f4641803505d21efc44b8f17002e0ddc64a81170c9a110464641178eea01f46418021002a46c433d8d9b190a0c341af811686ef01f4641803501aa31f40298021037e0ba43df8f17002e1074646864d06ca399c792825d04be32046438e8f18150ba606b80d5099613242628c95191a323c76391f484af325c03e8c83006a035400b863f04ae1d6c3aa875d025e045c17484bf099232444078c8c85d319ec31f8c9718fa06fc02980210f7e1ef444b87f50d9a1dd464a9243026606fc00780950bfa18040f081d918fd045e06a8c7d00fa320c06b8021002a366c6428365022d095e06c80d719bd054606b80d5002e132c25f84c9192a32446468ec7101d045e0df83d5006a014c14483ad061a0f1456188091f16212c3dd86bf043501f606a8c7d00a6036406b802100fa0d7c1c0812106fa1cdc64481bf022e323401b8151047a0bac3158c970ab23e042648c85075a095c3df884d1d55095e7c08c85001e025c05280951e6e32442678c0b191e09d434389ec82a3045c646807d06fa3224093838101aa31f406c800f02a2025c05280951922133c26a84d3191e170c64b8c950f1a16a43ba8ba1171d054600a8247022e323401b80d518fa01f41be8c89037e035c06c83810e6e0d7c029802104ae325c0a88c9109761efc42681bf0042005475583e1190a0eac349922c82a3035463e807d06be0df46448117191a00541238257192e0484093800f168e135463f80950172302c0a88f8e84af093c01b81bf00a60084007801509921efc426879b08a2324412b809517e602fc63f8c87209e07dc1588eab07560a9c6424257992206fc01084d31fc6325208bc0d518fa01f41be8c89037e035c06c83810e6e049c1af80530042005c32a883723ea410c64b8c8f096e134426e8c91192a170c3c680a50b521dd44908fe080fb036406b8015049a01f464680818caa197439b407d81b2035c00a824d048a035463e802100f901fe23c83ab188d01f61758459192e132401b842b049e014c08d8c8b18fe321c0da80a70f7e1e6c4224021a52201fc03e8021191e045c64b82ef0102322208bc017002a2fbc32d8691068a1f6a040c2db001e008464784d7012a01fc03e8017002a0ba41718257190a321c34b8f6301020934122865d063a0a9c7e383c71d9605841c840818042323c26b807f05d2321434b8017068a2032010c07f00fa020403c82db0186005423785dd06be0d143f08c8906fa181c63d8377192e0ba41718c85190e30a464081f5048e201c1278c0b028200847db811686ef31ec00b865b106e14bc1bb80de8fc30d1403f807d002e0bbc1738c97190a196c34987dba37220da303c3ab0bba0d7c03e808101860df463d86071816046c63f813d022e1f3479a87db09be137464b8c9505d2363c64283c318f91f6e03e801704ae325c32d843e8cb3003c05c901c8c0f177403e837d068a005c2358c911066134464283c301be14bc21e45dd88de01fc03e82db002a09345f781f4810b32546c78c8e80ff01f40428c9705d232147c082ef00fd15661a280d506fa0b92042c08509be323426a9250810b01f416d800f002a025404282af190a0b74643929b181640543798323048d021616d800f012a01f400b8015068e0214175824d0de6091c37c832307d63c4c64342eb8ca61962042c017001e0d1c1d5807d05b6030c00a80d90a6603742978c7b092a31f464780850c7e196c64682e50ab22f7464a42e5879239a41e24085849a1be41f58d9b1fad01f664182eb05ca322464283b719060b7c64382db00fa4a6c60582eb1912003c8068c9105ca32141768c97002e0054157869307e210b41a291b90dc220dc8b9407d99060bac64482db00fa0fd41728c8505d601fe1db8c8880fb0bb464b84db191e137c646840109c23254007900d19220b9464282df190e0bac6448085010201fc03e82db018600543b886e705520abc16483ab0786320463e81ef0b52363c3ed87e10f2a226401085dd1816181c91a500d85da325c26a900c906720cc1728c829893136c3488c48a2e7114c6465013897e0bbc3dd4f9b89be0bdc94d45538aa6324a78ecc911b4b324c2278c8c9b270bdc7cd4c8b84f6198a3c8c05505663dea0a1cc930286047608e840719163694649879118f615a46c9479181723cec08d811302c5047626e803923c2324c08e8c8308ce324405c91731d05095e16d82e32025047678e811d1922137408d8c7f04ae1e4416d82df20274a6c6434791a3c2))) (q (ReplayFast.packedGroup 6 0x2c03e8c9705ee0c0c17e8301190e32246428c8320420eb401a808300fe323418a8c9507c2323c6c784c31e6501fe003807d192e0bdc6438301190609641818c8905fa321470a800700fa325c1808c83006a035463e830319120bf464283ad03e60bdc64390210016024c02980210186005c4028f8b1ede3cd43dd829902fe130433d807e8107001c03e8c970602320c17e8c8503e60bdc64390210606322404980d518fa036406b80210c7e021c646825d04c63f4c117407d800e01f464382f505e20bcc6448c851906020c40280ad0c7e0d9418640ad81062014003807d190e0bcc64182f519120bc464280ad191a0d9446d40ad800e024c823408381aa31f4003807d190e0bd464482f1190a0eb41798c8303e6002c04980210186005c7b78f35053205fc33d868700ff168c24a8c8e80fb001c04980d901ae005c00a807d190601fc64680830102410c0938248810701fc646807d1906001c0498017047610fa03fc07f181609bc01880d518fa40840058053004213243df879b2042211203fc0d518fa001c03e8c8305fe322417c8c85075a035c1e2808b0f9e40845e08c8104f227a203ec007011608d400580070126035463e80530042005c03e8c9509964a1c64680ad20422fac64282fb1cce322203ec01700fa12fc2648c9102ea323203ed021001601f4644800b01aa31f402980070126005c83d8c8d0c9a399a03ed0210555002e00380930116035463e800f010607040da81bf192a31fc6448ea102363d8c17f8c971816321c641825b023e3dfa003c0d518fa005c0059287191a001c0e0907b1929001e007800b012a045c63f8bf300fe325c3e88c87097e086c04b8007191201f464180d518fa014c1298ddc822f01fc64b8151022d05d62b4880e822f035463e81b504a6045c647807f192e086c007800b012a025c03e8c83006a014c01080c3002e00543de87bf1e7e225c0ba8beb0d9a321433d8d5284a74a1c646800b002e02b20bac0d518fa06d40059287191a005c3b880ad00fa320c01a80d518fa014c010800f0016025404b87bf112e1ef479f9287191a045c647807f192e086c0038c890186005c79e835f07f20eac0bf85a3092a19ec94186c6822f4a440058017087a045c3b8807f192e1314007800b012a025c03e8c83006a035463e805301ae00842a78ec7192a07042d487bd112a178208bc07f192e1314007800b012a025c0038c8900fa320c01a80d518fa014c06b802101864a1c6468117024e3b1c1fc8c95075607047998d8e822f4a1c646807f192e1314237821b001e002c04a8097000e322403e8c8301aa31f406c80210186005c821863f04ae367464a407f8436003c0058095012e001c644807d190600d406a8c7d00a6036406b8021002e045c174867b06de323c157807f06ee1cdc34983f7190a0d7c09381f31d2620147c58f6f10ba1eec14c817504a501fe003807f19110abe06b80d9055d0dbe348807f0e6d0ba608b800b000e322406c80d723ca0abe043929084af00d402981c11e7a1ef41af8f3f07f20eac6c741178436003c0058095012e001c644807d190600d406a8c7d00a6036406b80210186005c00a87710f021e0c39b8c950382045c64784c30b521ef43df87c11e7e225478b88631b1e17841d5854f04a60abc6428fe71d25094e33d862b08f220dc2008c8c8437002c03e821b1905045e348845880ff1e041bf83f6801701f4641807f00fa320c08b800b190a12dc0038c8901aa31f41298c8d09ba135c26f8c95191e325c0e086870fb1094e92881170016321425b808d000e322403e8c8301aa31f401084d10092134c6468c97192a19340e08bea822f029464884d1252101fe12e8c8704be094c605400b81aa31f400581c100c1002e00584d7099e3c72005c0d518fa014c01084b700fa320c01a87bd1e7e1f04431800b018600546478657055e0eac6c78061992a1374948400b896e030c00a84df09c2136c6468c95191e16a46c7840100fd001e03e8c83006a035463e80530042030c00a81bf0016045c1748f3f000e12dc26f84e109b61f046468c95191e218c2d48d8f08020eb412b8478800f0ba479f800b022e035463e81bf00fa320c02980d901ae008400a80070c7e021c646821b04c632146cd80610cf61a5464a8c8f098e16a46f44263837e0084061801703e60eb45f58de502fe130440285a3191e3dbc24a867b0531086e12e8263190e4a6c60540619b361a4c34a87370b821772003c00f012a0ba479f800b022e035463e81bf00fa320c06c80d70186005c00a83770aa60184647842b1b363aa464285a3000d018600b800b0aa60c54646811701aa31f40298021037e01f4641803501ae0364007809506ee1f0443187bf1fb20ba44258f3f018600545e18401083a366c37c8c850ee21dfc0f983ad04360a4439b806102fe0dd41b7861d0d4a16aa20ec0350cf611e42d185dd0e6e1a4c20e45dd8efe15ac2ff45538016045c06a8c7d00a600840df807d190600d400b80d701b2003c04a83770f82218c1748f3f0186005464a8553191e16a46c783ad190a366c349867b0e6e11e42008c8d0ada20da2a9cc7d085611662de8494885700d433d8695083b45ac642437786ee325426384c3191a323c1f0c837189244821bbc315191a12ec64883770982323a1bbc3e10a06141488a88f70da2) (q (ReplayFast.packedGroup 6 0x1f6640e8b6d06411f3e35488c08f7f07ec74b85568f7b48e43ddc7a50a4616ac2a247b7a0ca37f23d6c52702fe45323d5c4271bf9050e0a18e3e8a17240c28586148f231cd41a0834309270614249419981de06623c0cb5513fa2a2238cca8b0dab2b541c98b588d9b1b2c36686b10d663dac55846cd8d9a3f5435d839315dd1b367b58ab68d971b2c5da86bb17711b2e35886b317651b1e8a38b5a8d7f2edc5de86af17751af602880310132309a34bc75b0ae91a5659980ef13590b1e02e8e65058d1a2e37081f48cbb1d648f74659a52e0b62326c485249a14cc08546218d3e1a6417e86f68c0f497438a460380aa3e4a2eed087021d16ae30a91010c2d158e19a83528aab0e1c1c482ff003d154e23988890d11135e19c8b6689973bec8d144c79e0a46a490544bd8a56191a25bc2611bc1128e0a3869e88b3039c075899e88ab1d542f686eb0f0910ae778841d91ca20ec442914907650fe66828d0119c2307467888cd19f10fde065843c87c3005408543b18116078a1bfc92906fe03a4077893e86ff25940738a9886ef02bc03843758eda228a1b7c7b70f110db617f83f086d7029c1b2c3ad17810c6e02981f114a2155218ac4d7102a15942b487370c5611620b7c05702dd0c4670785691c35035614680d485f31a2c41f83b085e70ce45e6914e85db46a491f852305d3020477b42c3905a40f2159c6211de50abe0678186855702bc03642998196110214bc5330a6239d2135c75b047a46320bdc6d102f5098e5b286ab14c109762e58c710b5d095e5b98bb084ab0984135425380320a9c15682fd1ca909262428f4684771b443c342358a46149c38f422f86364982116c6d51b09086e38e87190d89081e31684390cbd07de19c8ef683e70ce43118b671b9907963539118838b03a4362417f802e04220bac175135e039c54a417581d203ac4c94157807a0c04848415183ca17f20a7c72d0e6a0e1a0a2c73d06d9050e87a845f18d104fe5e28bc71fe104e6351847306d6340a08fcc3112de0252010c03d004104763d68821119613bc188411b90a2308208bc5232489036e35584a281af1aac02e87aa81ab1a8487340c185421a7a056c4850d3d02962578f73096502163b5873b22b9020e399872b070901e635486af0c3e0b0a030c2251b9900d609c814502ae053a010c1fd251900160029292803f3bec1234005a546046c63f8039049e0014643827d04f63204641801f00f201dc0528c910042325c3228d971012212c94888d105ea32241b283e50eea021200fc005190e09ec6418039003e40341768c91192e3e6c6d2401f800a321c01c801f192e00847cd8f1c803f0014643801f253612dc13d8c83006a09f4640824f023631fc3228d971f16020c3dd81bb00c1020e64186450d5a015c48a8c8f09ae198a00fc005190e09ec641824f023631fc16d82f705ea0bc464b8c89190a19140dc8beb09960212002c24f007240848248c9101724a44268809505b6001464b801f04f23cec6418133006a1914056811d108a3254412879b09963e2c12a87be803f001464b87010072412464880b92522134404a82db20420c141278c810106320c856823b190a0b6405680550566007c47e8f7b0d7a2922041c70105b6408408d8c7f0c8a07bc1178ebb1f160acc4128c8511c60bec6444005823631fc01c9049192202e494884d1012a0c0c64481b90602320c17e8c8503e60b6c12780051e7604cc1b29033045a341c63e8809031e212c0418184815b046c63f81bb010b32548ed814281070eac0fb407f840e0dec126407d8c4a18ea010c0bf1b2500160029290800f1e0c1c34005800a001c03f8c88800f001c63d8033018202b408b8c8301aa31f40de802100a6036c3df88971f9e3cd432d8c97010608ec32e86550c7e00141af80c3002e003c00a928301ae0eac1a38fc7010214cc0bf86cb0d8e01f433d8ec30ee217fc04240db810602b408b8c830476003c04b80a5012a134464840d787f21dc43c286cb09ba213c04a80970f81035606d80dd0101020e002800718f6020c06a8c0b018202b4002835f000e31ec01980150cb639649008245192e321c64282ff0e0240841398c89038631b43cd920481ab00140038c7b1166001c63d811b18fe06dc06080ad000a0d7c019802101aa093c06b86591922029408b8c830cb609e413d8c97027a320464386ff023a1e447858c8500a60a5c63e4117800e31ec1b4800481af18fc04582f504760bec6438c83190a40842b140d5800a0d7c0038c7b002a0134045824501050306002800718f603544598bbf181612dc0568017001e035c04a8bdf0606030464b880f1dc1035e05c811d192212f464a40d5977e302c08d8c7f000e04f463d40ad802e10fc002835f000e31ec00a8093049a020e1b48c82800b001426e8c95000e31ec25b81c509a2324405280c30042135c64780571b5204cc0468f3b1d8900160038c7b0042005c21e843f0a9e18fc0028c91177e302c08d8659017231fc0268f3b036e093c11d81332006320a002c00718f6001464a8c9320e2046c08e813f18fd00160528017087e18fc21e852f0a9e001c63d80210186071425e8f8500a6001463e8c8301b6020203fc00708a901f626e84d7192a16a4647400b8602196c126904306be153c69140078042030c00b80d501ae036463e8053000e) (ReplayFast.packedGroup 6 0xf241e88013079a0b0c10d8212863b2d9c2b487e30a56151420491a9171a2f0407e8e9b0fad086e546873d0ece228c472891d0b8a14ac2a2840904363ba445f874915ae2d445b391a90ad22e8210dc3d50c22466a109c52b0b7a17141e88013079a0ac487f8e951f321d9c46088731daa228c472889d169226ac546891f123649e45988d290c163be40e886c50ac6086c2a081cd0a3614647748777005e0f6c1ee9013239a3cc441a8213074d0b0e3b3852b001e16f42f785c507a2004c1e687390e820b0c18e88a3118222744728ed510e6306435688470c16166c87c84e30e1a2cbc54589a901de15c2423d0ff063b0b0c295800f0b7a17bc2e2903d07920f4400983cd063a29dc48488d907260f54560859b0b3e15145b38945081215a48d48ae71df60e322cdc7390ece0f2445188e518321ab4484874121f229f457f431d8586166c18e461196ce15a4652431d85861d0439c87670a56003c2de85ef0b8a004c1e6831d11fe228c47290f918322a2c3568a7c863b0b0c295800f0b7a0f241e88bc1073e0e4c1ce831d124e23d44cc89850f4a04942a2826b01fa1e443eb431d873a0e4c3a087390ece17bc2e280130a9e0ac446c88a3118e34a41ef83dd113a239441c81d121f2182c60c8f5f09c612fc356870d11ba1b5448c89ff12b2245c092831d1e1a34d2161c52b001e40f41e483d11782004c1e6891115f22a14161839f12a618443d2854501fa102452a801b0f22049444b87d68c23268c39c8767165223040778ed510e615c62a082e98ac6106c83e42c3879a0f241e8800f21fe14ac81e85450812295416185a112a5003e009857107920f4430882e90b8a23641ea8c3903420f340078a7707b60e1c539400f8792004c1e881a105d220b461c85710c22171446c88470e721d9c45188e518321ab43a08185001e17bc3f190ff1a520e7c87c81c902c629f44ac484787aa2be41ed8387159d18461e883c917822c0c2b8873907920f4461c81a102d62f0400983cd0eda231c41c8a8f1f060f541c9838715b115c61e883c917822d6c1e483d1187206840b58013079a0ac474a8767151a1cf4463883911863e0c56b83d5070d0ba629583d107922efa149c1c312ad065e6ef889d0e76107c276858f0d6a18440cb8d62828719fc149401387920f341e88571108e178c009875f0a5604942ba8143207a0ba4399840f178202445c642e9902a14ac17441438ebe30e46b880cb0c464782009c3cd23ce0f34009894b00c20f441e48481108e178c1e685710bde2bbc3af852b087e15d40d0903d03ce258c0888143178732b4254cbc31321050e2ea84a91002050a5e1c927073e26aa53ec3190e1d27c653e89f11641211e2b8852b0b760f441e4884703421ee4207803f178646a45e54bc38a5616ec1e883c9108e068440a87b8933b13fc38a494781de2532492c625248d03ae4a3899d01d624924a3c0ef01ce251a2b8c3cd07920ac45ee85710d9b2f1c53b457197ba0f241e88013079a2f145b2857117860e3c81e8fef063e129c38a457197ba0f241e683d115de2f141ed8bc107e615c45f78bf30c4a1bbc87f86cd1c692fce1e69247071d2fbe1e68061071d2fae40b838a97bb0f3456b838f00c219c45684571890203cc2f18570978f0e4c74a4bc387a20f240b584810a560f6c461884311d622fc2e28bc2978b2f043634bc38ae216ea5e0c52b0be2387c3ab8bbf834215ca5ddc5c511863efc45f4ba181020e225c7c42d1f020e0a161c52b0f4a2b9c91f82c3112e20525b3c7e30a561d7c91f8ebf0ae92d965638b2095df0f3440e842515de460c5734aef903a109c1e6801312951f5e1c483872442155218ec317063a0252009c3cd0026460c0d487d715cf1e944d68ff71b911f5e00984970fc606a41e483cd07a20b0c2b891150c4a491c8f345718a56211c0d08570849b1f5c12683012119004e3518497079a0f240098fef156e1e02249c8f70b75004e24b852b07a20f24764910b0026124a56ac54119e6158a4f4c39d13d12b4e679835295870f2455bc6250c721ffc40b40919fee0242558d2030bc640ea54cc6d118bd2a5e2fa8bf4952b0f6c45f4a518e8e1d0457349fd8a3a42fc68149af96e62ea24d6c0fd003507560da81d4825302f409449938afa2b4a2d3c74b0b4d1206240927280ab015460f48cd802a475a264c76711990df62648d3c86db0df41b642078eb6081a4b7c15b1d7d25963159240927f1d6c8b34929807a42b2155c771217106ae0d582aa92431d5c932491581663fa247ec339225123ce764918491c700e477548df8e76348246dc345236d1c0e25f8702919b1cf48a244c991e64502183c4c9060d22ce3a08a96912f0d0c85948898d321a7c26f8f5a88c7450c5a0445b8b7244e209ec1b7027a07620eac09b03a904660de8118889f1cb479c4143828643d422b844f089231820a1c1431112118c22d8c66911338dc2348c5c8287050c71c485d8e561ccc14c485986da34f242bc3b91f85214608287a4909f182c78185ac909b141c602484b8ba236ea422c427035218dc398862920a2152a41fc8c71072483a41dc247193e18a431c48078ba2201a41bc5f3036120ce3c18384901f1a9c696480d8482083a404c73b0d890b0690882c10a8d201e1ed8ee8900b08e411e86f28fc33fe417247db82e2447a0e2c73b0389)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf341e4809702c6059c01c80b9021e005c06880950142004408c87d30f360f2416d83cd1f322c441589085071e118c127831700ca361c04e830e81431d7c78a8ca4812f0f347cc8059001e0f24588816b02660f441588125024642141c7846300ca025c0878cac812f093c01d83d1079a0ac45f48c2f12de02e46788095004a0b6c18b8f591b0d019628b8193036a026c0ea81730fe200943628f7d0866126c03240818016003c1e883cd07920ac429187a50f7a075c07e8915010200ec092856b241226b4775820b05b2406c043c317071d02060eb89151cf61ef430987a5105a03f432885230266153c0b38e83049e021c68f8d4d1ada328c0db809b0142159c743863f0102355414983691ac2025c80140a180ae04cc2a7923f1ad20fcc36384c11ac20d9c46e83dd1581021e0eb87a50f7a19443098e7b02ce3a0c12780b9122a17a407e85230266153c0438cab1936334408c87d30faa1e6c42d80a1247e33341f984c1080210dc661905b0c9232fc057d00519650286127854f0ace3a1c31f808119660a4c84580971985021e0eb8e83049e1e9401c8e7b0f7a184c07e86510a4604cc300854f010e159c743863f010202841358010814304643e98f511e2e1fcc0ea8d7f2466422c6c5809785b60fd2040cefb010208f41a5408783ae1ef430986510a4604cc300854f1b8648fc39783f3002204643ea8f5110b61fcc0ea8d991b1636542b88401086e1b1c338919a80230fcc69c8d250d8e064c4cd83db1331002e300800f0a9e0f441e683c9056205043b8800b0f4a04246f7817f002a030c06680d1019e004468f80871cfa03246158d4d0276028446781b72021021e01981d70a46185430d8d730bd20ec46ab823107ea30d404b80b5194635846ae8c2b05c2070c00e82511ada1ecc24b8f4b1d9a12ec6bb8d69010e10fa008c3d105620f34007800b0f4a37bc05783b102821dc408480cd019218542f4823107920fd407a801502fe355c05a8c3500a603440eb85230c02181c00880e301ce045c3d940e38dee03ac34b4011812e1dc423780e30022356c37b8693212d038e0718cd708d6304a071c0e303da11ac71782e11c31039e7098c6f1c92391413980310e05038e07a80e70972038a07ac1bf037a34e2071cd4318ea39340de84c501c503ae04386f681cf014c0718c75184a314c24c80330e0e13da071c053006200741288e1904e63c32064ce81063902be3d2810903ae185c30d80af0ace3a1c311917c815f1e9408480cd0692370a005c1410ee20e9c00783d1079a0f241588111058617a40c4800b007615a40578ce91a1a014c01b80c90c3632b467890a9059e0b5c16a8915036a344467e8cf51a023424260840105ba07c401780a702da389a064c03707920f440c48ce900760ac41d8861303c63a9411883f51a2a025c05d8c1d1996001425d8d01003a06fc17082511e960dac68840af87920f440c483cd01d602bc0b88d690192072407340c9806e0f241e683d101d602bc0b881890222186c65690a9059e0b5c16a80b3012a0b6c6a68d6d1aba35646a880a7005607c406481cb01c605ba064c947127502be0ba896101de24f2005c3c9001e0f440c483cd022205043b883a70a9e002c1f98ab907ea10b417a835f03c60b6c181861b195a42a434e80af01d604d40b8819102ea25cc6c18da10d0e3662057ccf119d233846808d191a22014c0da80c9014e13147c2400b8792003c1e882c3031217a41e6811102821dc41d3854f056203d430d81c903c6025c05a80af0176332c0738ce919c2340468a8c1d000a002c1708cf906e6096c6918f430239039e075815301ce251a0a9ca83127611fc53f40eb82a603ac49c400b99d233846808d15183a00140df803305c200741288d1106d63b347a588cb1a3212ec3d88d0d1ea249fc207800a86d7125c24e87b31a11094624c851a81eb0f2400783d103120f34088854f1d0232b485482cf05ae0b5448a80b307f2025416d80f506021a741288ce91a0a3464688923b19f9094609a81911b1636646c18da1075a1a1c0a98948826b353468f8d6d1aba35dc09a8bd681eb0dac28c8d4d1a3e35846ac8d511aba355409a825101e914660298191018e34946c58d991af6361c6c88d7f00660ffc015837304a23c3a1b5ccf119d2341467a8cfd1a0233e4128836a87f3044401c803d11da0fe20a9c0e701d229e20a0c3d1043614641d3800f07a20f341e485eb0312050430d859b0c2225740738b4302e233a473e8109019a054a308c59b02820f2400783d1031217ac1d38d4d02e22d0a2cdc3c90bd62c0a2b8c4c1098a36546d080871d0d050600783c90bd60f4428c83a7079a078c05a81411605146e25c8f4a828317ac0c48b4312ba05c40738c2b19d23b040a08d1e8a330f3416185eb151d0e9e1e883cd09510c762918e890a890ba60948cb485870f4410dc90303c6185a109c21324c603a40738a9a8427259c49680ef1281003e1e4800f07a2480c0d085e301e614ac2b98ab10c2a185c5fb85770eb643c420783b11cfe0592007c00f0ebe1cac5f9401394ee230c539400f87920f4400983cd0426003c7cc8bc1151e2c0c3b68b3317061a5446086b51daa0ba2048d07d0ac5003e10983c907a22f041e6918907920f341e8800f207a14ac2de82131782024418e86c6842714ac00785bd207a) (ReplayFast.packedGroup 6 0xf440c48d6105ce0a246a883cd001a35cc1c7824f08c618542e2861b0266153c1588059013e009c16c831f0e3200cc04290850f4a057c0ac8c2b1a3e01141b381c31b4d00361e4800f07a2002c0c483cd056202040068bd917b6004416582d505a235646518d51004e00ac00e838f08c642140fd8d61049e0c7c28b86c705ce1c6401986c5118e0d4441c801280671a84025402b824a00ac65a81631f8600c63da802f868a043a015c125042e455c74e8ef72332477c7ba4011801a02041e4800f07a2002c0c486011aba004401582db05c20b7c1718d611aaa35dc1fa803d05d100ae0928d1f06be153c1e883cd056200ac6158271005e01dc04e80a71946353416b815f1aa23d14674402f861e04cc41288271ea21fd4935813d19d2057c6a6402b824a01048cb8165042e043c29785508023002c1e4800d0c0200740fd83c9001e0f440c48d5d1ac20b8409983cd00220e3c23186c7049e358409983d1056200ac6a682171d4a057c6ba81f91a3e33a42ec802f06ce328c7a282d71aa100be028809d061e1e6c687402b8372034200ecbd51fe900461e683c9001e0f440c4838f049e35741588c2b0146004416d801d05ae328c7f58cec803b0b6c6ae8c2b0146099c6a8401187920f440c48d5d1856028c158801107e20b5c6b08d5105c2099a008c18907e235746518c2b1ac209bc04e801d05c24852006c00b0266003c1e883cd0022240c30b8bf7001a00c40fd802b024a0574019802f1c36380c7098c53038e42a47aa838f08c61b1c65f82db049e030a019c00b002200ac092800d001e0f3401780af1c3500be005801100560494168802f200e18e2017c3cd010e2342015c031001a002c0088bf7120604cc300800f0a9e0ac42bb8e9d006600ac16582d505a2015416d831700a63a0c017405380a638a2017c16b03f2025c07a81f101c604646a28c9b184a026401740e38f9a1f547b788990522039c71940558aee13445fb809480630034005801117ee240c0998601001e153c1e480c91fea15dc74e855109a200cc5ef869f00563f0c17a855703d61c2c7318fda8057386c70980311a690036005801117ee185c481816b02661804007854f079200ac06485771d3a015426880331c8e35045ef81c1023237e43e987d51e2e22647fa835f01c60fd417f83031bb600348448e49061a1aec2ef40e389a21efa064c1250092155c1f9405597ee04cc007854f079a455c2bb84d117be025c0648d45038216a426180e71122225479a8055184a057c67080e302f23bdc64d82ff046103262a7813317ee15dc2688bdf012e0b7415881bd02321f343ea8eb10ff6226407380c9181e015404e8c7919b2057c02682d71a2e093c78d80f4819313140948e4e812f37fc6988031838203aa015c00b0022185c0998601001e153c1e883cd056200ac85482cf05ae025c0df803100a603d40648dff01d634c207acdbf1a5603ae2d484c30f3a0462064c1330a9e07c414888131ea204646a285a9147a118a029cdf91b7235040f889b1023100c62a781251e5205740188c6f1bf236e413780a306c900c617081bf019200c405180531a2e37fc6df81f11045014e02985a9098644fa04bce331c5237ac0e085a90986176c44988951ea2015408c8c591d4a34e2015c00b00222fdc30b890302d604cc300800f0a9e0ac40158e330382025c69c85771d3a046401987d51c522264073c5a90986176a04bccc302660494794815d199631641378be8805707ec00580110c2e240c099800f0a9e0f34158802b013a28f404b80e701c63ca40ae80c908c609bc2d48be9032a345a073c2e102321f4c3cd838f049e0c3a071c0af1a89032663c80af8b52118a04bc00b013a0b840df830500222fdc30b890300a604cc00783cd07920ac404b812302ba032405784cf1eaa038c3ad838f16a6093c187882510423e1c676842f18d1038e5fb800f079a15bc39a852d11920a6c16c838f043a006a057c00b0022185c0ae812302d615b42b280af0e66104c18a40c99c8e31bc363846304de030e2ec86bc815f0f341e4873706960e3c77d820304fd025e005801117ee240c099800f0a9e0f342bb8e9d006635043638463181e176472340339eaa103c761829b0d361b9403d402f80a616a4261913f181e00c4612402b99b22fdc51e838f0d8e118c12787750b52336c668923102ae32dc8198cb28023020400581330c02153c1e683c9056217ac2f48613002200bc0da802b006632fc05381d90fe61fdc7a8879b0232326c09283f3071e330c127905a80670f341e482b1059602fc65b8fc319860eb40198a77073a3a52019d033015d00ae00580810c26004401781b50bd217ac2e281330c020f441e683c9056242a416782d705aa245405980c90072025416d83a9049e00cc0878163024a0fcc0688d010622380c6f38dab1c12031c0158191006e0ff418d403385b606d4099854f0186048c0688d350066025a068c0a7061e489c0ec402f80a604cc2a783d1079a0ac465590a9059e0b5c16a89151b32360c6bd8d871b2207c4132802f07fe0324068810f12de030c692803320f20462068c05302c633c42b480c71e3236543fc80370f1d03260b381690246043a04bc0531bce36ac7098e091a6a07c43cb81188023184c2f485eb0b8a0204005860100210196764810e802304cc007854f07a2)) (q (ReplayFast.packedGroup 6 0x151420382ed087d00be00583d1079a00bc02990fd132201140c880530016003c1e6802f150a2a0c53f807b151e33042e588852262227452c407b879a23fc03d867100c22a1a022c053079a002c0178045001e2a145418a7f02e2145c12e8a8f0ce219d4543837d151501ee1e689d716ae01b6338867913a900be07087a5001643fc017806d15921d7c48683c90102144c0438b2d0c4a2fac03d8737081246a2043c0450016003c1e8806d16522c9c4cf80ed01ca020404c85210a2600bc564875f08b225343b682b1010e025c2e28550810f05c407280ed1216243c19a876d0e723e0c1da83d505ce0a3c04387950b62204c424888b110a39c40a188e9113a306430681cd07c9026629083d1133e05c4485890f066a1db439c83c908de16945f58b2d08ea025c7c183b50d060a3c6948795039a074494a40978e72210442188a10ede182c35090ef09c64184597408187a201b4022800f164e267c0b883350102491c87740878b8a172c3c48b3281031ce430e8625165a02043118743165502063b68e6f116a20f444383b50d0616ca03dc3cd0c7608948dd406d87a203bc02ac39d130a018433889a480a703843d2404587920f441e68044805f0f241e683d1005e0116070899b14ee03bc3d28af6805f19d4005800f07a20f3402a804506be03bc5428a831516145c02986c707b6172c017405382e21d1c39c806d07aa014c2e28d8100ef19c4543406d8eae34f40bd8789150e2a242e2861f1b1101561af80e1079a1e94842404b844a0c7c31e870f23060e2c38a8041922a1962019c7570bd60dba015c30307e900a62688efe804f0a2492b4011802e043a006c7330e62049c06f400b87a20f341e482b1001a1e940eb802700162424008802a8017009c1e483cd07a2003c00680290eca002a014c1d70f4a194429189ab16822d6c48e8171002216ac56b919b177500468cc8d79021200448d440278c4600340eb840d0f4a1cac6e4852307f603342b9801da3c2313a008c407247d003600883cd0016003459885a1129a00742bb812521090076008800b1662003430a83cd14fe16844a684d1003a4644816401d80220f3453f8b31205a0044006800b079a29fc59885a1129a04942a88e6321dd004600683d104360f241e683d1001e002c006861703922fdc48186150562009c2bb84d100221544028809480230074008402783920494064801183f6165400840138dca07d2008c04b16b50036005800f07a20f341e482b10b8a17ac006801112a2165c5934011802229fc4a6839f1661004658884a90022004c2cb89448027145c39d81710b5e221c4468ed510e61fb442180130e821664215808512760f7419a80ef07b20d841a988b50a7e00a41ce91a08027084c4ad81551de500464ae859916b500362f5800b22de002c007800d22be2d02006c027079a004c7cc81250ebe003c1e485eb162217141e880330a261c9c28b8575166229fc4cf817108560f5402a85b108de0034451918711ca0a2460c86ad0d0e3f92006c46f00262cc401383c90bd6010400685c500220ed442188eb18321ab433e8b2d0d3207d4209807a802311bc2f485eb05121a0c596869d00220b4c6ad4055879a29fc59885eb004e3e6400783c916221714446888b108623a4469836118320a2433f86ad165a495c40a869c8067009c1e68f99001e0f242f58b110b8a0f440198b3114fe267c3a0833502e21f6c2d78887111a222c45a884311d218741b08c1905121a04356869b165900ce01383cd00263e641e4800b0bd6010400685c507a200cc02a84ff00da05c42d7888710e6165493c8b21083e14fa036c595135501562ca8b588067003c1e485eb1622171400583d10b2a26ac0b887db0b5e1a9c350888b16422d5447484f91ad63f743728b50804f0f2400582b11d2a165457b4013801e0f242f58b110b8a0f441e682b10d8e3e641c78463210a00ac12790810a2e05c42d78887111a3b543f688431186004c1b08f8315ae0cd407783d905ce1d041a987db116a009c8d0400d8bd60f3400686c7001a186c0e4800f07a20f3415880330095014e478920e80973a544d58a8d16822cc456b817103320e9446140338392171400783d1079a0f241588463210a00ac0198fa2808b0e4c4c840338a2e05c421585af07b6223453987ed033100be0b8842a80231a7c34e87330602385a006c3c90bd6010430d81e10bd2025430d85eb03c200bc0928165079201043af83d100a201142ba400b8792002c0068149002200cc020c1250ebe00f401f808f0aea0fd439a8e168067002c00686150c3605242f481e1002200cc01781250ebe0594020804b0aea01460a782ff089d012e09283c907a20116022840f080e104c44484af009a2e3c0368317044a0b62022c125006101060f08094806704943af81e103ae372491f8407012a00c68d480a0805f0f241e883cd00620fd417f802f1ded00c609283d1079a00c2008c00f07a20f341e482b108c600440158171210100ae3668ac080230f341c7822500160f2400e800f07a206246b0800d1ae60f341c7861b03c218542f482b11aa200446ac82cb1252357413f8d5501560b840af81ef104633a2008c00b0792003c1e881891aa200746b0800d1ae6186c09982b105ce07c40088ca305aa3574055882304ce33a40af8c2a8023002c1e4801d001e) (q (ReplayFast.packedGroup 6 0x7e617d820d03f2485a186cf47061a40aa1a7d0830e1a0a2e01c875908ee0a2c3c243499c5a3b742d6432d802a44ca0fcc72d23e207e446a42a5865a1cb4152432d890a189434f83bf0f250cae1df85c0863f1ea42dd42a580721894152431d890a02b490c85be854b02b415283bb037d0c6e3ff85ba862f179c398872b0b761a4418741478072051a18ac0390bce054c187431183c2077a187c5e70f090c36318915a860b1b846be42ff8bce185a176c86308f10ba63b58e7285cf10842a242e387860622170c7df02550b7e2268dce85bb145440442db8d46342a16bc5c70fb5095628b81c4811f1ea43dc40898de61e1201fc5a3091900f639a854a807731940d94039807e095401d8089011e00f401c8285044a0caa12ac03b011e022401e803911f20cb48bf403f807a00e4141825511f100ee48e8fbd05ae023c01f803d00760b6c482838315763da41fa86d70cd10b6e48e803f007a00e41cb88f9050a198c3858dd885af247416b89130eba241481b839711fe45a447c42d78ce22472165c51511bd0b0e2bf8dbc8577149472e40098e661cbc39a86650012206a159c6990d3e0bf490d429b884e3842149c18307a50a468be85431dd50a3e31481fd0c7109c61f5823a832b0edc7c04191832206540c98cee832300140c88ca884cb434c817421d8dfe1c1c70e411d9556047455341d58bae340a076d289036503ae01c81fd04f20134076808b011a4a2c07586550c6e101c8d481ef087903ae0fe827901da0134045928b043a194c0758265078e0752133c44b1c810756026803906721d740df81d50e6e396c05c808d07522ae4925863711de04da132c03903fa09e4026821d01da022c945865301d60ce40f7875d037e1f2c31b41999ee203bc5694179a26e12c2075c1fd04f2013405c808b251608ac05380eb02f209e474780eb033105e602680b91d1e38640bc82710cea280212ece4308a2392a0ccc4510332383a128c57d166103ae01c81fd04f203b4026804f01164a2c3ae821d0ca608cc1288dfd04b608ac12e8e0101d509768d4834502c606a41e8810e84b70dec09281bf0f9509463ae80b900720ce40f787371cb6186c874421d83fa09e4076804d01163af494541f98b6a13648f841f58ebe15d4627873503dd07c63a28a5083df2e5452741ed95962cf41cb89f481d703ac0b141d9860209120eac75d0385072e4d68548838f062406f41c386720e1a0e0c51d164d06fe39b81bd8a6614c400d40c7930a26641cb89aa804b009406341b7882a2f320dac7870bfd0666383817984e227fa0bac57f0b2228420b9c0cd025505be069810e8027004c310416d8a863a7a0aac61f0d5e44d20a9c7890c2e04a430a41498a0a1c4a0a1c7670eda2c6a0a0c633053e1a6a09ece6b1e220e1209dc4db1f5504d629980de82470f0461c411d955e175c55041198c6218cc4d640f586e20c8200ec01d1d3903b6026808b048903ae01c924e81cf03e40d940e58a5615ca071c57d1735034672687011c31031e06381951d7103263c3834f0f11030e36586be815f13fc38a84b1016202ae03584b0814f373416887148147187c46f40a18eb2179c3c4409fa48a1cc43b9409d8b0614742e384ea810f0d1481240818c66083a02ac7eb1de607240b1400f8e92172c756400b805e002c5a48055001e00bc5a04055805e02745ac805500ef0c7c112838b00ee1c3a02ac02f01022cc402a808714020e6c4ad8c9921f502760178055010b19b45a84081810214dc00590fe8103021c01783d1079a0ac40408e9502e226aa040c5170a6e1cf474a89ab123649e40428cff01023e0c1b0886f10f20b9c44187ed106216bc15d81990ac617242e6868303a207c4301409999e633fa04bc1cf0b2611fa043c3cd005e2a3203bc3d1044a3fbc38a91830081015601783cd151a002c01783d1001e01543ad83cd05623a545a08b49066a05c403b9279166202141d983d5010e4434443887321fe33fa043c5c5161a1e245ad4085907a210443987eb111633fc0cc86052219020628b81710eda02143628605056501de01782b11d2a01540078b4102e2002c5a4807716b6021c0408b55012e1b3c5ac86a7022e2c8204bd25703ea0a2423783611dbe139a043c2b11d2a1db439e918711a6231c144888b1c7a139c356868724ae2d5203bc02f05623a5402a800f168205c419a876d123a1cf43ad807711a6231c445883907660f543c4878716c617142fa86e1012a16c45aa846f08e62c840348427096501de03b83d51f0621040408b550dc21e140fa85c508de0e8a040c6a30f562c8203bcd3d0f0e2d6437086a116a90156017805387a226aa022c523112e014a017c3d1008a0154007804500ee00bc04083350cea19c433c8097013205c4043409980c227da04bc3d113f6012c5a7408780c223e44ff8dcd16ae08441688a0306a61c3c41586ad1c79020600586710cf22d1403089f880f71d5c2038a97087d01de1e4804513d219c40308afa80a7148c3d2923f135a101c2a2404580a60f34005802f001e0f240228a77150a2a0c2cf81cf1de61fb445287e900f501161e6893b00160f4481483cd079229dc1e6804517de01da022c045001e0f34541800b00a600bc0b883cd150a29fc040886f1106330403dc07b151d02062c88cfe80a70f341e88990808b148c91f923909ba) (ReplayFast.packedGroup 6 0x7d431b84070e810c1e183812703d2274c206c3c30c4e1082183c75f003a18dc211840f0eed07a631e8423081906560a5863882bf00043ba84230ada426400d812102be05be0b28163008e07a20afc195095a3a3c38a8775084615b484c801b02420654256827907063a3c0af804700020a6c207844d1eee05bc07082250ca2084401c9159083643a425384fb0b8217f41f48ecf23ba479418390e90f2225d2183cd751c86391c6f18e1b1bfe393c69383068f2304744b590d315aa2be2256c0010eea108c2b69099003604840b384ad0f221c52256c56d0ca20a6c3ba84232132006c090816700724564000840f089a3ddc0b790e9094e085c2e08671167225d48698b44832b1dd4211856d2132006c09086510072000431c872b2446177c3ca804704f606540f48162832b0e2c14d80e10e2a0f5487484ad032a0b6415c867114c629a452b885314b91e5614381670f230c8c0f447438cf2464a2b6c7750846103c01c865122b20a6c00087430f2204841e1810f0f2a05a42b687978c4237623c8c40f0e861e3c3c880fb07851e463c7829b0bba460c3cb81670d2a1e423cbc56d048e0e0c1e483f48e8718e420687310e561d0a3cace830f233a3c38a478f82ca08cc0b1477787120e1c14791e88eeb18f431b872b0eea3fbc1fd85df024208e4075816702ca3e8431084b48eeb00e43a3c6370e8b1cac399873107f61d0e0908554853706a4213829b0c6e18a429b46518072049400e86370846194484c874103e919462078650803b189c00e47419d0e11143864651a3d60a3c77b46218a0613ec04a45658cf219c450e40398eba188c2b287030aca00046fe8dcd0c4200e43db87a91d920bcc8f340398c461d7438186230eba442c21484071b6203ac74c803902c918862b28dfd1b9a188c3ae8001084e108c87490cd081e1c7c12080eb037e17e45e587cb0c42079c3288d9f0cf224ba383c08d03d118866fe8dcd08461d743118565219a090400d840f01d645f40df87cb02c915966fe86230aca1882382c02f04551c0e0d48701a19a090433e46218c4206a429184ba8c431d7421487a9127e081c21c86210add15966fe8dcd0846103c311875d179646640108565071111d623a86ff89f21bf628287148ddb2c8c4aa44c187961302372c6a308e6427a366d0a309fe229c05746cb81de20221a7c6d1069d1b1611789210d7f13e404a85030e291af6269870c8a3f147c6d4469d86321c52343c6871a2d1a5e76c84d90d251a5674181668d27149492646918db210ec32f468792d20e7c08e46838d9e1c32340c5250e6d19f61e084ba8cb73d24472465994121614505465387de0252328ce9f19ba25a21f4c3e9012919261a0838507120fa4702463f8a6214cc24781850b7d16862c485a1126118ce29b854687770d047a983bb05c915de32d85768c43196c329869706f635c47cb461189fe429428d87288acb1cc42b291948c0f08f43ae86d71b02181633086630c5a41020c5c0cf0315180e0f084c48beb17ac0a942c78d560b1a2f1c1010035071628a81c48bbf0d145a545db8dda176637580948b5f174439c85ae8b9b1a9c5f245c9837a0bca2d7d0f90b5e228a2d9c0cd195916c646d91ee8b5f1c1437e90d68b5b14540778ad30a7913ae29684ea883b033c085406f87b601bc2e58171083903962f180e48b57122c34c45a98b963ba22d2d20123f9165e14685968b3f0b941c6413f80ba04fa2cdc08b0a1116661468fac8b2f11cc28e8171206a16ca186c46f0b8107e611d878503f20c322cac5c502a516461e0854682a7054c3c2457f820a1e8a2b9c3d5010515c617083828adb022c0f4414d829a1e2a2b5c08d03c515362fa809482ef05dc190818c85070fbc5b142818506277414042358e6208d2260d0c71dc6040c0ee854d0c36185c2568177007501c6058807084b7023472984c0807300e412d429180720a422a8c03917e1152601c8f5c83eb00e40fa41bf807206fa0dec0390379054e01c815283df00e40f741cb8072072a08cc0390231011601c80448a7300e477540c98072032229bc039135900c601c8030898f00e4263452180721e42094c0390251146e01c86068a3300e442244f980724282251c039094507ce01c81f2852f00e414b44f780723a6a275c03922a109ae01c826a85e700e4179411f8072047a116c0390459139e01c8f5489af00e494644c580723a5a261c0391949130601c919e897700e48e843fb80720fea25cc0391f8d127601c9224893300e492d447f807248c223ac03924cd116601c8b46889b00e48b043e380720f8a225c03922f110de01c8b12885f00e447e442b80722e32210c03909ad0f9e01c83e6882b00e48d94413807213e2207c03923510d1e01c8346881b00e429c43ff8072409a1fec03920150fe601c8c1a87cb00e461a43dd80723d8a18cc039063108c601c823085a700e416943d980723a8a1e1c0391ce9025601c8094803700e400d43c18072396a1ddd1f9070d0ede1a083eb0d910ed62f386468767179c8ce91630b7d09262bd8cba841b1b442428249182e083439582fb04750eb63ac8314874f1b447dd87850e5a1cac3ac85bd116e40aa1d2c0390eb20f9a1d1c0230b7d0dce1ea8f8286d7187c68e436989fe42941b3c61b1e9a11ea1b2c8c711a628ec44188a10836213a1b0c23d12c9)))) (q (q (ReplayFast.packedGroup 6 0x1fa63d886588f7f19c455947bd8ebe18947d387df248e42643dac659086e135c205834105651ebe2b9802f0e4f1a44380c6750df319c45a746918c4608f449f91990cb3426400d4649878218ca2b9c6790ae5167e0b48e830c3515ce017856f8cea27fa2a0c6270c52178a29cc72b0e661cc40b985548a1b022c049850c897719e433a8671144905d60ba86588433177c1e140a79e0a1c0201cc6230cf900be01c8077005e00e402081a923060f0431987948083460c13e4039807201043868219014e0c6638a832305ab269c04a427d878205760d4815c843300e402089a70e2a3b6c30d4041805e00e400084ff0a0a13f402087b904fa0b5431a821924ee0252178c6711491086601c8001005e010427f87b9035242641e0815d0036151c27e82f10a0a033c10c8fd707a50bc6154902305e21c3a16ad0990352006c20783c10c720e2c39583d307d2151c06680cf0b3d09f684c81a90036103c27e85050c6e154439580cd070e08661f483d282bb188c25d4041807213fc00084e3005e06a40208a290ece1fb420d86370c7a01243988629210e178c2a54049835218dc398872b0a71010627e85050c461ef404a402f800200bc0258039000200bc020815d0092086438a827d0e1a30b46ec4049843200bc01c815d0e2a00040208c9f06461c34024875f05aa1b4c324918085ab1d7c017803902ba269c3868001008201243d486f909be13842b7415d807200bc28282d50e1e08b43b28039000200bc02080490f720b54387831909fa479437c82390ae63b241c1812b050a057420d88b30d5a25d43b385410c2e23943d745418e7215044518a35146e2c7c0778671131d15ce0418636863313f428287b5024a3cec92f809485ab13f427c421980720004017804100922902053c4e10c290126851899d0d9a0c8c11640418eba37f4311823d0f6e108c10c90cc805f0124017871505a200e4017870d0092023c0538a29141a460c3e987a90c7a18e41c5841b17ce2cec27083cd1ff616242b98d1b10e24702017c0390092000404780a723061f4c3d484fd05aa1c3c020821104520c6420d8ec9086e2b0c5148767141a0f2401792710b121c9a18cc6371f4e1cac1fd91e522f501068c1863d0716010216ac03909fa0c6402440a79bfa188c3de8687080e3af436c91c90fd21c52047d0a3133a13fc04780a709b62cec168838a814f13fc16a84b0811f13fc05340498f7e012400c8a410456023c1e39180811f0124313863708361efc0008039011e1a4451487670fe61fc438a47f38092189c31b841b0f7e00e4000808f0d2228a43b38e5316761fc627187ed8e7219e433889cb130e359c5024049800200e404786910f7e1a1c399872b0c521f4c18387ed0e2a1c3c282804907091fb6000808f00721a443df86870c4a0c1c31487d301060bd43f68eb70e191fb628284fd1c09162633c86710b12284a3dfc61100711a466fe8dcd0d22005c20582f31e091a466e686230eba4334343840f0482428c4ce80af037e1b3c36c886d1e5d023e01c8611011e00643f8408f8072000404786910c221efc38687150d0e189475b43a187420e7c8b847bf8072000404784ff0fda442c3df87f18c4e2904210822a8f7f000401c808f0d2213fc34387ed0e66442c3e9850509fa025409281270f7d1fb628284fd012a1a4409381250c6e1ccc31487d30f7f1efc38780491c191efe17a8e0c8d231d7c3118219127e14b41bd8736811f000401c86910f6a1c343df8be7011e0e2c3f687df08191fb61c5875f02961dda047c7b516761b342f4808e8f6b1d7c27f85588d23373431187bd043214b482f8f0506720fd43da42199b9a1fb438a886d0d061d7c31186910d0e10ac10c80ae8fdb188c3de875f0d221fa628280948fbf18948cc47db994e468c34d45b3a3f216ca3a2c7450c711f5e36987b28a8321c44518541146d1f5609385548fa7091c8d190b48f9b18a412380828f97091c8d18d6a8f7f0c1c31b47278e4e483493a87808e4f145c28a8a9f0e4e145c28a819913691ef63ae86db048619821bfc121071203ac0afd17d02c900e60af837f00721ee684c8339044e3a2c31c835d0c4e178c21445598f5200742ba8637080e1a1a01cc55900721bb21acc75f06b11bb633886ec8ab30dfc84c80010ab205be0d48537003604840b747b1880e18da3d5c3390899156601c815f06fe00044ba87670ab11a1e21486368ab319c44d28b2b168a2c740cb86ab0d4629244928b4c895b17f485d8320889f44541b8437f80721d0a0e5c1a90c6e1cc431481ca860f1ccc256428187f618e20afc039060e1eac84c8651002e1104000815f03ce438c1bf91f9019a0a04113844f0baa2f0a227d25f0f2d0a0684c8651019a47e400b844107160a042ac82391f0218846ec85d504f60b644c6437f8f5600040af80390e82079c18390e30d0e089c0888fff182a3cec74782790a0644ac388844f235e191c1bf468782be1eac31c8281244608e434383c707e91a1e31c92230f56057c14082390e661cc401c830703d200043a090e30222037c1fa81830bf20dfe343867106fd1eae0af80390f2b1e543ba479d87f61e6e26b86368f2b0e848c94791874226123bac6790ce224ca3a0c427103e4912256c72b0eed0c1e0af8039060e426425681270ca3006c1fd856d884618da256d099003a) (ReplayFast.packedGroup 6 0x108c24a80ae80df0df458b875b1b9a37f420d80010c46001c053822300da06fc0678a2d143e27b44c4806f1431033e06780df0d4a273c4c089c900de271a06fccbb0a261cda067c9c513d61a9451d40a787262a244e089db1a76274203fc6d90876198a036c0090872105201dc007129d00be0fe8246800f01b403f87af0076033c1cf806d000e00bc3ac80a6819f01b403f87af007600bc1be86ec80ff00bc3ac800700da01fc25d80a78c461c0a03fc07f007601b401787590352029c19c82230bc60f0439b86350aa1029e017837d074101fe6e68795007700ec036802f014e06a410f83c10eb2103c03f40a7807601b46e6802f0e021d6423a81a92132103c1e0807f8e6e18d42a2403b80da033c01d807f0672088c1e08bcb097501fe01d806d0976188c03f91830fe501fe036803b0976188c0678007005e1d64053403b819e01b4017875906fa06a401d821904461f4a01dc02f00da01240d487f506fa033c3ac803b23060f441e08537081e1e7439b81210c6a1f3406f87dd07d60622024c7f50eb2047a01dc02f0eb201b406790870296012412d86dd053606a43fa800703d60fac0c6807f039618d414883d3036600ec7d9871483d71d642fb878880931a0431a8048819f37343a2406d805e01b4067862506c20d3c1c58fa7248e4264113839f0c4a1d641bf81ea845704842ef80eb02c907ae31287b4819f01b4017875904560dec19c82270f560d741e783e1021603341c383ef08ea033c36287590672089c1ae87ab079e042c066838707de0f343dc841306ce054a067c06d06f6089c19c83cf0f5600bc00385870eb20d74745810b019a0e2406783cd07c20f1c15686390e6208ac3dc885d057207ac2ea8f3b1cfa023447741eb850e37640f5828a857317045b688011bb209ec15c82f08d8b179c18781bd057a16ea249c7310bce124c187437b84560dec376439f873e1c7a1bdc06d005e0dec34e822b0e011a763ac87f51862162637f809486f700bc036822b0e021d6412d847506f60fec09085df2446327c07587150252059a1bdc47504b61b7484c87590c6e0dfc328837b09ad0dfe1a2837e86f70dec36e83e30adf13e4881437b993e03ac1bd87151e12059a23ac25b0dba1be21c6c8db0fd108ae017806d0eb208f4003812b1bf905e684683630dce123203dd17d021501b6036807a82bb03641c3412b8c4636c420390cc80f719d43df406d80da01ec017837d0eb2088c3e983390f3a005c10c879480f700bc1be806d0e8a18f412d80070eb216243ba804f00f61e0c1f1890302ba3b2447983cf0256079c66e415d805e0df43a2804f0eb2001c12d86dd067244b43fa879680f700bc1be806d0e8a18f402780070c7218a43e9875904b61b7419c912d0fea0e340958e051d92140c6ec406d80da057431a802f04b61b741be875900f61ea4885822b02f21e2482683e30d3a141405c8f090236059c3ba417980da0574017807b221608ac12d86dd0fea05e4169869c82f300bc3ac815d00da001c03d8137221608ac764825b0dba17dc1e8852082bb00bc12d81790f06057212dc70d05161c3a0bcc02f00da0df4003858900f61ea43ac878507c606c431b885d02f2421c34e80b9153905e6003802f06fa18dc42e86270eb2238c54e415d805e0df40ae863680f7001c017837d0fea01ec8ac86210e2a3a3c6ec407b8fea1fda036c02f06fa01b403d8a4082bb1fd43e6407f84b63b6c784871480f718e40f4807b024243da03dc02f06fa05e2003c0070e4e15ba003c56f005e01ec03f89210fea13e40d48095081e1c546bc80b9000e18d4143407f8a46057203dc07f0ade1fe403d8475044e1c7a23ac07b0ff215bc03f871f0f721fec31e407b8ff215bc3de807f005e1ce449087f509f21b1423a80950e2a138c00387b90f52106c03d8a89155a357c3b485c50be24a041128a3511823ebc43987c48ff31a442b741798e661cc40bc4777963e290c3518a4a8e0b1db43b48afc8adf1c14092856f0f291c163fc802f0ade1d6440f87770c6a10841a18704903f007431b47f9805e15bc31c87f91037049c1fd47f98c7218f403d8c4e8adf01fc017862306fa46644eb840d1b9902c6399855480ff15bc03f8c99073e01fc3fc802f084a103c6bc86350162204e49086f98fea4a0404a439f873e1be4335895488eb248423a47fb884607a42acc52f06b101fe03f856f0e0101fe3fc80b10ade00bc3ac89210fea1b1484c84f9012a3b2438a80b90ab2135c03f82848ff302c42b7802f0e02001e3ac89210c6e13e4399862707f61c3c8ec8127000e3ee20bcc7590aa902c6058856f19320d341d040b18ff20d34058910b0e0a2902058c56f005e12ec3fc807b12421fd404a834f0eb2108c310840f0e2a1c3441d80b10ff618d421581788ff71fd4310870d0eb207a44198fb88ff315bc31b86290e660d348f583a187421dd23fbc6210e2a3ecc25a47f587de1b7c23b47f38c6e00e621280388adf188c8cc856f047a24fc32c47bf8cf227fa2b7c02f06fa0e742b747af844e027c3dc471f8cea1efa2b9c5290cb115c6311823d0ae236c2017c675005d15c63d8871e805f15c40178fa70ae618943d7875d047a36c4203871e8ae315c4017c02f0df11fc60de85ba8ae31ebc2b9802f0eba188c11e90d51b62137c91485710eba08f46d886230bbe)) (q (ReplayFast.packedGroup 6 0x171c5cd4467981a097c09144399ca22dbc2768bae801310e4004445f88be335a232c05d23951186232846d08c2119c6304745953a37c46fd44eb9f6a13ac00d4445902a111432b47278c4614e22eccb630bb21e1a232c74508ba119463a45a58d9e474c2d28fc488d30234055445f88d2114c66642ed85da1f02223c803185a195a16fcf9d14e1096616f825908be31346288447189516862d087268e03438c38047658e5a106217ec2fd054d1d1671d846b18c509be137825904be314a137cc4504de371216fc2df0e891d8e00b810a85930b24887475381963abc1fb4745988630f42238c3e88bf097c16fc2df08be114c6e542df85be374a393c9350b16285238fc4dd1ff91c0e50a8431144d1c06380859d0b0625b2380c9770b162e4208acb79022a2b8a37fca0708e6286a37cc6770cda289a37ac28d075d1bb64d989671702073c5f18fec8db30a3452d46c589c217f21b5c88f0a2a1cec3a9833706d510f626e843d090217da34bc41f1acd15461e690c881cb1d7c09280e48a230fec2078d7882ef14a40bb40b3884e47fc825855124de01ac04680b3092a1442343c7590cfe179c18783a309b6123c1d98017030919fe1f580a08c671d64187431188aa0a0c209831101291816292852f081217020c6d0bb076616ec396818c8beb3e8403585010c35167e705877301fa0fea2cdc2270fde1f1a01ec03d06b9033e08280ce8b3305c47e042c38c460b0a2cbc42300350e8628e83a08b1313e43894575a4de15be1e092448adb06a432445538aa608cc2cf4565815e428c4ce84db09f1070659a81c08aa7151c0b2852902611136226822709431ccc31c40cf884e135425080cf0a95150625683c303d114be2928f6d1db10dc675483708a4320540d6450d8c3e0e8226ac7730a82382a08fc519023d0076311801c89a71d5c2fa406f8e5e01ba205c4ff096905b6205816c89a3005c46644ad8c4e15b2250c52722990ebe3b483ae893f0d14290449383fe4392217c731085d10ee351855287431cf43cc439f814e2d421ccc33923d50dfe35584a086f71a4c247882d0d2d01be39a806f23390d9e39b8e010a8610a21b0c6d710b218120e0c1c11649087629385e281a3087406842078a1a081a178c6ad093d0b0e3aa81be8573149c1e1428b802e123a13cc755062909162e389fc840f135437a41eb86e216fa0ced27b0509048e6718c9d10aa351a06fc61f08e6037a053cad107262a1a036c675014e19c40368b4e81bf0cdc2cc40a781be0f341e780a701be06a40f58227213210542f1835c814f067406f80a703e219c433c806d0e7228344e58987140a048c511841f0ed21aac06d8a3b197611bc50b851501e6284a053c19d01be029c0f8c2271481029e338867900da28342b289cb130e281451186ab014d0676308819d0ce2037c03681eb2132194419f844d073225520f5c6710cf201b44fd419d8ce219e406f806d000e1ce456f8ae113ca2bb451f82271d1642643b486a51182194420d8873067e45d2091c46708c219c433c8a230ed21fb208fc4ff084e267425a886d0c790476395849281bf19c40368a8700da19c40038bf8819f14a41e1407582d60672037c5e700e901b633c867500da27fc8b4806e80eb048c3c4406f8cea01b4003871880db01b4003807480db19e403780071b9a06a403680cf044e088c1e0863313bd033e003894f1bfa001c6e680cf03d61b6436d8588819f37f40d48dcd0c461d6c14887a480db1d9403781a91b9a01b411185e30b2101b60368007211d01b603683c7000e0df4311806f00da06a46d9909712e21ce40678ba501be0e4c08f811d1146227452a90ab158d037e1be8ba50c4601bc03681a91bfa36cc84b841b12e237340008679000e1ce410380df0db207aa06fc06f035236cc84c83c10c46425c00380df0db60bac2b7809481bf37340f58dfc80db0df403781a90c4625c46e68679000e2c5c1458227044601b40f88279087a09143568a03000e1ce406f877711c1091631190ed213a166c122427981261b6472982450e221344331420793c6270c4c190c313c1033e29284ad0db2033c2dd84d309ba4272067d05920d24272037c0cf00de19e433a82071b9906360c685e706dd081e11389fe819f01bc00386750e31029e3b4819680df001c037807580c249244a7406f9b9a01bc0039085044e19e44f9406f8eca01ba036cdcd0446089c6fe86230eb601b439b852f09ad01be6e68075044e37f420d837d0002001c3b1867900de029c0f681eb0a2a0b0c356886f1cbe0f1c58b8cbb01be081a053cdcd0446089c0678dfd0c461d6c036893f00fe06fc053868680df01d41e3800706fa373403a82270cf21d8c6fe841b162e0fcc100806f03da14541618cbb10de397c10391a501be37ac3bd867f143d081e70389ce81bf46943bc406f86fa2c5c0038dcd00ea089c33c8dfd0836188c3ad806d00de037c4f386a5138501d63b2803b05160df40008dcd1bfa188c00386c700ea07ac35686d90db61d9c003841b0e721afc3ff87a90eee228c15c88e5220e306203ad0991b9a37f4311875b0972005c2968011080e081c49f85751e0e09e403a84990e290ae651d914285170df400083d283d71c3c78381ea84b70cdc2cb41eb8e1a3a1433141458d4a05120e5c6ad0e1d047e1c98a34819f3c1c4bc8244814f) (q (ReplayFast.packedGroup 6 0x5cc1c440978da218843864003889a000c019406f9d52125404986dd029900ce1e68097178200cc04b806f01f603844288357044e1fcc3c183fb0c76415420d851316b209ec19d873b16610cee46088730a7e2cc213fc58f0d6909ee3548a4c84ab0fec0c5c7f90c75025e019813f0fe6089c067806f01c203ec04b838b2192208c01690e907f61a4c31d4097806604fc0678097044e1fcc03780fb0fd203a60c580e1083645640748783118221cc598811b9f9214fa074c73b160e2e145bc8b7d08621ee45e940978fe629343548b5880df04fc3e3859b067a0cfc2cb403380de00cc09f822709aa1e8c3b1875900f62004085406f844e00cc3d180e106721d6409f87f309aa09fc2c690c9104620b40b9838900de079c04b913b100a11a40f380e9023609ec73e80d081d31fcc19d8936812f16343b2809680df00cc19c83ef0eb204fc13f87a300de086c2fa841308f500ce09f87f3044e1354074875704fe4324411803303ce258c5e08a4d012e2d5412a86ed0c3e1abc39d86f5160109fe11384d50baa1894211807b082a0d72074c13f044e13543f980e916b209fc526833b8d5204fc240822709aa1fcc0f3858d0676208c20a835d01c21bb441186a90e76231c45482dd17262c2c06a8b968677089c26a864d067509fe3f98b5903ce16341138783149a1aa43de86ed01c23f241ae8cbb0e663fca074c13f044e13543f9802d0f0609fc5aa895b15ae2d445808b31166a03a41d98751066e187c39d8d1c84ff04fc11384d50baa1894211841506ba0f8417e824d094e186c1d88e8d1d6609fa3dec1e716b21e0c52686a90ecb1e5c37647358bce086a074c9ab12b603a4598413f879e0f1c09f42fb8e560bec1fa46d989f21c3a2f1c3030e1d06065bc8431170904fe1138a4103020d6c09f4181830204fe09f8833007907c6369870c827f04fc3ab822703c63a2c31c90990e661fec09b413f827e178c08281f08d27106c35a8b308cbb1cb4395863b249a442c21b43f187e208ea2f1c8330eca20ac11387c70e6a1cbc399833f0c7649c4204848f239e136c3c244198f7a006a1bdc69f0d321ba4611428b86f62064349413f88321d943f9828b079a29ac0708073027d106620c822706ba1cd4399833d067e18ec21b9270851710643b2828a883320d420c8227104d106641588350eb20ce4080865d046e1b642f183c1103238043138418906b20ac419c2270f4520ae3f983cd0eca096a413cb770c79209608d895a81bf1e0c5268ad716a22c845988b0103822d045aa87510e76037a1d9cb3d19f62cc2145c2ff0bce15ac31f83b30b760a2c0c2425b949a26ac56b8b21167a2c045a0825b16a904fe0f3813e835706ac83b861a90471db43b48b14904339b47888786903f258c66e413f949a26ac59081cf027d202635586a916dd121e24386e70d31200639883588ff710942f147f99c02388a3fbc38b00d91fce3b2806c8fdf1d7411e899486d30eb41b447ed83be125234dc22d0d351ef60de87bc8f6b30a4387427784ee1c3a2d5c12702150e8e1e783a28947006c24584a2828f051c2d5801a8ef31b443bc831d0e261cac8fb902a89f71b4427f84fb0f3240ac39585f70f091e6676787958bee3eea3bcc31d1cf21ed2327c7950bc50e8e19c83850f460f1c7e183a284570ce407d822b06b90fbe3ac83ef1f510bee18182fb0d3512be0a383150e6e006474f43a387123bf413f4315828e006c40c86990d3e1ba415342bd8c5649b2050cf73095d01be05085e70c660fbc15e83a2805b01bc17f831506ba1cb4016919c876b1d54370862b0cc239ac92a41f98da21d5c54c81f8863b1b440fc43178bce0c5c1da831d0c9d05268d781488c871d9c3b58ba88b27205419091e11822239a2c0c1470d01073e4ad81cf135509562c98254838b16040e244698ef225f222fc81517ce1a6222bc45f182500f6226803c88a730b4915870c889300643cc403d807a078e11384488007089c001403d807a45a41ad8003a132000a0c9c1e30c3500a60148442807b089c8b483c707e600f41c5806d24fa064c224c4a106b9064e37780c3079a0f3c1e3818108923e547598cc51b1a20b46b281931355112637780c318b611242298e871c4a115c71a445388a6101c21f84690851112640a8b6d08a506060808280807b45a41e383f3079a00f42ea806d0dde030c93e8e210c76441431382ad1bda190c20f84491c4a06045904449889238d201ec03d02021fa61fd863a8ecb089c1c5419d8172067219dc33b06b91b660658eaf225919165c38b850d762e2a229ce251c62114c62d4643970e1b6458346318c8a190c6e3462d8c5a1d9432f45d5844e01f2241c5d51bb1094e318825309051bde045808d0ded1e6631887988f9b02e43a247c5808e07840b347bf8ece3e22235cc7708d611446354267a14e099c71d84511c711ef624584188f7305c44d947b58e561e6217ec69f05fa1a623d7cb0b2426297a3bccb99171207144de41cf839e2d2219dc33b082a094c3bc4799a36a195a3bac0170ee91e5e7e488088f2b122c34947838ed61db458747798e66120c20a47778902006a3bac48b24e1120e241869e8ee743ac2de459392f62e142c98baa835f12240d74255937225ec5c28255173d11b65b480d71371025e4de8b89174e2c644be8097175d095e5b98257135e) (ReplayFast.packedGroup 6 0x2260198101005a1d6419c80890e6e149c1e18033005a0ce43ac80890e6e05b431d4089805a00cc001853880670f1c1e682e104661cc40f1802d006640ac1b480891b0210f46754089805a08cc39880330fea1d6419c800305a900ce119820d052e022410d81e304661cc417092530066000c016804f12c6079c3ac83390142037406c881f046232b40358f73011a0fdc2414231925619dc49140a183c608cc39882e10112494c019802d0eb20ce429a87f9036e028425982e0811308cc3988639052e08cc170821b05ae161c01687590462150406e80d9053201ac045808d21c2022214cc02d03ce32b4001804f103e001c49642318466000c3988639044600b43ac83390fb616c210dc23305c200b410d85ed03c61cc414c925305063ad420981150462186a14cc29904650b8611982d7005a1cc43ac8339026e18da16bc2330a4e14a41e1820c85ab083401785b0853300b43ac873105c218e411187310672000c2d88051048d08ce01683390eb21cdc5e5823284b7468c8f48786846700b43ac8339041a18d411982990e8908ce001804e841b1e8c01641e3879a0f1c0168759067239ac0f181890e6216c20f1c02d0eb220820e0c3050b6a1a2a0c4c759242e486c374847682f72d543528a4c82f3415c5c341479316281c02e89cc805b0f1c016413f92860e52063c0c716b104c607d801a825f2c845aa8473168104b61938123a2fe280208ec6e90dce0252074c28d015f333c68983ae805b0f3c057837d01d200b408e88510eae0f340368b31019e29345808ad70e760cdc091828d0d4a487c1d741238d5a34cc3c3411d80060d84074c0af005a1d5c1f8817b05ea420a057c0e9015e2d62074c0af000619dc50040c786122932057c0af005a000c036862b0dc243cc370920124ad02ce28b8b30815f031c5ac80c700061be2037c28908de0d8a016c3cd005a1d540f1802d015e01bc5ac80030cee11a2057c3b500d901be1da802c807b187c0b8843a805b0f340168355094100ce3e480b2805b00f4019802d00de038405780df00da208c5a48ad716a22cf45808b3106d62d5206fc20d08b502be00184bb01be02bc2348b510cde2d62057c625015d037e00180e1097610445a48b3d16022cc439d8cf7111d02be24280ad202e0bf201ec06f0066000c08283610c9e088c1c54033807a00cc01680af00da033c52686a5028d033e0368b54815f000c19e403d806600b40378003020a0cf41b04033815e00b4037803301f600f4067806d0aa2051a067c253095e0f0c3fe403d815e00b401e8411028d00f6037803301f602bc0368625095e1ff43ff837a806702bc016806f01c204b42c380c7149a2d643c180330d5200f2063c003097502be0378003020a105203cc57d05b900b603780af020a03ec063835b005a01e406784ff0c2a0fec23d818b21622b32067c07900da01bc057835b005a04142a880e90c79031e03780af01f6041403c825b023a0d6c3f4865d06cd02be1d18079827e01be037835d025e000c1118079015e033c874878f0342031c0de85bd01be085c1f740df87523d340b440c7a1d2080400180c700da2d045268b0116aa05c466940cf8da218941ab8c1708b502be03c835d044604bc06780af0fc6096a057c625205649dc153407980de0d74108812f000602bc06784bb1402037c2268b59149a2d44580807916a9037e0e08b58815f02bc097800301be2adc3c781a108ea105c3ff40df8fc602be1ae800304b6205c55b91ff02f101be1ae812f0006088c06f812309fe02bc0c4806f03be11f4119406f826201ba0c4c0170812102c1d48f4d2389048e00185530312048c12dc06d04b508ce0f082d48263189419f41238006154c11186d10c4a1de4846801709260e9c7dd808b240e0134098861302c1037e001835d1e8204bc19382d70246037c256917f1f2a08cc026808b011a14043f6811481bf048c001855301be06262f38297023a0c6a06fc06d2192037a091c0030aa6189440b8317102e0c9c7a084871f4e45fc25582330312031c1308122890f154c40b86250ffd0b5e0018469000604bc2a9835d0c4a205c16b8317862e1ffa16bc35d102e11bc001812f0aa63e9c20d84bb142a283c2be82d682eb05d45108a150af6283a240c0bf0a1111d60d092110b81085e10b851a88b71b44312908d0cae0e9c244845a88d301b4500445b8116142490343a798462994153433d8da2420c3868e53017e0c943ca42d79436283c4c5859913dd070652686a9028f1e0c5a08b3113562cf45808b4903821cec16b412f867a11a41ae87350006088c1b091dd0da20e9c0a3812f08b604d2234c003082911362428816882b12ec1ca44119012294c3538a6e80f30c2403c43578da2088c312908d06ae121c3cc43ef995a031a0bcc17922b6124c796878a8767088c2c8433d867a0e8e001836180da0e5219ec003067a0d721abc779067f13ec815920718450cf640b8fa723ea39ec0278dd8862318cc18886e10d0d089e31586e1209a407c2088534800745a400141e386c23602001c3c70005045620984b0807b161c469879711022b8c4b38b7917023b445be40338e762f4408a896680070f3c0f1835b000600f40f180330c721cac1d182390f56042c06683f5244504fe1ad838a806704fc11384d4801b062400640038066000c11384748677))))) (q (q (q (ReplayFast.packedGroup 6 0x3ba43be800f0e3a191436589b8895717e421d825c894712345ac84a30b3a256a251d099000212a48c48b410b96293432184a30d561a944a58b5508ea12b43f782130222006c17585f91a2d128e39e90c112b5070640e80390381128651c839b126d123633b848c892b011464c448d800e123450044938eba15c2246c007010a0e363ae8623047a0e3433244878e7a2a32241c1430c86445c1a086251ae111ee3058faf113e1d9c390887f176e3bb45cd447585c215cc92244698d5a116e3128c16889b163c2e88993074636bc474887d10fe13d427485a70ef621c444f86c3111e183407785b6887b0a346fa443b90ba456431b40ad895a189405685330cb10086843802083fb07f43ed442f802e049c018c03109850cb61a081ee85e7189434082f3081d007e123832d003d0ebe19a83ae87eb108c20741c5926a262c50a81c5141d090e12183f4882f0f244f74415866a1eba1fcc22d0e190f864dd80ef170d0dce5c280ef13710cee0038a00846f05ac1b941759316283c0ba83f91429082e3b3872317622e6c5c589bf0af616b2101c7a110dd034e1f080d323d20cea040c343046e080c1058080881b2d443368b588817019c477407f847a01fc6c086d70fea13e42a687110172368a1d7c57d075d0fe628a86ca87ef1d9c8f943f18cb6169a1f7c5ad137d0eee93c82dc875f14543a788de874f121415943a38b1e14542e88eec86b31d641ac431d88120aca11ac2350a8904662928119015b191c60b80ad22561522138c75904e20c721cecb6108622da21ccc5fd09c21c321cac0630f450e2611e8a46865302fc04a84fd06510de63ac83eb07750db67b280aa86d70f0477143698752013405c84b4806300c41fa40978fea025a1b3c5df0035071e1a2812101fa071a015c75d070a00ac334426782d23bbc383844304cd0d863108cb0829f0fd40a7435987d63d4a1abc5f30fcd085e3948217214905c60b88cc0867f03bc1a9433d80160f4a195c6d10aad0a762eb829c86371d6408e878508ee17b432943178f22249a15ec7590dc208f415e431595020e4c56543078c561692182c76711810bce292877485d7005c2ac42e780060e620b9c62f02e50b8629382e685af1d2c2d7426584ca41fa16ac7690dc90b0e3a58806813b1dac04e42b98e96212a14ec51d22690a66370912680e301c47958714852f0d0486c8bca8073149440e88970071078e6b8852b03c50a2e39585df07f50a0621b87f084b7109420784d107f61a0212ac5e707cd08ce4fd839d150d08c62188ccc845747b42a242278eb20d041f5906708ee13842fb8525208a086e53680a08433060c302416599320592107c6250d3e1f5c846420da2da2a2a104d1eb23cd078e1bc857883870a8c34d40b18e6202c20e0c523084a0d640dbc4250a2106d68be810e83130a7433e4173868620320b6c5230ebe04942fd41658f4a148c0bf83590211056e430923c827b0c1c31c412d824a0072085c6d12119040614f814106c61b8c24640df83c208b2065c4a3086e06f419540c784822034216918a80f71b3c315870f24ee4254341402d818e2802006c3cf078e01ec1be800d005a032c0fb80030215032e03d837d079a00b419c807b0196088c3ac800d00061fd401785df0f39032e03d802d001a1fd400180cb01be0a3c12340df805a1e8c07d81050eb20ce408080df027a0fec10781be820300b43ac833904a9032e016800d009201ee0168339020201ec5e5842f1b9902262ab85eb0aed01ee03d802d02020904044833905850226065835b025a04040168339001a032c075815b05d61d640b2822b0111059629482b882b711dc1b68164825b04b41ad80ca825b00b400687590bbe032c0808339025a022631180890c6d04b6016800d067247fc08087590bbe4334398862f09ae152a065c101005a00343d180fb019604b412085c8825b00b400683cd0f4603ec3ac8339070a04b419c84f705e6083c0de412d9e2207040c440cb805a0ce400681010f46041407d8759025a090412184f702621fe40db80cb0c5a1bac04a87cd04cd04b60168339001a04043d1810501f60f3400183270eb20e145238227227a11a2080c02d001a000c08081f702170e648b282090c71040603d802d067200343ac8003020222f4111802f0386468c04981210f1a0f0c1fd81b50a621cda080c02d001a1e8c07d828080f700b43ac8339001a0e2403d815b0bbe000c1e6810104460c54036812c8203003401687590bbe0a0203dc02d001a0ce43d187590bbe088c03d80a187f606fa03dc02d06721d6400685df0f4601ec04483fb0c6d022631a87f880f700b400687a323fe1d6410c4033809a3762006c3c7005a00cc08080a1001a02243ac807b021619543044101805a000c050810103fa22f48d18476820300b404480a10eb2000c10683e104b50286044800d005a00cc3ac83390b560e22044c02d00660034080833907f635e2006c033005a2f04106840d001a1082019c3c7005a1d6401980890142188c03d40d982e6291a050c02d006602241f087590672000c05091e901a705cc1c340a18066000c01687590672028406980cd0aa902860168759067247ba044c02d0066040419c80a101120fe41e18033020200b419c80a101122f2c2a186668143491415c809e811300cc080802d0eb20ce404485810515) (ReplayFast.packedGroup 6 0x1d9c48f891b23ce10c42268055166205ec29284270232152a02ac5d1114634a43df8ee910fa07440e682ef0d823bb428f8560808f2a34246800f008e1d641278b590fea0df48f38a4d16822d4410a807f12420edc0928095160202c48cc8c991662015422580810f022b6c4f88503081502063fa8921012a0edc0434055a3ce26ac93c810f0ac60154417407f8e7a235c8de85c70a3a3bb443e8885105242dc0b5846f00fe2c0419a809d0c3e3d843c0407f8eb20d041f5835904760b92023ca8d02b60004321800f049e01fc04080bd23ce40bc5a089ab161a49e45988b7b0a2e011c21986cb012e2c04237817b0682433c1b1820523d502f64b184c7024a373405bc2eb021e1e3a04bcdfd1b9a0fd490540818002093c12b85f921d2293493c82151a2e17746df407f801e093c03f816d23cd01fe0ad8001001e1cf412782570bf201fc526902f237a02844f884270b3e37f41b48f0516a21104218808118d618940fe825f1bad0206127859f1e0a109c1b4904b1f9642c47b9825880ff0e6c39e84a112da25fc050874112bd011e077843502e1003e546800f012e28040ad80470a5617c403f85211abd011e0ad80810c0e43a484c822702b61fd404090990eb220dc303810d07a60d041f58387012a0484023810f09ae099a040c759010217c403f81ad20c635bc40a881b03c502063ac8475010206a484c852f103a006c12d8292810314943ac8625057a02043408447068a0d04207831d0831025e39e800f091a025c51789cd146200043b3898b016e283c2c780bd0ebe14ac0768a0702160d045368bcb0411042e4e6873d13de042c51586a5051a231c365918711521c940b5830d0d1d042e31283a681db1aac0cb40bd941e28c43b3873d142a05d405089930d4a281c4748a2b08d2169a05bc00f0382149451889cd142a02849228a068143160c35584ed07ed025e00780b7012e056c000810d04d602f484c852b0ebe03b41a090cf03de1b2411c86270216113c2e081830141042e185862123ca1622076c0bd0002120c39e842f01da29ac46388c11cbe3b54085410d92c6073a085c42f213200043af8a410142042c1088331137e0cfc5c5410ba13214ac3af8a4101420fec00d8211066218dc20383530f860dcc88483e081db42643bb40bda13218943ef8fa71ae210ac21b83410891025e2498096815b08f40954097891a025c0008a4d21d21cf405e80ad222e03b45358b3d07762cc2076d099095a06f400d81830ee502b621d800121d21cf41c58625015a3e9c10887ff00ca082c1b1828908da03b44db80d716c103b621892791a1902f621d909921d202f41568b3d02162cf487485d101da138c1cc825c82173f348f18bb681db17441fb8b310d4a36bc5d940bd815a460204bd0e90e7a2ef45cc809717121d9c4c988e911a6169c23490c8816f003c29280b7017a056c0d49099081e006c2158bcb0b26049c7dc92230bde479436c40bd8ebe149431287df0f4e0acc2458658816f003c29280b70e023b8c0b740b7801e11d439e848d012e00040d490990036207420d80b7208a050c05e85c5064211bc0768a5f16c2430c4db40ed828629342e889bf01b62dc205ec1a90a4a103c5e58001017a29ac59084ed08f502f629290990352006c090840f0a6e04d48228bcb0b260e2c17991dd05f612242dc8383047203ac04a846b017a058205bca4d2312252c86284a8812f1cf45de8b99087210441fb400f951a003c500408783f20d8405b9196801f003c0ad8087012e071c5a040978fea258c8748921024a13e404a87150e1e011c22c8166810f2d04007815b21321fd439e876b038e03b41718087076e248440982a709f20254225821102161c54023850302d229ac07080f900360fec89283310809021e1be87590e7a47540bc810d14be021c2e2906320ce1e141ea8b0b0da21052043d11d16c2025c04386a5172d04362e3911d021a299c5b4809704c6021a0bcc76b170a2de43a784310b8e156c43e834f02f2228a171c2e3076e0cf2171c76b06fa475459882e3136e297c36586ab0d4a2d8404b8b9685c71dac2e3911d021a299c4dc8b690d96025c131c6a5176504363a784311b5e117476b40eda1321fd41be81cf044e248417584f9021a196438a870f095a204422c80ec844f2d4452687f5167a10ec1e5843116020a9c0858df3051a2d520e7c1e7042604440e78cf0838f42641be875903520f0400d840f0e6e1874312826305c6089c1b581c685c71cf45a88b3d06f2027419a8b0084c71d64490812709f210fc1c3870f1e463ee20adc48d16b1021e28b876b06c9003e500848d0946003c2c78583010e000484c816f21d20494135801d05d618dc32c852d02b505be84c816e810f2e245cc826b1931003e5ac8b5b2132003c0438a6104c61a942568ba300361fbc09087df04ae0b8a043d0990002172c04383890f6e29ac8c0862500e63e9c1a081ef0ffe117c2fc8e471c86336424d839c8713172c84c84ad081e006c090838905c61f7c0bd42e38bf210ec15584ab1672138c6dd83d524460e0c0758638810f426400081a9078214dc2b7801b010e29ac090838b0fde3e9c3ef8445041e17e4171838301d605843838f0908d5003e5a0873d0c86228c472889d213200042e58faf2156138c59084ad081e006c09083890ade12ac3ef84c307aa)) (q (ReplayFast.packedGroup 6 0x2b2024c0ed0a2a41fc81783a310fa21c433892790a7901060028041000a460c00f802301a21fd43ac91e7048e019c212804881a300148c1801f20fe02d481785d101021d3c21880df000a15d44f884ed215636ec44f889b07aa21fc72f8561148a044c3c087cb070502d68df8b3c8047008c8c1800481070d0c1108069059e025411f90de80cb01943c74023800a002c01186230eba02ac00f80d120fe037c05a80e313e2141c04180eb20ea03b68dd8b3081d7141c3ae89f120fe0374279813708121a2c722878108e6127c072d0311681038e3ae86230c6e108c00d812122fa1e3a05ac01f01be41fc07189f101ba1a9c05a902e81c7008c3ae8623015600146e68637025612b407580510242057a06fd07f166e160c59e40d184fa008a065c739090d02d606e84f30cea2cf424383f680cf18dc3138066810308cc5a84023800a002c002801f0156020483f90e9087600cc12380dd09e6008c1ac87590bbe061406883a9009a3a0c08780b5096e032c4c240d19bb21d1405b85068047037421d803300463c7c0268e830dee034206ec20d16b1008e6ec87450a0e129c7b383c9004616fc1328b388067022c049850f0065032e0c880cb1a95036e2798dae819706446508ce68093103c02440b788460fd402440818352006c29b80808157007c8f340478e62189c0234083836a007c00d808182421e3a033c6370e560d9a028d1830035012600d81210bbe47a41c340478ebe103c3ea801a805b18a4110863a804301440a7401f800a01dc0028061044a1fdc206400f82ba1cda002c007001e001400f80210eb2011c26984c1167a2cc402489f1005a0f9c12a82710b8a2d043c091131dba340a016c005001e011c526804913e21aac00f802109822cc42698b3d03ba00b45ac80670c66077c35684e322261e7c43a4067800a003c0238b410ed6007c01084c1166201244f88a4d0d56134c59e89f10a2a032a024c005001e007c010804709a62cf42608b310a2a0f2c1d680670f061e042be8a4d154a106c31b863d210e0fea010c01f000a003c010848323ce293400080e5024a131c0ee8ee516b22d040b18f9916621aa428b80e101f20fec46988771fe614fa010c01f000a003c0238001149a40bc59e8b590ece1aa401084c113e23e6459888d310ee444a010c005008e007c0008021149a2d64354902f167a1d2c3b38082808f00148f3401f800a003c023801f0bd607ec2ab91e7201e137c30181250d2a2dfa00fc00f008e001400f804923cd007e0078047000a479c00f831107a60d041f58359052e0a643f0401f800a003c02391e7003e26ac52689f100ba2d640168b3d064e13bc0408f2b245632e42188677144d02060398cbc803f1d641e9829b07d619fc1ac84770602007a023c00523ce020402384c71b99011e0238081800a479c04080a1824a326405b4081800a003c8f38b3d1356293404080a10c36138c27f89f10d5602ac598841f22262a4469740ab89fa141427f84e30c2e0b4c2ff87e3103a03841e9841b084a22c4055816b0a5d032e20f857d1975028681782ab0ece26ac5268327005a2d64354861b09c6032c4f88f2b00ba2f2445182c7117608440508708819729345ac86a9167a020e14d8f99166215f407f8ab48103001400791e7205e1d9c4d58a4d0102020c27184ff13e2032c7cc86971661032e0f084fd012a184c1e9834107d202ac3ec80bd05ca0e0c8c581590a8d02f615d82af0a8d02ae31281c28107003c00291e70102078459e89ab149a020c1bb89f100ba1c547298325200a0e0c8c58ea502b2110c22b854704a1020e0f080ab017a394c192900507fa020c1c140bd83c202ac389906d098a055c06f83832046020e09083d30c2a38ac7eb408196b219dc040401f803e020c0ca83848103289c3368a2e80e345541b6400580e21a44038800f09a6103484c80710102003c00081650d9a001409682eb024a006c3d881f480e3003c05e869d008e02f4038800f0002159459880cb14722a8c5498abf0a2a15f435587672231032e7cc8b3100021ea40658a5f17362d844db87670d56107c02e80ef11a6036c272887708de05ac2e0811a81973e6459880cb01c629ac88b8f211f320372071c0011f320e2c10880ed0ece1c8c07183ee81db3c8406e86ab1641032e7908b31213229c45338a530afa1d9c218841f01fe3b5c53585c505be46047d3906b019503762be80fe817b0e34206406783ba0eb41e587590636189412980670a023bd420787f90e6e0374073400592962934254811104260012038c00f017a011c21d8b3d0d3a047c84c81a90c922d442188a4d12b6162c4a58001095201c402e8ccc817b10343ae823d025608d2002c05d00e60012058ca6f17322ed458c8bb9086210f2056c87b0abd02861c580c2812f1dac2e3880e81034264312832d0101003e003800e810f42643284081a1320e2c3ef91dd086e3e9a02ac5c7167d011e3ae8dfd015a0152007cb49001e12340238b5906fa01fe3398b50808f011c54640558eba37f46e691770255011e023800f049e056c00091e7149a40bc4d5876700aa1d7c2958125092a2cc407689f1012e15541a083d280ab003c0ad8001049e26ac8178a4d07361cf4023835f237a02844f8805516a200863ae8dfd1b9a04ac1fa802080ab1cf4526902f237a02844f8874b11ae) (q (ReplayFast.packedGroup 6 0x195c075c6fd045903961958001067a038e1e3838b04524774312842106560fcc01a40df8f6a4232069c3c700a20a9406940dd87d23f5a06cc1ff018d034e1e480d3043e031c0de84ad068e021c0c185c1078a11f427c85e30d7d034e15280d3030607a2069c005078e07ac31c863d0e62034c2e08b6d0e19034e7ef8ed281a32d741e240cd845e1afa063c2a921b63e32062c00515ad02a6099802c81131d2c2e885150af61d9c39d905d05ba0fdc46987bf1dd206e40548881097e0bbc062855c805b022401640c385aa2a22035d04b00d6414c05240b7800a1c62032c61f0d76019205ac5e7061e0c0c3c440658d4a0a3419b8064816330cc26580b104e609a461b40b198aa09b46d640ad8b461eca04fc28f03b1012e112863d00c2002c1e4841b248e187404f838b07a2012c00182b100da2d44411866d00e23a9c5c483af157902ae336871881431d341ed85a8811f1cf41ba408b8ea21d2457a4089800600ca041c005210902062e88db70b4d01c600283151679019e2d185f880130024275406587b60be2031c22100350146002838e809f098413a8c3a808f0d1c1e24035806a1c5438689a709b623dc31b86390f660124023851b0c3501262dc83e50c31011e16886190b7a3b6c10f81bc808b0f4c0a583c4806b001485e838b006a087c111838e806b42f43128fa7099e1ecc3ff8525006a0ffc76c40358c4a00d493b82d2806b133c7d387b30c4a1ffc3f1840907160a443978035000212742dc8f670e1e04ec1e2835b067900d601a8fbb0da21c3424e870e808700343ac838e808328542c18a20806b406401a4039800a00341c74035891e445426d878a8067001409f4031820e040c016402f9456289c37f88aa805b00141c8402b800a0e7a014c1ff054e30a49348200804b1cf4462402388b62bc2010c461251e1d1200fd0e1234d00560458dc0801f438474840078e7a470a002c00f000e07cc002400f800e1d7c002800f05ce07dc09283c71df60034010400f800a001c00780030029003e0028007001e0f1c006875f0c7a10bc0f481b711e5005611180470841003e19c800306ba088c02381ee800f00140068007000a0ce45e5800f0c460ce411183c7018d003e00280070eba003c00a8339026238041ad863c802b001419c8007001e036412086230eba2f2c8be821d00c5003e002800d000a0ce41ae8223078e001c311875d001e236c3a9802a801f001c3ae800506720d7431183c70446090c007879a800f00141e78007000a0d6c0038005002a29041e680730fee000c2bf8727009e18ec8ac801f0046256c2c58b3c8047256c5a880431679007e5138a15028e16841184015800a001c00a80fb0a81005626a87f7078e00341e683390006034c396804f004a0e5420e80cd002a13fc8528729032601c407b8793029100560f38824800f00141e6833906ba005400f802f044615b41e3800d0006008c003856d057e00b2011c3c7067200a41e6835d001a000c55b8201000e008a017c0030f1e04842a0402d8ada050c59887d30f522adc1458a6b0ffe18dc20d8ec924e23982011c6ef1402030c33b80b0803f0054002833906ba088c1e68591005a085c003800500060ce4027858d00e629345988b2112b600d44d5801f083e017409b8cc8803f0014001800d078e050c5268023009e163403991f90702007c13783b10ad61f42016c3cd00060f1c0068007004b29340a18b590d5219dc0e24023940e1aac0e2401f9402119c4d54015800a003400f801506720d741e380030f1e04840d083fb0786008c39687730c6e00342118b75000e2dea011c00506720d74001878f02420fec111879a803f001400a85870672079c1ae8223078e00341e68003009e007c3e9833b04de21b48d68e0d070616cc18b89aa803f013c193843b067609bc019802e802b0ce41d9835c80233e9429f4005800a0f4405580150046009409280110bd602248ab8ef68023009401180050156007c00881250c460114032863680230494311875d022e3734110878f002212e40184025802a02ac00f80230c46001405a802506fa37346fe902f0442023c2b689f11d9210a407687ff0f52444c82f91d310de49c43c0888303aa0392012c01f002a02ac05a8023000a037401280ed0afa145401c82830622115407280950ed60784016841300d2186425884b50b8a11bc20d83488073007c05a802301ba009407685150afa40bc3b3802d0156007c31180050c6e106c8c1874b0eba12b41fa8051037e048407283870bae38b41ea8202805b07944f84025802a02ac00f86230eba001401c857501ca15b44f8801904420d0c016824102e604042778189070a106c3c0842d0b2a04e2011c0ab003e028400f80ab0102001405a84310e9e008c076857d0a2a001c33987471356276420d80ef1ee221bc43d855f022604f41088ad5082d008e0558005230615b200ac00507a20014005801f004602d483f80df008203b400a875d06fa37f4311902f083617443a583f105e23b5a00ac0230082007c06f80b523ce04cc83f80050562020421880490eb21fd41e48067002a00643148221068600b4885810f0882062c3108e3f1b6a34340c2913b09ea0d446b48083004a3332033c023003e02d406f8041010201243fa87590e9e10c407691e7048e019c28a841b016e36f4032886f0226) (ReplayFast.packedGroup 6 0x3b24885834a811303e4044407f81f23d3a03dc0ef01320d4a032d25716a100a60838397005219dc5ac4029820e0e5c0808a8d079a041c1cb8a4d001a2d6c0148dcd07160f1c5a88b5500ca2c02014c107072e29340068b5b049e001403f83c700f60fcc93e8b0100522d5419b8d37051a2fb203fc107072e01fa083c6790189040612780c680b7085402d40e98d4a0cd4074409f8da2027a07fc77f0d3103ee3509110808b406402240f9923e001407c890712020e5c00188fa81f3247c0028393120d03de2e38e570a3a1d3c2188583217d03b6006804c81bf18ec064c22500a102f60be903f0a8d01ae3b583a080b70c24232405787ba032201bc575034600da023c00301bd00de1708427103a01aa011c5d10ece008c01b8583101d00de01184970d4e13c405e86b90d6e18042a7874b0ba2011c3b880ed0bf23d9c2d1805b03a207342fe84d909ba2ffc5fe8057006e1004176405b8a9e1dc430080ed0bf2168c01184971ece1c5c35384f1017a1ae435b874b0ba2011c0c7860f17c2227444f889b0bfa05443f2886510fe397c26c84dd02660c4c7568a9517fe2ff41ef8037080211e442f88631ea21f0402d85831cee1572076c023092e13c430085d10df6213205ec5830101011e37d87710cf61ac43df80471ece1b1460340479812081c602402381da02f42e880f707b600142798583008e020430586ad113a22147cf802315d103de2c184f3057103ce2c183f681db02f437d86010872160c15c83db000a2b7205ec767017903ae26883d280b7016c0e8819a814b1eb421380a5008b011422740a7800a029a06fc00503d9037600286c681b3001486840c7800a43ea061c00508c502f62c282d681771aac69740b58d4644ba059c46f1171027e06f838a8117187c16d404f8e36340a026c00514a9012e39e86a911a5005e13c82ff000a179c00b85bf0b761cb43c483b906dd005e2f3804b061e1e2c396919d116e423401680170772053200bc1dd001a024c1f68185002e123c07283d28097002426d804b0de600b40f0811c8097136c05a86e9001a1cb48ce804b07a20f240c2801701ca123a025c4db016a1cb48ce86e90e561cbc18080091e4e42ec00685e7034a0f4c8358f4d00962db431b404b801a179c25a828121be087c02840478d620202022c0d306e100d62838bce806710c45cb40098066002430880450b76179c0048611008a00cc2e085bb0bca03cc01a8005008e006400b8627035249c45208637078e0f241de8f0509ae13e438a870f05a61b6c3b040478012184402280330b8200d4023800300ee0a4c32c4047808e002401980f3000a012c7418fb10059012e023861a806740640194035806a0002022c5250f5100d600480350c2213441e5804703be179c27e83a5031900ce3088047006a44548348618805f1964028401d80da04ba004c009008e185a004c009003a08bc01782d30e2900be004801d0bda13e200ec01d0012426400180350bd217ac0008077018e00bc38a870f0a0a025436d803305d6061c06e833c8067002401787150c2217a4282870f012a1b6c35680350bd601dc84c80030b8a012c5358b51011600b42b68b5b1f321efa017c0090bd213e2004c00900a2003400ed15520020f62004c035001600242f585e916761414308800b0bd600d400485e9009e17140198627087e0074026872b0e6200bc31a8744805f1fdc0588a6b005d0076019800b001218a43e982d305ee012c00e40338a0a002c2f58001006a00242f48047009a00cc387804b21260072019c63923ca01141ad8169006500263ad8dfd0c46373430880090f4a06a414840098c4610a43d4910b1e0a471c004404f8d5a1c3435681cb009613f42829005009e007630885eb006a448c028809f1e02159c2b4801d0c720d5439b409f8cc62d440978dd0809f13f401c85fe809700d4036404980960122023c0470c26146a023c615008e04a430a804709fa0f743874047800a011a022c0d90089011e01681dd006a429430a80bd09fa011c04f878b0e1e0b247478f0705a213e402283c700da49f40278a00808b01148438186813f185424c80351206429430a80bd005a027c84c8003006a01b45a890a507c615b47cc80b30175027e385806d009a027c09140bd8fb202f2023c047005a18e439986270c5204c41ae402f805e28c2023c047018503960258050808f011c28d40c38c2a011e30980470ffa054a023c03509fe184c02387d9148102f685e831e808f00b40ee804709fe02f452040bb95262afc0618aa8808f00d401684ff0fee37345a881dd017626840598a93157e2aa454482d508e6187c35d8f9918020a74115842508fe04a45518047067902ee30984fd09fe07ac31f85bc816713f427f8b5b16aa184c5a8861f0d762d04590812f01761a8c3449191115a2b5c3dd80b30991038e0028b6481772d545a08b3d053a2c8201ac035133a038c05d803509fe0fe2071c7290069030635588c080930f340284035806a03ac3874035809218941c58637006a1ffc166902b211a083c42b8ed9000a3f7a024d1d30cae0e2c747870b0da601243128637056e3762024c62501c6039407680490cae030436984f91fa1012631280ed23f6039407b9203035e0f2402484f9065103de63984fd03e103b60728625223603b437e8c730c4a480c1df869a81db)))) (q (q (ReplayFast.packedGroup 6 0x1acc09d403f89b600fa05fc0bf01a604420a7c5170201047e26d811e8297163c51d414988e6033a0a3c289007633520a1c5fd0155043605e854680ab04c402a810c827f03dc17e8f79022104f636980f50cad04e62d18534823f168c24840858b7a0212088c5c1010903e62e1808481ef121404240f589120212069c48b010903060c18084817f14c404240b98a66021204fc52b0109015e39e80c08033006402b407f805201fa009c093002502063b6883e80ef15ec040404f88e6175c0274001801e0002021c34d0105008603e841b04fd007e00180f6803b00a4066401581f22e0c0cc400f801e0014021400f879200240078039002a044418c4015800a005400e915306fa092c3789281004100761e48009001f007c00740158012007404986df22a60fb43ab878b0bee034c00a401d803a420c7b080bf09cd007600e809f017e01da04fc0cf0c4200241be813b001a0f8c27391a720e637443c2800f01ea021423980e2803b0024310837d001a02e41f184e7234e41cc3c2813b001e374407a801c80ef0a1401c40318062151a021c043013e033a021c077008603a63528116814b00340904043825a01dc1be813b0c3e19ec006801f00563e64021811f01d204e40524043803e045c1be813b001a3e64015804280ef01dc01c4107866a0ccc08340658be2021201dc03b00c9031601d80c4827700ec5a84139807629ea09bc03b0871014e01d8052826b00ec93e4133807649e2098c03b215d04be01d891a825b00ec580412b80762d22094c03b16b1049e01d8b5e824b00ec5b0412380762c82090c03b1519047e01d8a74823700ec56b4119807629ba08bc03b1499044e01d8b5a821f00ec5b8410d80762ec2085c03b1609042601d8b18820f00ec56240ff807626aa07cc03b137d03de01d8a0681d700ec52f40e9807628e206dc03b132d033601d8a00818700ec13d80b6817b149404240b1897a0212057c4411006474a055c5bb0109029e76c8084814b0cdc05740a38ece0ba434287be80db387c0424047808e01c200bc0170109006600c856c80af05fc8ff403b80ae19d405b806d00ae1fdc338803b014e18948e986cf04ee47f201dc03b00af01b400186790cea015c4ff409d851e0932032c6ad0d660192042c0c3000600a44fb4057800a000c183805680d70f3402040438c3e03a2015c00f0eb21d540068009015600aa019c00d016d003e007803300da003408380b6806700343aa800f0cd600aa007c00f0eaa0212007c00d0106010c0078033013a02f40518bb90ed201aa051c043001e00cc04e80bd01a6208c035409d8e5a02f41ab875516a2187c0668bb880d702c40358333001e00cc05e80a50eae1cfc395809d01b62e5a04ec0b100d6010c3aa8b51014a00347cc87570e7e1cac04e86a50666028c06dc2cb083618da051d24714bd02761998a331a7d00ce019806b8eb22b5a019c101006601ac3aa8b510e5618dc083841b013a187c5aa409d8a2a02c419980a50e7e237c3b48b5480671d545a880330cda2e22019c06b013a036c01980a50a2a02c4199875516a21d643ab873f0146237c8ac85070872442c71f824d0c963782051c0a50a0e10e4601403381b60294035809d0a2a02c419987550eae1cfc5a885070872456471f8c03014600ca06dc0a500d6027428a80430e5640e42088bfb19750276035851501620ccc021875516a200347cc872b083640e4208841f1a7e3e9c5b5406b8eae0034038400f801e1d5c86e91d50162010c3aa8b51014a00347cc87590e5619b404e86390c6e08bc22980f908361bc429d886f10ee21ec03580db15ca14345cb40db88623bb46ea85c70c8221ac574406b97222bac5ce806b175902765dc8baf15e62e645d3861f06660272007c75516a202943ab800f088e041c5cc8ba7175e10c439585c701ee11bc07f8e42801f1d5c3aa80a501b62ca45bc8b7d0b8e1bec0c0844709e6390c0078e3e81b71d5c0068071014a1d545a880ed1682171c06d40bd8e561cb460b877f0c8d02c60068a8c814b1d5c874406b8c3e01aa02bc74300522802020c07700a100be0418003005227ca010c111012a0f8c38782f50f0d007e00f8005005e00e484c822f00420c8c38a80b9231d00be00f8523005e04341be8005045e0084191819d0e2900864908094803f015c052802f020e06a4837801f0a4a1704292800d103a151c07581a7022e042200fc0570e2a029400491ab01721c3c36b86ad005e041c00f86390fee1cc414380b100822d44058810b0e9e285200fc00900ae1c54052801f235602e401781a9007242641e080bd0e6e18d401040bd881e0d1c1b74057814a041c0d4802f0222123c00680570226043c29285c1064202f408bc1a90a6e18a431b82910c71015e0188057014a0cbc0d98107005e029408881a9091e044c1e581770a8d044e0068107014a06a40178111091e043c29285c10fba03ac1e983bd0435043e0528009005e0444240870d0dae041c036810f16a1015e017805702231b7435e81b0814b041c0068519053602941e9402f820e1cac4b8802f0eaa01b45a887570012043e006804d00e2007407b80c2805f1cac0d4863712e2041c006802f01d70864075410d801a432a085ca1b145628545038703048a2882083c0390da23d843869083099e13e2080c00d010503e600180828133) (q (ReplayFast.packedGroup 6 0x4b409580a90022011c3b388a311ca0f6c0508081152a027c0b585c50109000600781130ece00bc000800b07920114023851500120924095400182a2000401d4013800a04d2000c15102420ac400781130ece00bc20d8f9900160004099876f106202440968045008e2c2416e401185860222005c0110016004c0358128802700a408b86ab003d002e00580050036011400e80150026010200ac01b008a008c00783f3026a00f4083801d00120104657862504a6111409d86390c6e00bc10891dd013a18c420d801508de310447288851a9e0362020c0e9019d00f60a8812080271894009400b8016006a00ec01d00730f3c090401d87a20d3400080c28037007406786a5003600e401dc041022d00e61e681168037007406786a50022006c08c4023802204a200ec01102521894007800921d200740018637010e12b4017841b015e013401d8039004500ee004800f01ee04f405c8142807301542288ee6804701540338e42803700441e680b680231a9c01c81270036004401e86a7024a028c08786010d42033c37d8023007604dc03b40238d4e028c08786a1019e1bec15081090046014a01ec00b003500e6024801b8d52045a008c6fb00220f441e780c280231aa400881168027027c09f401180220f3409040118072004c00880d880270d34085401187920d3435080cf0df6010c0098517000a037406380ff026a01847d380ef0276106c00840138c4a03dc00986570d3e0a7c00d8185017202ac08a80690a91006e05f81110172006a01cc34d01ca001a01ac73d0056001c0078039019e1c14096803510861dbc3508128806b019401a806c807301940584035846e1e22019c82d00f5001e0068121000e18040078507006604042788039020a003401a83ab0eda028c39e808f198e22ec445803d0e1219b4356813b0eaa188c32f86611006195c0678f8100be01742398e571bee0a34075405f820a200c05e80ab0e3e151201ec0a3001a00d4003876d02021cf446388391eae219c01c8105006600140388583012e173440780bd0b8a174c2e7812f023602ac053846f02d6100c7c19187056a0f5c03f4039801a048401a800d1f32028c00386010ee200cc00781370072033c07180830eda231c41c88c110e62314433814b0b1e107c2e6880f0d6a3dc445c84a51b7a32ec0dd809b0b8a03c423784710bc2144c44880f91efa05ac92c805e80730034071800d1f32001c019803507561db4312838b0106032420f80b306f5001e007800d016e001c01c80ed001a038c1e88017001a00d406780a3007a04ec039805d8c461db446280c910ce18ec20d84ef016900f600b8473001a00d43b680a30d5e35244578f57118a036c38b803c800f00e4006804d022e02940678017006a0a34051800d1eae001c45783d500ba1a34071405d8d5a1abc06b8786807303b4006803900a2189400b802d000a00d41d584d3022e3e9c02e856d02820b043e2811c80bb003401592091d92026409c403981da00d41d582b10c4a005c1c58fa706f602b404985ed0dce053201ac00d0072005c0268033006a00e409680a3001a03041e5807311a621dc43487eb0202011408b807101fe01741bf846f00de02f40a98075022101be0418133111d00e601c80ff079604b201cc005018200d4051803900e600cc08b88d310d201bc0914073801a032a01cc00d0242046c006804d0202022c046800d0182028c01a873d11a6222c01c812d008a00b400780e1058202dc03887c50a3a01cc04a813b07da03443c5816b19c9038601a873d0146234c43b80e0811700d439e80a311a621dc080808b01c3053c060812d008a055a045c0a3007200d4060812d008a00b439e8101118a22bc16087c50115023601a873d01462314457808d0bda03843c2808b0201038600680c1014600d439e88d30fd61cb401585470c2e03840e48117033e017407140d187da034408e8301023e074c06740d187da1e2c06885c50546055406740738eaa11542ed809507da1e1a037c06f02920dfa01ac12d0ed6005c006804d079603fc0608117020201743b58017079603040078073025213c401a4033801e00ca0a9c0e10219040600680e281830f2409640a3801e00340a9407b822244540424057801601161e581010012001408d815b069a0414099815b06660404007834d020a045c06e8767008a038c02b8ed506a6084452040458202003c0ad834d01ba1d3407f804d022e0144082808306661cf402285170b96028c067838b21fe084403d40a38d4a028a022c15b02020d3404f8159010e0114060811082b303dc08880c1010d0406080815902b5008639e88c11daa0d4c10880208203001408b810102b60d3406e815b0236057e354873d069a0c1476a8105066604cc1a982111b9a0576336813a8203046c08b815b066603fc08281010d52134c0ae876b029e43fc365415d869a1aa40268105020203bc39e809f00ca01b4055816b08de057407180b1019e1da446388c111523b546a48353213604ea0aec05d052a0dfa0adc3c7024104163d2802d03ae109407e8659020a01420acc34d016d055e0178b090999035e3aa813a80df23141c5886704220dfc03780d682a702dc085c6a701c5042608586a70211007e00f80e28297107c0a5408b8d5a176c08e813b0116033a0a8c003003904e609c873681a7) (ReplayFast.packedGroup 4 0x46a005c4ed01e5000e05e8032800300040948005001e002c001803d005e0d34099800d0022044c3b38117023601e40af80468023045c39e800502360ccc008804b0f9e21dc76a8353042201f4010841b0256487400b4011800e1dac07b868b02b90036006876d0181003601e800502360d340078133005e1cf4001800b0ede234c4218877001a0f24008853f08363e9a006c113079204b40a392368007000c0678013001a002c0078133005e005402b8046802b033c3b48078802700347cc800b0ed2003c46988770ede20c40908133005e04b419a8563000a084408d80110a7e34fc20d8667027500460068121005e145428b8035008d000e0678769001e002c017873b022603fc3588003024203ec47280110026003c3b4813300160f240228079008d000e001867701990046077873b11a621dc8a58f910e3a04ec29f841b1bf9003e00283cb0016000401c812d002204d439e81290236044c3a6800f01a6452a008c03900021b5400883d1022d00460058039020e04b4015802d0022033c15883b502b9004639e876d118a202c46388a9000e0f4408b8029028a333c06a828d019a05ac1ea813b1b9a021c10882c500b2039c0ed85d8801f1d343b688c7229620e435686b1246e009c06740018012031400581511f3200bc00781130002))) (q (ReplayFast.packedGroup 3 0x4142838137001e0044086400f801a00141e48001020603f4007842500c6004c1c58002802704dc28380070ee2000408280118262019c46b8e4a801f000407e83fb01be0012006c0490009001e0028001001a15d4003810e801b125c0038112800b0544002400b806e00b2002c0050022048a002c1210e7a045c0008105008e125c355800702260014004800a800b045c00980ff092e001c08986ab02421cf40008105008e0f2c0968005001a003a009c129092e001c08987670d560484000818f004a202c433805b019a006427780bb083615cc2a24011800211d4028400f800200b4260804c8017002c095400d8586) (q (ReplayFast.packedGroup 2 0xc312800f00120064016856d0442050414f869f007e03d4086850b03560b6424e91fb07ca186a001c0010016033c0028007001e00241e48001020a011c0948123009e02f400880190006151a008c001000e003c0048129020a011c0678123009e02f4018400f800a0f34016800500d6001c3b8800d0002) (ReplayFast.packedGroup 0 0x283cd000a0f440068001000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36065 : (runProg 6 (evenMask 217) (s36065,get4 s36065 0) p36065).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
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
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6217 := (m.poolC false [10, 43] [57] 0 0 (by decide))
  have Z6265 := (m.poolC false [12, 34] [57] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6277 := (m.poolC false [12, 43] [57] 0 0 (by decide))
  have Z6279 := (m.poolC false [12, 43] [60] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6327 := (m.poolC false [15, 36] [60] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 36] [57] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 36] [60] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6427 := (m.poolC false [18, 36] [60] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6511 := (m.poolC false [23, 36] [60] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6579 := (m.poolC false [30, 36] [60] 0 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6669 := (m.poolC false [36, 54] [57] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h32 h36 h46 h52 h64 h66 h69 h79 h94 h96 h100 h108 h114 h116
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u50 := (R u114 Z2560 114)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u124 := (R (R (R (R (R Z3123 u92 92) u108 108) u116 116) u122 122) u128 128)
  have good : Claims4 f s36065 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3495,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z845 65),(R (R (R Z5125 u32 32) u96 96) u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u1 Z1672 1),Z6669,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2454,Z7699,Z2454,Z2454⟩⟩,⟨⟨(R u7 Z314 7),Z3722,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1018 u92 92) u116 116),(R (R Z5343 u32 32) u96 96),(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,⟨Z1902,Z6887,Z1902,Z1902⟩,Z2726⟩,⟨⟨Z476,(R (R Z4263 u32 32) u96 96),Z476,Z476⟩,⟨(R u71 Z1174 71),(R (R (R Z5519 u32 32) u96 96) u124 124),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2071,(R Z7124 u108 108),Z2071,Z2071⟩,(R u52 Z2885 52)⟩,⟨⟨Z632,Z4904,Z632,Z632⟩,⟨Z1387,(R Z5772 u124 124),Z1387,Z1387⟩,⟨Z2246,Z7428,Z2246,Z2246⟩,Z3255⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3545,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u114 Z897 114),(R Z5176 u124 124),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨Z1743,Z6749,Z1743,Z1743⟩,⟨(R u57 Z2521 57),Z7775,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u7 Z339 7),Z3762,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1058,Z5383,Z1058,Z1058⟩,⟨(R Z1948 u46 46),Z6927,(R Z1948 u46 46),(R Z1948 u46 46)⟩,(R u62 Z2774 62)⟩,⟨⟨Z522,Z4645,Z522,Z522⟩,⟨Z1224,(R (R (R Z5606 u32 32) u96 96) u124 124),Z1224,Z1224⟩,⟨(R u57 Z2100 57),Z7185,(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R u57 Z2943 57)⟩,⟨⟨Z679,(R (R Z4982 u32 32) u96 96),Z679,Z679⟩,⟨(R u28 Z1414 28),Z5831,(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R u36 Z2262 36),(R Z7485 u108 108),(R u36 Z2262 36),(R u36 Z2262 36)⟩,Z3341⟩⟩,⟨⟨⟨Z141,Z3595,Z141,Z141⟩,⟨Z958,Z5218,Z958,Z958⟩,⟨(R Z1815 u100 100),Z6812,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u52 Z2617 52),Z7824,(R u52 Z2617 52),(R u52 Z2617 52)⟩⟩,⟨⟨Z386,Z3833,Z386,Z386⟩,⟨Z1092,(R (R Z5418 u32 32) u96 96),Z1092,Z1092⟩,⟨(R u7 Z1990 7),Z7003,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z2842⟩,⟨⟨(R u28 Z554 28),(R Z4797 u124 124),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u121 Z1274 121),(R (R (R Z5630 u32 32) u96 96) u124 124),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2162 u46 46),(R Z7279 u108 108),(R Z2162 u46 46),(R Z2162 u46 46)⟩,(R u57 Z3019 57)⟩,⟨⟨(R u7 Z720 7),Z5057,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1485,Z6007,Z1485,Z1485⟩,⟨(R (R Z2346 u110 110) u125 125),Z7572,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3390⟩⟩,⟨⟨⟨Z269,Z3668,Z269,Z269⟩,⟨(R u52 (R u28 Z979 28) 52),(R Z5290 u124 124),(R u52 (R u28 Z979 28) 52),(R u52 (R u28 Z979 28) 52)⟩,⟨(R u52 (R u36 Z1832 36) 52),Z6858,(R u52 (R u36 Z1832 36) 52),(R u52 (R u36 Z1832 36) 52)⟩,(R Z2661 u116 116)⟩,⟨⟨Z440,Z3880,Z440,Z440⟩,⟨(R u7 Z1137 7),Z5468,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2023 71),(R Z7049 u108 108),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z2862⟩,⟨⟨(R Z593 u92 92),Z4860,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R u28 Z1343 28),(R Z5723 u124 124),(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨Z2214,(R Z7366 u108 108),Z2214,Z2214⟩,(R Z3069 u124 124)⟩,⟨⟨Z802,Z5091,Z802,Z802⟩,⟨(R Z1574 u32 32),Z6329,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2427,(R Z7623 u108 108),Z2427,Z2427⟩,Z3449⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3503,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z853 65),Z5148,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1692 65),Z6705,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2472,(R Z7708 u108 108),Z2472,Z2472⟩⟩,⟨⟨(R u71 Z319 71),Z3738,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1023,(R (R Z5348 u32 32) u96 96),Z1023,Z1023⟩,⟨Z1911,Z6892,Z1911,Z1911⟩,Z2740⟩,⟨⟨(R Z487 u66 66),(R (R Z4370 u32 32) u96 96),(R Z487 u66 66),(R Z487 u66 66)⟩,⟨Z1195,Z5550,Z1195,Z1195⟩,⟨(R Z2078 u100 100),(R Z7148 u108 108),(R Z2078 u100 100),(R Z2078 u100 100)⟩,(R Z2902 u64 64)⟩,⟨⟨(R (R Z649 u69 69) u79 79),Z4917,(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨(R Z1391 u92 92),(R Z5786 u124 124),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u36 Z2250 36),Z7455,(R u36 Z2250 36),(R u36 Z2250 36)⟩,(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3550,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u114 Z908 114),Z5186,(R u114 Z908 114),(R u114 Z908 114)⟩,⟨(R (R Z1760 u66 66) u100 100),Z6773,(R (R Z1760 u66 66) u100 100),(R (R Z1760 u66 66) u100 100)⟩,⟨(R u121 (R u114 Z2542 114) 121),(R Z7783 u108 108),(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩⟩,⟨⟨(R u7 Z343 7),Z3801,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1072 u69 69),(R Z5395 u124 124),(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨Z1954,Z6941,Z1954,Z1954⟩,(R u62 Z2787 62)⟩,⟨⟨(R Z540 u79 79),Z4746,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1231,(R (R Z5610 u32 32) u96 96),Z1231,Z1231⟩,⟨(R u121 Z2119 121),Z7209,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u57 Z2948 57)⟩,⟨⟨(R u94 Z686 94),(R (R Z4988 u32 32) u96 96),(R u94 Z686 94),(R u94 Z686 94)⟩,⟨(R (R u28 Z1420 28) u32 32),(R Z5837 u124 124),(R (R u28 Z1420 28) u32 32),(R (R u28 Z1420 28) u32 32)⟩,⟨Z2310,(R Z7508 u108 108),Z2310,Z2310⟩,Z3355⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3609,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨Z967,(R (R Z5242 u32 32) u96 96),Z967,Z967⟩,⟨(R u36 Z1820 36),Z6830,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u52 Z2623 52),(R Z7839 u108 108),(R u52 Z2623 52),(R u52 Z2623 52)⟩⟩,⟨⟨(R u1 Z398 1),Z3841,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1103,(R (R Z5433 u32 32) u96 96),Z1103,Z1103⟩,⟨(R u7 Z1996 7),(R Z7012 u108 108),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z2849⟩,⟨⟨(R u28 Z558 28),Z4822,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u121 Z1280 121),(R (R (R Z5636 u32 32) u96 96) u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2186 u108 108) u122 122),Z7301,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,(R u57 Z3029 57)⟩,⟨⟨Z758,Z5066,Z758,Z758⟩,⟨(R u126 (R u94 Z1535 94) 126),Z6057,(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨Z2403,Z7599,Z2403,Z2403⟩,Z3418⟩⟩,⟨⟨⟨Z289,Z3677,Z289,Z289⟩,⟨(R u52 Z983 52),Z5306,(R u52 Z983 52),(R u52 Z983 52)⟩,⟨(R u36 Z1836 36),(R Z6865 u108 108),(R u36 Z1836 36),(R u36 Z1836 36)⟩,Z2665⟩,⟨⟨Z453,Z3885,Z453,Z453⟩,⟨(R u7 Z1145 7),(R Z5486 u124 124),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u36 Z2035 36),(R Z7064 u108 108),(R u36 Z2035 36),(R u36 Z2035 36)⟩,Z2866⟩,⟨⟨(R (R Z598 u92 92) u108 108),Z4868,(R (R Z598 u92 92) u108 108),(R (R Z598 u92 92) u108 108)⟩,⟨(R u28 Z1349 28),(R Z5745 u124 124),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2233,(R Z7379 u108 108),Z2233,Z2233⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨(R (R Z808 u79 79) u96 96),(R (R Z5102 u32 32) u96 96),(R (R Z808 u79 79) u96 96),(R (R Z808 u79 79) u96 96)⟩,⟨Z1590,Z6425,Z1590,Z1590⟩,⟨Z2432,Z7654,Z2432,Z2432⟩,Z3455⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3519,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z864,Z5158,Z864,Z864⟩,⟨(R u65 Z1700 65),Z6725,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2480 u46 46) u64 64),Z7718,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩⟩,⟨⟨(R u71 Z329 71),Z3752,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1044,Z5369,Z1044,Z1044⟩,⟨(R Z1921 u69 69),Z6896,(R Z1921 u69 69),(R Z1921 u69 69)⟩,Z2757⟩,⟨⟨(R Z492 u66 66),(R (R Z4442 u32 32) u96 96),(R Z492 u66 66),(R Z492 u66 66)⟩,⟨Z1205,Z5565,Z1205,Z1205⟩,⟨(R Z2082 u100 100),(R Z7159 u108 108),(R Z2082 u100 100),(R Z2082 u100 100)⟩,(R (R Z2927 u116 116) u118 118)⟩,⟨⟨Z653,(R (R Z4939 u32 32) u96 96),Z653,Z653⟩,⟨(R u28 Z1397 28),(R Z5800 u124 124),(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2254,(R Z7464 u108 108),Z2254,Z2254⟩,Z3318⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3570,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z941,(R Z5192 u124 124),Z941,Z941⟩,⟨(R u36 Z1773 36),Z6793,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u121 Z2550 121),Z7790,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u71 Z363 71),Z3821,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1076,Z5408,Z1076,Z1076⟩,⟨(R (R Z1974 u110 110) u118 118),Z6965,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,Z2827⟩,⟨⟨(R Z545 u79 79),Z4759,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1235,(R (R (R Z5615 u32 32) u96 96) u124 124),Z1235,Z1235⟩,⟨(R u121 Z2126 121),(R Z7234 u108 108),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u94 Z695 94),Z5016,(R u94 Z695 94),(R u94 Z695 94)⟩,⟨(R Z1469 u30 30),(R Z5852 u124 124),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2319 u46 46),Z7540,(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3375⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3620,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z971,Z5258,Z971,Z971⟩,⟨(R u52 (R u36 Z1824 36) 52),Z6834,(R u52 (R u36 Z1824 36) 52),(R u52 (R u36 Z1824 36) 52)⟩,Z2651⟩,⟨⟨(R u65 Z421 65),Z3868,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u94 Z1113 94),(R (R Z5438 u32 32) u96 96),(R u94 Z1113 94),(R u94 Z1113 94)⟩,⟨(R u71 Z2010 71),(R Z7023 u108 108),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z2853⟩,⟨⟨(R u28 Z563 28),(R (R Z4830 u32 32) u96 96),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u28 Z1302 28),(R (R (R Z5645 u32 32) u96 96) u124 124),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2193,(R Z7316 u108 108),Z2193,Z2193⟩,(R u57 Z3033 57)⟩,⟨⟨Z773,Z5074,Z773,Z773⟩,⟨(R u126 (R u94 Z1546 94) 126),(R Z6217 u108 108),(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,⟨Z2407,Z7612,Z2407,Z2407⟩,Z3427⟩⟩,⟨⟨⟨(R Z297 u69 69),Z3708,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u52 (R u28 Z988 28) 52),(R Z5312 u124 124),(R u52 (R u28 Z988 28) 52),(R u52 (R u28 Z988 28) 52)⟩,⟨Z1874,Z6871,Z1874,Z1874⟩,(R u52 (R u36 Z2674 36) 52)⟩,⟨⟨Z460,Z4010,Z460,Z460⟩,⟨(R u71 Z1158 71),(R Z5504 u124 124),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2044,(R Z7078 u108 108),Z2044,Z2044⟩,Z2873⟩,⟨⟨Z609,Z4876,Z609,Z609⟩,⟨Z1355,(R Z5752 u124 124),Z1355,Z1355⟩,⟨(R Z2237 u108 108),Z7387,(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3211⟩,⟨⟨(R u1 Z817 1),(R (R Z5116 u32 32) u96 96),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1600 u79 79) u96 96),Z6471,(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨Z2439,Z7667,Z2439,Z2439⟩,Z3470⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3525,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z887 u50 50),Z5168,(R Z887 u50 50),(R Z887 u50 50)⟩,⟨Z1706,Z6733,Z1706,Z1706⟩,⟨(R (R Z2504 u110 110) u128 128),(R Z7723 u108 108),(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩⟩,⟨⟨(R u7 Z335 7),Z3757,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1049,Z5377,Z1049,Z1049⟩,⟨Z1928,Z6911,Z1928,Z1928⟩,(R (R Z2766 u118 118) u125 125)⟩,⟨⟨Z515,(R (R Z4458 u32 32) u96 96),Z515,Z515⟩,⟨Z1212,(R Z5584 u124 124),Z1212,Z1212⟩,⟨(R u57 Z2091 57),(R Z7169 u108 108),(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R u57 Z2938 57)⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z4953 u32 32) u96 96),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u28 Z1404 28),(R Z5814 u124 124),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨Z2258,(R Z7475 u108 108),Z2258,Z2258⟩,Z3325⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3589,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z948,(R Z5206 u124 124),Z948,Z948⟩,⟨Z1805,Z6807,Z1805,Z1805⟩,⟨(R (R (R (R u114 Z2608 114) u116 116) u118 118) u122 122),(R Z7799 u108 108),(R (R (R (R u114 Z2608 114) u116 116) u118 118) u122 122),(R (R (R (R u114 Z2608 114) u116 116) u118 118) u122 122)⟩⟩,⟨⟨(R u71 Z367 71),Z3825,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1082,(R Z5413 u124 124),Z1082,Z1082⟩,⟨(R u7 Z1981 7),Z6985,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z2834⟩,⟨⟨(R u28 Z549 28),Z4785,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u121 Z1265 121),(R (R Z5620 u32 32) u96 96),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2151,(R Z7261 u108 108),Z2151,Z2151⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R u7 Z713 7),(R Z5049 u124 124),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u94 Z1476 94),(R Z5869 u124 124),(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨Z2336,(R Z7553 u108 108),Z2336,Z2336⟩,Z3384⟩⟩,⟨⟨⟨Z247,Z3647,Z247,Z247⟩,⟨(R u28 Z975 28),Z5273,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u52 (R u36 Z1828 36) 52),(R Z6852 u108 108),(R u52 (R u36 Z1828 36) 52),(R u52 (R u36 Z1828 36) 52)⟩,Z2657⟩,⟨⟨(R u65 Z428 65),Z3876,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1125 u118 118),(R (R Z5442 u32 32) u96 96),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u71 Z2018 71),(R Z7031 u108 108),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z2857⟩,⟨⟨Z573,(R (R Z4835 u32 32) u96 96),Z573,Z573⟩,⟨Z1322,(R (R (R Z5650 u32 32) u96 96) u124 124),Z1322,Z1322⟩,⟨Z2207,(R Z7339 u108 108),Z2207,Z2207⟩,(R u121 Z3057 121)⟩,⟨⟨(R Z783 u32 32),(R Z5086 u124 124),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1565,(R Z6277 u108 108),Z1565,Z1565⟩,⟨Z2415,Z7618,Z2415,Z2415⟩,Z3443⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3715,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z999,Z5330,Z999,Z999⟩,⟨Z1897,(R Z6878 u108 108),Z1897,Z1897⟩,(R u52 (R u36 Z2686 36) 52)⟩,⟨⟨Z467,(R (R Z4138 u32 32) u96 96),Z467,Z467⟩,⟨(R u71 Z1167 71),(R (R Z5514 u32 32) u96 96),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2058,(R Z7103 u108 108),Z2058,Z2058⟩,Z2877⟩,⟨⟨Z621,Z4888,Z621,Z621⟩,⟨Z1379,(R Z5759 u124 124),Z1379,Z1379⟩,⟨Z2241,Z7405,Z2241,Z2241⟩,(R Z3233 u64 64)⟩,⟨⟨(R u1 Z828 1),(R (R Z5120 u32 32) u96 96),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R Z1605 u79 79),Z6579,(R Z1605 u79 79),(R Z1605 u79 79)⟩,⟨(R Z2450 u79 79),(R Z7674 u108 108),(R Z2450 u79 79),(R Z2450 u79 79)⟩,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3498,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z847 65),(R (R Z5126 u32 32) u96 96),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u1 Z1675 1),(R Z6675 u108 108),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2459,(R Z7701 u108 108),Z2459,Z2459⟩⟩,⟨⟨(R u7 Z315 7),Z3733,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1020 u92 92) u116 116),(R (R Z5344 u32 32) u96 96),(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,⟨Z1903,Z6888,Z1903,Z1903⟩,Z2729⟩,⟨⟨Z479,Z4274,Z479,Z479⟩,⟨(R u71 Z1175 71),(R (R Z5520 u32 32) u96 96),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2072,Z7139,Z2072,Z2072⟩,Z2888⟩,⟨⟨Z644,Z4906,Z644,Z644⟩,⟨(R Z1388 u92 92),Z5773,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u36 Z2247 36),(R Z7430 u108 108),(R u36 Z2247 36),(R u36 Z2247 36)⟩,Z3257⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3546,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u114 Z899 114),Z5183,(R u114 Z899 114),(R u114 Z899 114)⟩,⟨(R u114 Z1744 114),Z6758,(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨(R u121 (R u114 Z2535 114) 121),Z7776,(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩⟩,⟨⟨(R u7 Z340 7),Z3763,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1064,(R Z5388 u124 124),Z1064,Z1064⟩,⟨(R Z1949 u46 46),(R Z6928 u108 108),(R Z1949 u46 46),(R Z1949 u46 46)⟩,(R u62 Z2780 62)⟩,⟨⟨Z523,Z4733,Z523,Z523⟩,⟨Z1227,(R (R Z5607 u32 32) u96 96),Z1227,Z1227⟩,⟨(R u121 Z2112 121),Z7196,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u57 Z2944 57)⟩,⟨⟨Z680,(R (R Z4984 u32 32) u96 96),Z680,Z680⟩,⟨(R (R u28 Z1415 28) u32 32),(R Z5833 u124 124),(R (R u28 Z1415 28) u32 32),(R (R u28 Z1415 28) u32 32)⟩,⟨Z2295,Z7490,Z2295,Z2295⟩,Z3351⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3596,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z961,(R (R Z5236 u32 32) u96 96),Z961,Z961⟩,⟨(R Z1816 u100 100),Z6813,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R u52 Z2619 52),(R Z7827 u108 108),(R u52 Z2619 52),(R u52 Z2619 52)⟩⟩,⟨⟨Z387,Z3837,Z387,Z387⟩,⟨(R Z1098 u30 30),Z5427,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u7 Z1992 7),(R Z7005 u108 108),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z2843⟩,⟨⟨Z555,(R (R Z4800 u32 32) u96 96),Z555,Z555⟩,⟨(R u121 Z1276 121),(R (R Z5631 u32 32) u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2171,(R Z7283 u108 108),Z2171,Z2171⟩,(R u57 Z3020 57)⟩,⟨⟨(R u7 Z722 7),Z5058,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1487,Z6029,Z1487,Z1487⟩,⟨(R Z2347 u125 125),Z7582,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3412⟩⟩,⟨⟨⟨Z270,Z3670,Z270,Z270⟩,⟨(R u52 Z980 52),Z5293,(R u52 Z980 52),(R u52 Z980 52)⟩,⟨(R u36 Z1833 36),(R Z6859 u108 108),(R u36 Z1833 36),(R u36 Z1833 36)⟩,(R Z2662 u116 116)⟩,⟨⟨Z441,Z3881,Z441,Z441⟩,⟨(R u7 Z1139 7),(R Z5471 u124 124),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2030,Z7055,Z2030,Z2030⟩,Z2863⟩,⟨⟨(R (R Z595 u92 92) u108 108),Z4861,(R (R Z595 u92 92) u108 108),(R (R Z595 u92 92) u108 108)⟩,⟨(R u28 Z1344 28),Z5728,(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨Z2226,Z7367,Z2226,Z2226⟩,(R u52 (R u28 Z3080 28) 52)⟩,⟨⟨(R (R Z805 u79 79) u96 96),Z5095,(R (R Z805 u79 79) u96 96),(R (R Z805 u79 79) u96 96)⟩,⟨(R Z1577 u32 32),(R Z6333 u108 108),(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨Z2428,(R Z7627 u108 108),Z2428,Z2428⟩,Z3451⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3505,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z854 65),Z5150,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1694 65),Z6713,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2475 u46 46) u64 64),Z7712,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩⟩,⟨⟨(R u71 Z321 71),Z3739,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1025,(R (R Z5349 u32 32) u96 96),Z1025,Z1025⟩,⟨Z1914,Z6893,Z1914,Z1914⟩,Z2741⟩,⟨⟨(R Z488 u66 66),(R (R Z4429 u32 32) u96 96),(R Z488 u66 66),(R Z488 u66 66)⟩,⟨Z1198,(R Z5557 u124 124),Z1198,Z1198⟩,⟨(R Z2079 u100 100),Z7152,(R Z2079 u100 100),(R Z2079 u100 100)⟩,Z2914⟩,⟨⟨(R Z650 u69 69),(R Z4919 u124 124),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R Z1392 u92 92),(R Z5788 u124 124),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u36 Z2251 36),(R Z7457 u108 108),(R u36 Z2251 36),(R u36 Z2251 36)⟩,(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3563,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z911 u66 66),(R Z5188 u124 124),(R Z911 u66 66),(R Z911 u66 66)⟩,⟨Z1765,(R Z6775 u108 108),Z1765,Z1765⟩,⟨(R u121 Z2544 121),Z7784,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u7 Z344 7),Z3803,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1073 u69 69),Z5396,(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨Z1957,(R Z6942 u108 108),Z1957,Z1957⟩,(R u62 Z2792 62)⟩,⟨⟨(R Z541 u79 79),Z4748,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R Z1232 u96 96),(R (R Z5612 u32 32) u96 96),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u121 Z2121 121),(R Z7211 u108 108),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u121 Z2955 121)⟩,⟨⟨Z689,(R (R (R Z4989 u32 32) u96 96) u124 124),Z689,Z689⟩,⟨Z1447,(R Z5845 u124 124),Z1447,Z1447⟩,⟨Z2313,(R Z7518 u108 108),Z2313,Z2313⟩,Z3357⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u100 100),Z3610,(R (R Z189 u66 66) u100 100),(R (R Z189 u66 66) u100 100)⟩,⟨Z968,(R (R Z5243 u32 32) u96 96),Z968,Z968⟩,⟨(R u52 (R u36 Z1821 36) 52),Z6831,(R u52 (R u36 Z1821 36) 52),(R u52 (R u36 Z1821 36) 52)⟩,⟨Z2629,(R Z7843 u108 108),Z2629,Z2629⟩⟩,⟨⟨(R u1 Z405 1),Z3854,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u94 Z1104 94),(R (R Z5434 u32 32) u96 96),(R u94 Z1104 94),(R u94 Z1104 94)⟩,⟨(R u7 Z1997 7),Z7016,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z2850⟩,⟨⟨(R u28 Z560 28),(R (R Z4827 u32 32) u96 96),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨Z1282,(R (R Z5637 u32 32) u96 96),Z1282,Z1282⟩,⟨(R (R Z2187 u110 110) u122 122),Z7302,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,(R u57 Z3030 57)⟩,⟨⟨Z759,Z5068,Z759,Z759⟩,⟨(R u126 (R u94 Z1536 94) 126),Z6077,(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,⟨Z2404,Z7605,Z2404,Z2404⟩,Z3422⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z3682,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R u52 (R u28 Z985 28) 52),(R Z5308 u124 124),(R u52 (R u28 Z985 28) 52),(R u52 (R u28 Z985 28) 52)⟩,⟨(R u52 (R u36 Z1837 36) 52),Z6866,(R u52 (R u36 Z1837 36) 52),(R u52 (R u36 Z1837 36) 52)⟩,(R u52 Z2671 52)⟩,⟨⟨Z456,Z3886,Z456,Z456⟩,⟨(R u7 Z1146 7),(R Z5492 u124 124),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2038,Z7069,Z2038,Z2038⟩,Z2868⟩,⟨⟨Z599,Z4869,Z599,Z599⟩,⟨(R u28 Z1350 28),(R Z5748 u124 124),(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨Z2234,Z7383,Z2234,Z2234⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨(R (R Z809 u79 79) u96 96),Z5107,(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨Z1592,Z6427,Z1592,Z1592⟩,⟨Z2433,(R Z7656 u108 108),Z2433,Z2433⟩,Z3456⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3521,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z866,Z5160,Z866,Z866⟩,⟨(R u65 Z1701 65),(R Z6727 u108 108),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2489,(R Z7719 u108 108),Z2489,Z2489⟩⟩,⟨⟨(R u71 Z332 71),Z3753,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1046,(R Z5371 u124 124),Z1046,Z1046⟩,⟨(R Z1922 u69 69),(R Z6897 u108 108),(R Z1922 u69 69),(R Z1922 u69 69)⟩,Z2758⟩,⟨⟨Z493,(R (R Z4450 u32 32) u96 96),Z493,Z493⟩,⟨(R Z1206 u32 32),(R Z5570 u124 124),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2083,Z7162,Z2083,Z2083⟩,(R (R Z2928 u118 118) u128 128)⟩,⟨⟨Z654,Z4944,Z654,Z654⟩,⟨(R u28 Z1398 28),(R Z5809 u124 124),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2255,Z7468,Z2255,Z2255⟩,Z3319⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3581,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z942,(R (R Z5195 u32 32) u96 96),Z942,Z942⟩,⟨Z1777,Z6795,Z1777,Z1777⟩,⟨(R u121 Z2551 121),(R Z7791 u108 108),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u71 Z364 71),Z3822,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1077,Z5409,Z1077,Z1077⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z6967 u108 108),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,Z2830⟩,⟨⟨Z546,Z4763,Z546,Z546⟩,⟨(R u57 Z1239 57),(R (R Z5616 u32 32) u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2128 121),Z7242,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u121 Z2962 121)⟩,⟨⟨(R Z700 u110 110),(R Z5019 u124 124),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R Z1470 u30 30),(R Z5864 u124 124),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2320 u46 46),Z7546,(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3376⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3627,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u28 Z972 28),(R Z5266 u124 124),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u36 Z1825 36),(R Z6835 u108 108),(R u36 Z1825 36),(R u36 Z1825 36)⟩,Z2652⟩,⟨⟨(R u65 Z422 65),Z3873,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1114,(R (R Z5439 u32 32) u96 96),Z1114,Z1114⟩,⟨(R u71 Z2012 71),Z7024,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z2854⟩,⟨⟨Z564,(R (R Z4831 u32 32) u96 96),Z564,Z564⟩,⟨(R Z1313 u30 30),(R (R Z5646 u32 32) u96 96),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2194,Z7326,Z2194,Z2194⟩,(R u57 Z3034 57)⟩,⟨⟨(R Z779 u32 32),(R (R Z5075 u32 32) u96 96),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R (R u94 Z1547 94) u96 96),Z6265,(R (R u94 Z1547 94) u96 96),(R (R u94 Z1547 94) u96 96)⟩,⟨Z2408,Z7613,Z2408,Z2408⟩,Z3428⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3710,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u52 Z989 52),(R (R Z5314 u32 32) u96 96),(R u52 Z989 52),(R u52 Z989 52)⟩,⟨Z1879,Z6873,Z1879,Z1879⟩,(R u52 (R u36 Z2676 36) 52)⟩,⟨⟨Z461,Z4058,Z461,Z461⟩,⟨(R u71 Z1161 71),(R Z5506 u124 124),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u36 Z2047 36),Z7089,(R u36 Z2047 36),(R u36 Z2047 36)⟩,Z2874⟩,⟨⟨Z611,Z4879,Z611,Z611⟩,⟨Z1358,Z5753,Z1358,Z1358⟩,⟨(R Z2238 u108 108),(R Z7388 u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3228⟩,⟨⟨(R u1 Z823 1),(R (R Z5117 u32 32) u96 96),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1602 u79 79) u96 96),Z6509,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨Z2441,(R Z7669 u108 108),Z2441,Z2441⟩,Z3471⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z3527,(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨(R Z888 u50 50),(R Z5170 u124 124),(R Z888 u50 50),(R Z888 u50 50)⟩,⟨Z1712,Z6742,Z1712,Z1712⟩,⟨(R (R (R Z2506 u108 108) u110 110) u128 128),(R Z7727 u108 108),(R (R (R Z2506 u108 108) u110 110) u128 128),(R (R (R Z2506 u108 108) u110 110) u128 128)⟩⟩,⟨⟨(R u7 Z336 7),Z3758,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1053,(R Z5380 u124 124),Z1053,Z1053⟩,⟨Z1934,(R Z6913 u108 108),Z1934,Z1934⟩,(R (R Z2767 u118 118) u125 125)⟩,⟨⟨Z517,(R (R (R Z4461 u32 32) u96 96) u124 124),Z517,Z517⟩,⟨Z1215,(R Z5586 u124 124),Z1215,Z1215⟩,⟨(R u57 Z2093 57),Z7179,(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R u57 Z2939 57)⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z4966 u32 32) u96 96),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u28 Z1408 28),(R Z5816 u124 124),(R u28 Z1408 28),(R u28 Z1408 28)⟩,⟨(R u36 Z2259 36),Z7476,(R u36 Z2259 36),(R u36 Z2259 36)⟩,Z3326⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3591,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z950,(R (R Z5209 u32 32) u96 96),Z950,Z950⟩,⟨Z1808,Z6809,Z1808,Z1808⟩,⟨(R (R (R u114 Z2611 114) u118 118) u122 122),(R Z7808 u108 108),(R (R (R u114 Z2611 114) u118 118) u122 122),(R (R (R u114 Z2611 114) u118 118) u122 122)⟩⟩,⟨⟨(R u71 Z368 71),Z3827,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1083,Z5414,Z1083,Z1083⟩,⟨(R u7 Z1984 7),Z6986,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z2836⟩,⟨⟨Z551,(R (R Z4786 u32 32) u96 96),Z551,Z551⟩,⟨(R u121 Z1268 121),(R (R Z5621 u32 32) u96 96),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2157 u46 46),Z7262,(R Z2157 u46 46),(R Z2157 u46 46)⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u7 Z714 7),(R Z5052 u124 124),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u94 Z1478 94),(R Z5871 u124 124),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R (R Z2342 u110 110) u125 125),Z7554,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3385⟩⟩,⟨⟨⟨Z262,Z3651,Z262,Z262⟩,⟨Z976,(R Z5275 u124 124),Z976,Z976⟩,⟨(R u36 Z1829 36),Z6855,(R u36 Z1829 36),(R u36 Z1829 36)⟩,Z2658⟩,⟨⟨(R u65 Z430 65),Z3877,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1129,Z5460,Z1129,Z1129⟩,⟨(R u71 Z2019 71),(R Z7033 u108 108),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z2858⟩,⟨⟨Z574,(R (R (R Z4836 u32 32) u96 96) u124 124),Z574,Z574⟩,⟨(R u94 Z1331 94),(R (R (R Z5652 u32 32) u96 96) u124 124),(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨Z2210,Z7347,Z2210,Z2210⟩,(R u121 Z3058 121)⟩,⟨⟨Z795,Z5087,Z795,Z795⟩,⟨Z1566,(R Z6279 u108 108),Z1566,Z1566⟩,⟨Z2423,(R Z7619 u108 108),Z2423,Z2423⟩,Z3445⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3716,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1002,(R Z5338 u124 124),Z1002,Z1002⟩,⟨Z1898,Z6884,Z1898,Z1898⟩,Z2719⟩,⟨⟨Z469,(R (R Z4139 u32 32) u96 96),Z469,Z469⟩,⟨(R u71 Z1169 71),(R (R Z5516 u32 32) u96 96),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2059,Z7112,Z2059,Z2059⟩,Z2878⟩,⟨⟨Z623,(R Z4896 u124 124),Z623,Z623⟩,⟨Z1381,Z5761,Z1381,Z1381⟩,⟨Z2243,(R Z7407 u108 108),Z2243,Z2243⟩,(R Z3234 u64 64)⟩,⟨⟨(R u1 Z830 1),(R (R Z5122 u32 32) u96 96),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1659,(R Z6615 u108 108),Z1659,Z1659⟩,⟨(R Z2451 u79 79),Z7675,(R Z2451 u79 79),(R Z2451 u79 79)⟩,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3500,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z849 65),Z5143,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1680,Z6677,Z1680,Z1680⟩,⟨Z2461,Z7706,Z2461,Z2461⟩⟩,⟨⟨(R u7 Z316 7),Z3735,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1021 u92 92) u116 116),(R (R Z5345 u32 32) u96 96),(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,⟨Z1905,Z6889,Z1905,Z1905⟩,Z2731⟩,⟨⟨Z482,(R (R Z4318 u32 32) u96 96),Z482,Z482⟩,⟨Z1182,(R Z5540 u124 124),Z1182,Z1182⟩,⟨Z2076,(R Z7141 u108 108),Z2076,Z2076⟩,(R u52 Z2890 52)⟩,⟨⟨(R (R Z646 u69 69) u79 79),(R (R Z4908 u32 32) u96 96),(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨(R Z1389 u92 92),(R Z5781 u124 124),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2248,Z7438,Z2248,Z2248⟩,(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3547,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u114 Z903 114),Z5184,(R u114 Z903 114),(R u114 Z903 114)⟩,⟨(R u114 Z1746 114),(R Z6760 u108 108),(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨(R u121 (R u114 Z2538 114) 121),Z7781,(R u121 (R u114 Z2538 114) 121),(R u121 (R u114 Z2538 114) 121)⟩⟩,⟨⟨(R u7 Z341 7),Z3764,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1067,Z5389,Z1067,Z1067⟩,⟨(R Z1950 u46 46),Z6933,(R Z1950 u46 46),(R Z1950 u46 46)⟩,(R u62 Z2781 62)⟩,⟨⟨Z529,Z4737,Z529,Z529⟩,⟨(R Z1229 u96 96),(R (R Z5608 u32 32) u96 96),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u121 Z2115 121),(R Z7198 u108 108),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u57 Z2945 57)⟩,⟨⟨(R u94 Z681 94),(R (R Z4986 u32 32) u96 96),(R u94 Z681 94),(R u94 Z681 94)⟩,⟨(R u28 Z1418 28),Z5834,(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨Z2306,Z7495,Z2306,Z2306⟩,Z3352⟩⟩,⟨⟨⟨Z162,Z3606,Z162,Z162⟩,⟨Z964,(R (R Z5238 u32 32) u96 96),Z964,Z964⟩,⟨Z1817,(R Z6814 u108 108),Z1817,Z1817⟩,⟨(R u52 Z2620 52),(R Z7833 u108 108),(R u52 Z2620 52),(R u52 Z2620 52)⟩⟩,⟨⟨(R u1 Z389 1),Z3839,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1101 u30 30),(R Z5429 u124 124),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u7 Z1993 7),Z7008,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z2847⟩,⟨⟨(R u28 Z556 28),(R (R Z4813 u32 32) u96 96),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u121 Z1277 121),(R (R Z5633 u32 32) u96 96),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R (R Z2183 u108 108) u110 110) u122 122),(R Z7287 u108 108),(R (R (R Z2183 u108 108) u110 110) u122 122),(R (R (R Z2183 u108 108) u110 110) u122 122)⟩,(R u57 Z3021 57)⟩,⟨⟨(R u7 Z723 7),Z5059,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1499 u125 125),Z6041,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2401,(R Z7584 u108 108),Z2401,Z2401⟩,Z3413⟩⟩,⟨⟨⟨Z271,Z3672,Z271,Z271⟩,⟨(R u28 Z981 28),(R Z5296 u124 124),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u52 (R u36 Z1834 36) 52),Z6863,(R u52 (R u36 Z1834 36) 52),(R u52 (R u36 Z1834 36) 52)⟩,(R Z2663 u116 116)⟩,⟨⟨Z446,Z3882,Z446,Z446⟩,⟨(R u7 Z1141 7),(R Z5479 u124 124),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2032,Z7062,Z2032,Z2032⟩,Z2864⟩,⟨⟨(R (R Z596 u92 92) u108 108),Z4863,(R (R Z596 u92 92) u108 108),(R (R Z596 u92 92) u108 108)⟩,⟨(R u28 Z1346 28),(R Z5730 u124 124),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2230,Z7369,Z2230,Z2230⟩,(R u52 (R u28 Z3091 28) 52)⟩,⟨⟨(R Z806 u79 79),Z5097,(R Z806 u79 79),(R Z806 u79 79)⟩,⟨(R Z1578 u32 32),Z6377,(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨Z2429,Z7637,Z2429,Z2429⟩,Z3452⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3506,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z856 65),Z5152,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1695 65),Z6715,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2477 u46 46) u64 64),Z7713,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩⟩,⟨⟨(R u71 Z322 71),Z3741,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1032,(R (R (R Z5350 u32 32) u96 96) u124 124),Z1032,Z1032⟩,⟨(R Z1919 u69 69),Z6894,(R Z1919 u69 69),(R Z1919 u69 69)⟩,Z2743⟩,⟨⟨(R Z490 u66 66),(R (R Z4430 u32 32) u96 96),(R Z490 u66 66),(R Z490 u66 66)⟩,⟨Z1201,Z5558,Z1201,Z1201⟩,⟨Z2080,(R Z7154 u108 108),Z2080,Z2080⟩,(R (R (R Z2925 u116 116) u118 118) u128 128)⟩,⟨⟨(R (R Z651 u69 69) u79 79),(R (R Z4924 u32 32) u96 96),(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨Z1393,(R Z5794 u124 124),Z1393,Z1393⟩,⟨Z2252,Z7460,Z2252,Z2252⟩,(R Z3263 u125 125)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3566,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z938,Z5189,Z938,Z938⟩,⟨(R u36 Z1768 36),Z6787,(R u36 Z1768 36),(R u36 Z1768 36)⟩,⟨(R u121 Z2547 121),Z7786,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 Z361 71),Z3805,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1074 u69 69),(R Z5401 u124 124),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z1963,Z6953,Z1963,Z1963⟩,Z2825⟩,⟨⟨Z543,(R Z4749 u124 124),Z543,Z543⟩,⟨(R Z1233 u96 96),(R (R Z5613 u32 32) u96 96),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u121 Z2123 121),Z7221,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u94 Z690 94),(R (R Z4990 u32 32) u96 96),(R u94 Z690 94),(R u94 Z690 94)⟩,⟨Z1461,(R Z5848 u124 124),Z1461,Z1461⟩,⟨(R Z2316 u46 46),Z7521,(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3372⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u100 100),Z3611,(R (R Z190 u66 66) u100 100),(R (R Z190 u66 66) u100 100)⟩,⟨Z969,(R (R (R Z5245 u32 32) u96 96) u124 124),Z969,Z969⟩,⟨(R u36 Z1822 36),Z6832,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2632,(R Z7845 u108 108),Z2632,Z2632⟩⟩,⟨⟨(R u65 Z415 65),Z3861,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u94 Z1107 94),(R (R Z5435 u32 32) u96 96),(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨Z1998,(R Z7018 u108 108),Z1998,Z1998⟩,Z2851⟩,⟨⟨Z561,(R (R Z4828 u32 32) u96 96),Z561,Z561⟩,⟨Z1288,(R (R Z5643 u32 32) u96 96),Z1288,Z1288⟩,⟨(R (R (R Z2188 u108 108) u110 110) u122 122),(R Z7303 u108 108),(R (R (R Z2188 u108 108) u110 110) u122 122),(R (R (R Z2188 u108 108) u110 110) u122 122)⟩,(R u57 Z3031 57)⟩,⟨⟨Z762,(R Z5071 u124 124),Z762,Z762⟩,⟨(R u126 (R u94 Z1544 94) 126),Z6079,(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,⟨Z2405,Z7606,Z2405,Z2405⟩,Z3424⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3696,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R u52 Z986 52),Z5309,(R u52 Z986 52),(R u52 Z986 52)⟩,⟨(R u52 (R u36 Z1838 36) 52),Z6869,(R u52 (R u36 Z1838 36) 52),(R u52 (R u36 Z1838 36) 52)⟩,(R u52 (R u36 Z2672 36) 52)⟩,⟨⟨Z457,Z3974,Z457,Z457⟩,⟨(R u7 Z1148 7),Z5499,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u36 Z2041 36),Z7076,(R u36 Z2041 36),(R u36 Z2041 36)⟩,Z2869⟩,⟨⟨Z602,(R Z4874 u124 124),Z602,Z602⟩,⟨(R u28 Z1351 28),Z5749,(R u28 Z1351 28),(R u28 Z1351 28)⟩,⟨Z2235,(R Z7384 u108 108),Z2235,Z2235⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨Z811,Z5111,Z811,Z811⟩,⟨Z1594,Z6457,Z1594,Z1594⟩,⟨Z2435,Z7659,Z2435,Z2435⟩,Z3458⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3522,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z875,(R Z5163 u124 124),Z875,Z875⟩,⟨(R u65 Z1703 65),Z6731,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R (R Z2501 u108 108) u110 110) u128 128),Z7720,(R (R (R Z2501 u108 108) u110 110) u128 128),(R (R (R Z2501 u108 108) u110 110) u128 128)⟩⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u79 79),Z3754,(R (R u71 (R Z333 u69 69) 71) u79 79),(R (R u71 (R Z333 u69 69) 71) u79 79)⟩,⟨Z1047,Z5374,Z1047,Z1047⟩,⟨(R Z1923 u69 69),Z6898,(R Z1923 u69 69),(R Z1923 u69 69)⟩,Z2761⟩,⟨⟨Z503,(R (R Z4451 u32 32) u96 96),Z503,Z503⟩,⟨(R Z1207 u32 32),(R Z5582 u124 124),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u57 Z2086 57),(R Z7163 u108 108),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R (R (R Z2930 u116 116) u118 118) u128 128)⟩,⟨⟨Z657,Z4947,Z657,Z657⟩,⟨(R u28 Z1402 28),Z5810,(R u28 Z1402 28),(R u28 Z1402 28)⟩,⟨(R u36 Z2256 36),(R Z7470 u108 108),(R u36 Z2256 36),(R u36 Z2256 36)⟩,Z3321⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3583,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z943,Z5197,Z943,Z943⟩,⟨Z1782,Z6800,Z1782,Z1782⟩,⟨(R u114 Z2596 114),(R Z7793 u108 108),(R u114 Z2596 114),(R u114 Z2596 114)⟩⟩,⟨⟨(R u71 Z365 71),Z3823,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1079,(R Z5410 u124 124),Z1079,Z1079⟩,⟨(R (R Z1976 u110 110) u118 118),Z6976,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,Z2831⟩,⟨⟨Z547,(R Z4766 u124 124),Z547,Z547⟩,⟨(R u57 Z1242 57),(R (R Z5617 u32 32) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2131,(R Z7244 u108 108),Z2131,Z2131⟩,(R u121 Z2963 121)⟩,⟨⟨(R u7 Z707 7),Z5021,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1472 u30 30),(R Z5866 u124 124),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2332,(R Z7548 u108 108),Z2332,Z2332⟩,Z3378⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3644,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z973,Z5267,Z973,Z973⟩,⟨(R u52 (R u36 Z1826 36) 52),Z6838,(R u52 (R u36 Z1826 36) 52),(R u52 (R u36 Z1826 36) 52)⟩,Z2655⟩,⟨⟨(R u65 Z424 65),Z3874,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u94 Z1116 94),(R (R Z5440 u32 32) u96 96),(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨(R u71 Z2013 71),Z7026,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z2855⟩,⟨⟨(R u28 Z565 28),(R (R Z4833 u32 32) u96 96),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u94 Z1319 94),(R (R (R Z5648 u32 32) u96 96) u124 124),(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨Z2196,(R Z7328 u108 108),Z2196,Z2196⟩,(R u121 Z3055 121)⟩,⟨⟨Z780,Z5083,Z780,Z780⟩,⟨Z1553,Z6269,Z1553,Z1553⟩,⟨Z2412,(R Z7614 u108 108),Z2412,Z2412⟩,Z3430⟩⟩,⟨⟨⟨(R u7 Z302 7),Z3712,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u52 (R u28 Z990 28) 52),(R Z5325 u124 124),(R u52 (R u28 Z990 28) 52),(R u52 (R u28 Z990 28) 52)⟩,⟨Z1885,(R Z6874 u108 108),Z1885,Z1885⟩,(R u52 (R u36 Z2683 36) 52)⟩,⟨⟨Z462,(R (R Z4070 u32 32) u96 96),Z462,Z462⟩,⟨(R u71 Z1163 71),(R Z5508 u124 124),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u36 Z2048 36),(R Z7091 u108 108),(R u36 Z2048 36),(R u36 Z2048 36)⟩,Z2875⟩,⟨⟨Z615,Z4882,Z615,Z615⟩,⟨Z1359,Z5754,Z1359,Z1359⟩,⟨(R Z2239 u108 108),(R Z7392 u108 108),(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3231⟩,⟨⟨(R u1 Z825 1),(R (R Z5118 u32 32) u96 96),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R (R Z1603 u79 79) u96 96),Z6511,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2444,Z7672,Z2444,Z2444⟩,Z3472⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3531,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z891,Z5173,Z891,Z891⟩,⟨Z1717,(R Z6744 u108 108),Z1717,Z1717⟩,⟨Z2507,(R Z7729 u108 108),Z2507,Z2507⟩⟩,⟨⟨(R u7 Z337 7),Z3759,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1054,Z5381,Z1054,Z1054⟩,⟨Z1937,Z6919,Z1937,Z1937⟩,(R (R Z2769 u118 118) u125 125)⟩,⟨⟨Z518,(R (R (R Z4462 u32 32) u96 96) u124 124),Z518,Z518⟩,⟨Z1220,(R (R Z5603 u32 32) u96 96),Z1220,Z1220⟩,⟨(R u57 Z2095 57),Z7182,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u57 Z2940 57)⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4969,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u28 Z1409 28),(R Z5821 u124 124),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R u36 Z2260 36),Z7478,(R u36 Z2260 36),(R u36 Z2260 36)⟩,Z3328⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3593,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z952,Z5211,Z952,Z952⟩,⟨(R Z1813 u100 100),Z6810,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R (R (R (R u114 Z2612 114) u116 116) u118 118) u122 122),Z7822,(R (R (R (R u114 Z2612 114) u116 116) u118 118) u122 122),(R (R (R (R u114 Z2612 114) u116 116) u118 118) u122 122)⟩⟩,⟨⟨(R u71 Z369 71),Z3829,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1086,(R Z5415 u124 124),Z1086,Z1086⟩,⟨(R u7 Z1986 7),Z6987,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z2837⟩,⟨⟨(R u28 Z552 28),Z4791,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u121 Z1270 121),(R (R (R Z5623 u32 32) u96 96) u124 124),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2159 u46 46),Z7272,(R Z2159 u46 46),(R Z2159 u46 46)⟩,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨(R u7 Z716 7),(R Z5054 u124 124),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u94 Z1479 94),(R Z5872 u124 124),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R (R Z2344 u110 110) u125 125),Z7556,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3386⟩⟩,⟨⟨⟨Z267,Z3663,Z267,Z267⟩,⟨(R u52 Z977 52),Z5280,(R u52 Z977 52),(R u52 Z977 52)⟩,⟨(R u52 (R u36 Z1830 36) 52),Z6856,(R u52 (R u36 Z1830 36) 52),(R u52 (R u36 Z1830 36) 52)⟩,Z2659⟩,⟨⟨(R u65 Z431 65),Z3878,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u7 Z1132 7),(R Z5462 u124 124),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2021 71),Z7038,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z2859⟩,⟨⟨Z577,(R (R Z4837 u32 32) u96 96),Z577,Z577⟩,⟨(R (R Z1338 u92 92) u122 122),Z5713,(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,⟨Z2212,(R Z7349 u108 108),Z2212,Z2212⟩,(R u121 Z3059 121)⟩,⟨⟨Z797,Z5088,Z797,Z797⟩,⟨Z1568,Z6325,Z1568,Z1568⟩,⟨Z2425,Z7620,Z2425,Z2425⟩,Z3446⟩⟩,⟨⟨⟨(R u7 Z309 7),Z3718,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1008,(R (R Z5341 u32 32) u96 96),Z1008,Z1008⟩,⟨Z1899,Z6885,Z1899,Z1899⟩,Z2722⟩,⟨⟨Z470,(R (R Z4201 u32 32) u96 96),Z470,Z470⟩,⟨(R u71 Z1171 71),(R (R Z5517 u32 32) u96 96),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2064,(R Z7114 u108 108),Z2064,Z2064⟩,(R u52 Z2879 52)⟩,⟨⟨Z624,(R Z4901 u124 124),Z624,Z624⟩,⟨Z1384,(R Z5766 u124 124),Z1384,Z1384⟩,⟨(R u36 Z2244 36),Z7417,(R u36 Z2244 36),(R u36 Z2244 36)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u65 Z840 65),(R (R Z5123 u32 32) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u1 Z1663 1),Z6633,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2452 u79 79),Z7677,(R Z2452 u79 79),(R Z2452 u79 79)⟩,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3501,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z851 65),(R Z5146 u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1689 65),Z6685,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2463,Z7707,Z2463,Z2463⟩⟩,⟨⟨(R u7 Z317 7),Z3737,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1022 u92 92) u116 116),(R (R Z5347 u32 32) u96 96),(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,⟨Z1909,Z6890,Z1909,Z1909⟩,Z2735⟩,⟨⟨Z485,(R (R Z4319 u32 32) u96 96),Z485,Z485⟩,⟨Z1194,(R Z5549 u124 124),Z1194,Z1194⟩,⟨(R Z2077 u100 100),Z7146,(R Z2077 u100 100),(R Z2077 u100 100)⟩,(R u52 Z2897 52)⟩,⟨⟨(R (R Z647 u69 69) u79 79),Z4916,(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨(R Z1390 u92 92),(R Z5784 u124 124),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2249,(R Z7440 u108 108),Z2249,Z2249⟩,(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3548,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u114 Z905 114),(R Z5185 u124 124),(R u114 Z905 114),(R u114 Z905 114)⟩,⟨(R u114 Z1755 114),Z6764,(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨(R u121 (R u114 Z2541 114) 121),Z7782,(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩⟩,⟨⟨(R u7 Z342 7),Z3787,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1070 u69 69),Z5390,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z1951,Z6940,Z1951,Z1951⟩,(R u62 Z2786 62)⟩,⟨⟨Z535,(R (R Z4738 u32 32) u96 96),Z535,Z535⟩,⟨(R Z1230 u96 96),(R (R Z5609 u32 32) u96 96),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R u121 Z2117 121),Z7199,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u94 Z684 94),(R (R Z4987 u32 32) u96 96),(R u94 Z684 94),(R u94 Z684 94)⟩,⟨(R (R u28 Z1419 28) u32 32),(R Z5835 u124 124),(R (R u28 Z1419 28) u32 32),(R (R u28 Z1419 28) u32 32)⟩,⟨Z2308,Z7506,Z2308,Z2308⟩,Z3353⟩⟩,⟨⟨⟨Z184,Z3608,Z184,Z184⟩,⟨Z966,(R (R Z5240 u32 32) u96 96),Z966,Z966⟩,⟨(R u36 Z1819 36),Z6823,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u52 Z2622 52),(R Z7837 u108 108),(R u52 Z2622 52),(R u52 Z2622 52)⟩⟩,⟨⟨(R u1 Z392 1),Z3840,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1102 u30 30),(R (R Z5432 u32 32) u96 96),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u7 Z1995 7),Z7010,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z2848⟩,⟨⟨Z557,Z4816,Z557,Z557⟩,⟨(R u121 Z1279 121),(R (R Z5634 u32 32) u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R (R Z2185 u108 108) u110 110) u122 122),Z7294,(R (R (R Z2185 u108 108) u110 110) u122 122),(R (R (R Z2185 u108 108) u110 110) u122 122)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u7 Z725 7),Z5065,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u126 (R u94 Z1533 94) 126),Z6043,(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,⟨Z2402,Z7598,Z2402,Z2402⟩,Z3415⟩⟩,⟨⟨⟨Z288,Z3675,Z288,Z288⟩,⟨Z982,(R Z5305 u124 124),Z982,Z982⟩,⟨(R u52 (R u36 Z1835 36) 52),Z6864,(R u52 (R u36 Z1835 36) 52),(R u52 (R u36 Z1835 36) 52)⟩,(R Z2664 u116 116)⟩,⟨⟨Z452,Z3883,Z452,Z452⟩,⟨(R u7 Z1143 7),Z5480,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2033,Z7063,Z2033,Z2033⟩,Z2865⟩,⟨⟨(R (R Z597 u92 92) u108 108),(R Z4866 u124 124),(R (R Z597 u92 92) u108 108),(R (R Z597 u92 92) u108 108)⟩,⟨(R u28 Z1347 28),(R Z5736 u124 124),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2232,Z7377,Z2232,Z2232⟩,(R u62 (R u57 Z3125 57) 62)⟩,⟨⟨(R (R Z807 u79 79) u96 96),Z5098,(R (R Z807 u79 79) u96 96),(R (R Z807 u79 79) u96 96)⟩,⟨Z1579,Z6379,Z1579,Z1579⟩,⟨Z2430,(R Z7639 u108 108),Z2430,Z2430⟩,Z3454⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3517,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z859,(R Z5155 u124 124),Z859,Z859⟩,⟨(R u65 Z1698 65),Z6716,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z7714 u108 108),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩⟩,⟨⟨(R u71 Z328 71),Z3750,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1041,(R (R Z5351 u32 32) u96 96),Z1041,Z1041⟩,⟨(R Z1920 u69 69),Z6895,(R Z1920 u69 69),(R Z1920 u69 69)⟩,Z2744⟩,⟨⟨(R Z491 u66 66),(R (R Z4431 u32 32) u96 96),(R Z491 u66 66),(R Z491 u66 66)⟩,⟨(R Z1203 u32 32),(R Z5564 u124 124),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R Z2081 u100 100),Z7158,(R Z2081 u100 100),(R Z2081 u100 100)⟩,(R (R (R Z2926 u116 116) u118 118) u128 128)⟩,⟨⟨Z652,Z4932,Z652,Z652⟩,⟨(R u28 Z1396 28),Z5795,(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R u36 Z2253 36),Z7462,(R u36 Z2253 36),(R u36 Z2253 36)⟩,Z3317⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3569,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z940,(R Z5190 u124 124),Z940,Z940⟩,⟨(R u36 Z1771 36),(R Z6789 u108 108),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u121 Z2548 121),(R Z7787 u108 108),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 Z362 71),Z3806,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1075 u69 69),Z5402,(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨(R (R Z1971 u110 110) u118 118),(R Z6955 u108 108),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,Z2826⟩,⟨⟨(R Z544 u79 79),(R (R Z4755 u32 32) u96 96),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R Z1234 u96 96),(R (R Z5614 u32 32) u96 96),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u121 Z2125 121),Z7232,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u94 Z692 94),Z5013,(R u94 Z692 94),(R u94 Z692 94)⟩,⟨Z1464,(R Z5850 u124 124),Z1464,Z1464⟩,⟨(R Z2318 u46 46),Z7533,(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3373⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u100 100),Z3613,(R (R Z191 u66 66) u100 100),(R (R Z191 u66 66) u100 100)⟩,⟨Z970,(R (R Z5246 u32 32) u96 96),Z970,Z970⟩,⟨(R u36 Z1823 36),Z6833,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨Z2639,(R Z7850 u108 108),Z2639,Z2639⟩⟩,⟨⟨(R u65 Z418 65),Z3866,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u94 Z1110 94),(R (R Z5436 u32 32) u96 96),(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨(R u71 Z2007 71),Z7022,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z2852⟩,⟨⟨(R u28 Z562 28),(R (R Z4829 u32 32) u96 96),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R u28 Z1291 28),(R (R Z5644 u32 32) u96 96),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2189,Z7314,Z2189,Z2189⟩,(R u57 Z3032 57)⟩,⟨⟨Z771,Z5072,Z771,Z771⟩,⟨(R u126 (R u94 Z1545 94) 126),Z6083,(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,⟨Z2406,Z7607,Z2406,Z2406⟩,Z3425⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3707,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R u28 Z987 28),(R Z5310 u124 124),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1871,(R Z6870 u108 108),Z1871,Z1871⟩,(R u52 Z2673 52)⟩,⟨⟨Z459,Z3986,Z459,Z459⟩,⟨(R u7 Z1149 7),Z5500,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u36 Z2042 36),Z7077,(R u36 Z2042 36),(R u36 Z2042 36)⟩,Z2872⟩,⟨⟨Z605,Z4875,Z605,Z605⟩,⟨Z1352,(R Z5750 u124 124),Z1352,Z1352⟩,⟨(R Z2236 u108 108),Z7385,(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩,⟨⟨(R u1 Z814 1),(R Z5113 u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1597,Z6469,Z1597,Z1597⟩,⟨Z2438,Z7661,Z2438,Z2438⟩,Z3469⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3524,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z885,Z5167,Z885,Z885⟩,⟨(R u65 Z1704 65),Z6732,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R (R Z2503 u108 108) u110 110) u128 128),Z7722,(R (R (R Z2503 u108 108) u110 110) u128 128),(R (R (R Z2503 u108 108) u110 110) u128 128)⟩⟩,⟨⟨Z334,Z3756,Z334,Z334⟩,⟨Z1048,Z5375,Z1048,Z1048⟩,⟨Z1924,Z6900,Z1924,Z1924⟩,Z2764⟩,⟨⟨Z514,(R (R Z4457 u32 32) u96 96),Z514,Z514⟩,⟨Z1209,Z5583,Z1209,Z1209⟩,⟨(R u57 Z2089 57),(R Z7167 u108 108),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u57 Z2936 57)⟩,⟨⟨Z663,(R Z4950 u124 124),Z663,Z663⟩,⟨(R u28 Z1403 28),(R Z5812 u124 124),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R u36 Z2257 36),Z7474,(R u36 Z2257 36),(R u36 Z2257 36)⟩,Z3323⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3585,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z945,Z5204,Z945,Z945⟩,⟨Z1791,Z6805,Z1791,Z1791⟩,⟨(R (R (R (R u114 Z2607 114) u116 116) u118 118) u122 122),Z7798,(R (R (R (R u114 Z2607 114) u116 116) u118 118) u122 122),(R (R (R (R u114 Z2607 114) u116 116) u118 118) u122 122)⟩⟩,⟨⟨(R u71 Z366 71),Z3824,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1080,Z5412,Z1080,Z1080⟩,⟨Z1977,(R Z6978 u108 108),Z1977,Z1977⟩,Z2833⟩,⟨⟨Z548,(R Z4782 u124 124),Z548,Z548⟩,⟨(R u57 Z1248 57),(R (R Z5618 u32 32) u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2136,Z7259,Z2136,Z2136⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨(R u7 Z710 7),(R Z5027 u124 124),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u94 Z1475 94),(R Z5868 u124 124),(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨Z2334,Z7552,Z2334,Z2334⟩,Z3382⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3645,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u52 Z974 52),Z5272,(R u52 Z974 52),(R u52 Z974 52)⟩,⟨(R u36 Z1827 36),Z6850,(R u36 Z1827 36),(R u36 Z1827 36)⟩,Z2656⟩,⟨⟨(R u65 Z427 65),Z3875,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u94 Z1119 94),(R (R (R Z5441 u32 32) u96 96) u124 124),(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨(R u71 Z2016 71),(R Z7027 u108 108),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z2856⟩,⟨⟨(R u28 Z566 28),(R (R Z4834 u32 32) u96 96),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u94 Z1320 94),(R (R Z5649 u32 32) u96 96),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2198,Z7337,Z2198,Z2198⟩,(R u121 Z3056 121)⟩,⟨⟨(R Z782 u32 32),Z5085,(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1564,Z6271,Z1564,Z1564⟩,⟨Z2413,Z7615,Z2413,Z2413⟩,Z3441⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3713,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z997,(R (R Z5327 u32 32) u96 96),Z997,Z997⟩,⟨Z1894,Z6875,Z1894,Z1894⟩,(R u52 (R u36 Z2685 36) 52)⟩,⟨⟨Z464,Z4082,Z464,Z464⟩,⟨(R u71 Z1165 71),(R (R Z5511 u32 32) u96 96),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2054,Z7101,Z2054,Z2054⟩,Z2876⟩,⟨⟨Z620,(R Z4887 u124 124),Z620,Z620⟩,⟨Z1378,Z5757,Z1378,Z1378⟩,⟨(R Z2240 u108 108),(R Z7394 u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u1 Z827 1),(R (R Z5119 u32 32) u96 96),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R (R Z1604 u79 79) u96 96),Z6577,(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨(R Z2449 u79 79),Z7673,(R Z2449 u79 79),(R Z2449 u79 79)⟩,Z3473⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3534,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u114 Z894 114),Z5174,(R u114 Z894 114),(R u114 Z894 114)⟩,⟨(R u36 Z1723 36),Z6748,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u57 Z2518 57),Z7770,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u7 Z338 7),Z3760,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1056,Z5382,Z1056,Z1056⟩,⟨(R Z1945 u46 46),Z6926,(R Z1945 u46 46),(R Z1945 u46 46)⟩,(R (R Z2770 u118 118) u125 125)⟩,⟨⟨Z519,(R (R (R Z4463 u32 32) u96 96) u124 124),Z519,Z519⟩,⟨Z1221,(R (R Z5604 u32 32) u96 96),Z1221,Z1221⟩,⟨(R u57 Z2099 57),(R Z7184 u108 108),(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R u57 Z2941 57)⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z4981 u32 32) u96 96),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u28 Z1410 28),(R Z5830 u124 124),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨Z2261,(R Z7483 u108 108),Z2261,Z2261⟩,Z3335⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3594,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z954,Z5217,Z954,Z954⟩,⟨(R Z1814 u100 100),Z6811,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2613,(R Z7823 u108 108),Z2613,Z2613⟩⟩,⟨⟨(R u71 Z370 71),Z3830,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1088,(R Z5417 u124 124),Z1088,Z1088⟩,⟨(R u7 Z1987 7),(R Z6988 u108 108),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z2839⟩,⟨⟨Z553,Z4794,Z553,Z553⟩,⟨(R u121 Z1271 121),(R (R Z5624 u32 32) u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2161 u46 46),Z7278,(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3018⟩,⟨⟨(R u7 Z719 7),(R Z5056 u124 124),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u94 Z1481 94),Z6005,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z7561 u108 108),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3388⟩⟩,⟨⟨⟨Z268,Z3665,Z268,Z268⟩,⟨(R u28 Z978 28),(R Z5283 u124 124),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u36 Z1831 36),Z6857,(R u36 Z1831 36),(R u36 Z1831 36)⟩,(R Z2660 u116 116)⟩,⟨⟨Z436,Z3879,Z436,Z436⟩,⟨(R u7 Z1135 7),Z5466,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2022 71),Z7047,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z2860⟩,⟨⟨Z583,(R Z4857 u124 124),Z583,Z583⟩,⟨Z1341,(R Z5715 u124 124),Z1341,Z1341⟩,⟨Z2213,Z7364,Z2213,Z2213⟩,(R u121 Z3060 121)⟩,⟨⟨Z799,(R (R Z5089 u32 32) u96 96),Z799,Z799⟩,⟨Z1569,Z6327,Z1569,Z1569⟩,⟨Z2426,Z7622,Z2426,Z2426⟩,Z3447⟩⟩,⟨⟨⟨(R u7 Z312 7),Z3719,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R Z1017 u92 92),(R (R Z5342 u32 32) u96 96),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z1900,Z6886,Z1900,Z1900⟩,Z2723⟩,⟨⟨Z473,(R (R Z4262 u32 32) u96 96),Z473,Z473⟩,⟨(R u71 Z1172 71),(R (R Z5518 u32 32) u96 96),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2070,Z7122,Z2070,Z2070⟩,(R u52 Z2884 52)⟩,⟨⟨Z625,(R Z4903 u124 124),Z625,Z625⟩,⟨Z1386,Z5770,Z1386,Z1386⟩,⟨Z2245,(R Z7419 u108 108),Z2245,Z2245⟩,Z3254⟩,⟨⟨(R u65 Z843 65),(R (R Z5124 u32 32) u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u1 Z1666 1),Z6653,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2453 u79 79),(R Z7682 u108 108),(R Z2453 u79 79),(R Z2453 u79 79)⟩,Z3493⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36065 ok36065)
