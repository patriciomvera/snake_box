import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s32673 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1116987274648551468) (lf 90117) (lf 90117)) (node (lf 88521223381137) (lf 8412634126500250615852) (lf 88521223381137) (lf 88521223381137)) (node (lf 113263389532354) (lf 9371981937213971415130) (lf 113263389532354) (lf 113263389532354)) (node (lf 141303419363505) (lf 8781370836397368541204) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 42334217805837) (lf 119855827992666) (lf 42334217805837) (lf 42334217805837)) (node (lf 90068884478223274941366282) (lf 918833287144243252) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 9002984002601856041108) (lf 1130493675819008012) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 17249067249) (lf 8191327257303536304202) (lf 17249067249) (lf 17249067249))) (node (node (lf 1220629) (lf 9150395792063801491480) (lf 1220629) (lf 1220629)) (node (lf 3691405347) (lf 9371927874227233570870) (lf 3691405347) (lf 3691405347)) (node (lf 14832853205) (lf 1130493677161185312) (lf 14832853205) (lf 14832853205)) (lf 3211569)) (node (node (lf 119307280507017) (lf 8264961085922410414108) (lf 119307280507017) (lf 119307280507017)) (node (lf 139650796044470) (lf 1008918473831350348) (lf 139650796044470) (lf 139650796044470)) (node (lf 134155788370116) (lf 1130534361507938372) (lf 134155788370116) (lf 134155788370116)) (lf 3309935))) (node (node (node (lf 1597575) (lf 1080962874132037643) (lf 1597575) (lf 1597575)) (node (lf 15235113123) (lf 9371909854331165917228) (lf 15235113123) (lf 15235113123)) (node (lf 990904631520952460) (lf 9150621013826612281444) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2040053) (lf 7969741119849947774998) (lf 2040053) (lf 2040053))) (node (node (lf 918828892453732493) (lf 1117018059967332359) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 26941055082509) (lf 9371909858729212428340) (lf 26941055082509) (lf 26941055082509)) (node (lf 122060287959190) (lf 1103464382010146836) (lf 122060287959190) (lf 122060287959190)) (lf 3416479)) (node (node (lf 117108525703317) (lf 8265060162915189489688) (lf 117108525703317) (lf 117108525703317)) (node (lf 34638307581975) (lf 8043699252721969889338) (lf 34638307581975) (lf 34638307581975)) (node (lf 105785658228184424664121374) (lf 137999715713060) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3195205)) (node (node (lf 85232590957989897477251082) (lf 8412670146501176623132) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 15235375299) (lf 8265105231896812109908) (lf 15235375299) (lf 15235375299)) (node (lf 66527500755045) (lf 1130534362850115672) (lf 66527500755045) (lf 66527500755045)) (lf 3359103))) (node (node (node (lf 10000343173) (lf 102261695397895) (lf 10000343173) (lf 10000343173)) (node (lf 15369281669) (lf 9371972904725949218860) (lf 15369281669) (lf 15369281669)) (node (lf 130856783569098) (lf 1144050653250650218) (lf 130856783569098) (lf 130856783569098)) (node (lf 140754200461528) (lf 7231979448788838760480) (lf 140754200461528) (lf 140754200461528))) (node (node (lf 1695879) (lf 1117024658043895920) (lf 1695879) (lf 1695879)) (node (lf 4228259887) (lf 1035926877456089140) (lf 4228259887) (lf 4228259887)) (node (lf 15101272279) (lf 137998642053140) (lf 15101272279) (lf 15101272279)) (lf 3244303)) (node (node (lf 84022336846697872777953286) (lf 8265123213309972791320) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 8120606745) (lf 981886980462428218) (lf 8120606745) (lf 8120606745)) (node (lf 53332690018337) (lf 1130534359494672422) (lf 53332690018337) (lf 53332690018337)) (lf 3375445)) (node (node (lf 18143888187405) (lf 9371981903129110954012) (lf 18143888187405) (lf 18143888187405)) (node (lf 15369674949) (lf 9371972926716181774420) (lf 15369674949) (lf 15369674949)) (node (lf 827437) (lf 720650714149552136) (lf 827437) (lf 827437)) (lf 810731504870522904))) (node (node (node (lf 1368199) (lf 116557293109332) (lf 1368199) (lf 1368199)) (node (lf 11879637157) (lf 8486322028001467220020) (lf 11879637157) (lf 11879637157)) (node (lf 14698602707) (lf 1130507969201946632) (lf 14698602707) (lf 14698602707)) (node (lf 2089087) (lf 8191210143922015158310) (lf 2089087) (lf 2089087))) (node (node (lf 11879456909) (lf 8264916047727113371672) (lf 11879456909) (lf 11879456909)) (node (lf 16040452263) (lf 8855274924974350483510) (lf 16040452263) (lf 16040452263)) (node (lf 9150593986187843240088) (lf 1130525562327777302) (lf 9150593986187843240088) (lf 9150593986187843240088)) (lf 3326235)) (node (node (lf 48929945346069) (lf 1116976278525526040) (lf 48929945346069) (lf 48929945346069)) (node (lf 12685058205) (lf 9371981919621785370682) (lf 12685058205) (lf 12685058205)) (node (lf 1859683) (lf 1130522265537675312) (lf 1859683) (lf 1859683)) (lf 3211615)) (node (node (lf 2214846487) (lf 9371756731943835041836) (lf 2214846487) (lf 2214846487)) (node (lf 1605768) (lf 9371972927815693402198) (lf 1605768) (lf 1605768)) (node (lf 140203907735727) (lf 6493974566855176880140) (lf 140203907735727) (lf 140203907735727)) (lf 1008892084880637959)))) (node (node (node (node (lf 286731) (lf 918833289090400308) (lf 286731) (lf 286731)) (node (lf 88521156264080) (lf 9150503889449974857772) (lf 88521156264080) (lf 88521156264080)) (node (lf 1679437) (lf 9150666044325327929434) (lf 1679437) (lf 1679437)) (node (lf 140753663541424) (lf 999880487445512212) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 81000834017453136398098442) (lf 1026943869403299936) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 102815948431523) (lf 7896161325630509187124) (lf 102815948431523) (lf 102815948431523)) (node (lf 52232775721031) (lf 1103478675124649996) (lf 52232775721031) (lf 52232775721031)) (lf 17248952545)) (node (node (lf 46732801155093) (lf 7822239225953552613400) (lf 46732801155093) (lf 46732801155093)) (node (lf 3557187605) (lf 8855464076158700388406) (lf 3557187605) (lf 3557187605)) (node (lf 15101305037) (lf 1130507970812559392) (lf 15101305037) (lf 15101305037)) (lf 3359035)) (node (node (lf 972865490711134356) (lf 7527109337371195686940) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 516145) (lf 8855464088253328293964) (lf 516145) (lf 516145)) (node (lf 1892455) (lf 16845176902) (lf 1892455) (lf 1892455)) (lf 3424627))) (node (node (node (lf 873787397950718084) (lf 954863185621057590) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 10773132750418740527108) (lf 8855419034664868462636) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 5436465223) (lf 1144039658134257764) (lf 5436465223) (lf 5436465223)) (node (lf 8523817079) (lf 8191210135125922136086) (lf 8523817079) (lf 8523817079))) (node (node (lf 385041) (lf 126452897759334) (lf 385041) (lf 385041)) (node (lf 97318390292621) (lf 9371927873127721943092) (lf 97318390292621) (lf 97318390292621)) (node (lf 66526426882133) (lf 1130491477332590612) (lf 66526426882133) (lf 66526426882133)) (lf 3178761)) (node (node (lf 99516339626117) (lf 7896161310237346398232) (lf 99516339626117) (lf 99516339626117)) (node (lf 12752183462) (lf 9371864826031473524794) (lf 12752183462) (lf 12752183462)) (node (lf 123710025162959) (lf 1130534359360454692) (lf 123710025162959) (lf 123710025162959)) (lf 3227975)) (node (node (lf 120407060603027) (lf 8412724189696705167388) (lf 120407060603027) (lf 120407060603027)) (node (lf 55531042021381) (lf 8412697198885266473044) (lf 55531042021381) (lf 55531042021381)) (node (lf 7449960491) (lf 5682227753418909384712) (lf 7449960491) (lf 7449960491)) (lf 3473791))) (node (node (node (lf 11074117765) (lf 1116994970222805003) (lf 11074117765) (lf 11074117765)) (node (lf 125906229436549) (lf 9371981911925203976236) (lf 125906229436549) (lf 125906229436549)) (node (lf 12396716465226540220432) (lf 1103463281693196296) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 140754200461528) (lf 855771897110446112) (lf 140754200461528) (lf 140754200461528))) (node (node (lf 1140957193) (lf 6641530511643681980440) (lf 1140957193) (lf 1140957193)) (node (lf 7449468971) (lf 1080962874132480052) (lf 7449468971) (lf 7449468971)) (node (lf 14564384921) (lf 1130534358286712852) (lf 14564384921) (lf 14564384921)) (lf 3178773)) (node (node (lf 100615582834835) (lf 8486511163792654336024) (lf 100615582834835) (lf 100615582834835)) (node (lf 1414164371814629402) (lf 8412724206189379584058) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1585320401457315872) (lf 138000118366250) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3539285)) (node (node (lf 1279039888305586188) (lf 9372026939125384740892) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 117111747289221) (lf 1080980466318524500) (lf 117111747289221) (lf 117111747289221)) (node (lf 69826572574827) (lf 5682263784414951669772) (lf 69826572574827) (lf 69826572574827)) (lf 963853892201398296))) (node (node (node (lf 1188959098322862084) (lf 1117009264881107028) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 96768164659336) (lf 9371765743541136310324) (lf 96768164659336) (lf 96768164659336)) (node (lf 14698569875) (lf 137997836746760) (lf 14698569875) (lf 14698569875)) (node (lf 1720444884563509310) (lf 855777394668585002) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1204243) (lf 8855211858086892765208) (lf 1204243) (lf 1204243)) (node (lf 7583703085) (lf 8043699250522946633782) (lf 7583703085) (lf 7583703085)) (node (lf 1558297154224209946) (lf 1130493676758532122) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3473693)) (node (node (lf 5972893719) (lf 8412490002516081475612) (lf 5972893719) (lf 5972893719)) (node (lf 8523341883) (lf 9372026955618059157562) (lf 8523341883) (lf 8523341883)) (node (lf 6913024067) (lf 1130511271360757822) (lf 6913024067) (lf 6913024067)) (lf 3408225)) (node (node (lf 6375596059) (lf 819749697295401004) (lf 6375596059) (lf 6375596059)) (node (lf 50032947060803) (lf 1144031961552863318) (lf 50032947060803) (lf 50032947060803)) (node (lf 1144046262788341934) (lf 7969849200743446724620) (lf 1144046262788341934) (lf 1144046262788341934)) (lf 85769020735499)))) (node (node (node (node (lf 548899) (lf 1008905281637974068) (lf 548899) (lf 548899)) (node (lf 123156108083344) (lf 8486457131592242069548) (lf 123156108083344) (lf 123156108083344)) (node (lf 5436448837) (lf 8855464099248444571744) (lf 5436448837) (lf 5436448837)) (node (lf 679987) (lf 8781650059574266019860) (lf 679987) (lf 679987))) (node (node (lf 112711552868493) (lf 1080987064931844192) (lf 112711552868493) (lf 112711552868493)) (node (lf 102266259734699) (lf 954862084163272756) (lf 102266259734699) (lf 102266259734699)) (node (lf 103367511432038939215151174) (lf 134699570216972) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3195139)) (node (node (lf 86321931657363) (lf 8486322012608304431128) (lf 86321931657363) (lf 86321931657363)) (node (lf 134153036538020) (lf 8855473083357955145782) (lf 134153036538020) (lf 134153036538020)) (node (lf 14832738461) (lf 1103500666699710496) (lf 14832738461) (lf 14832738461)) (lf 3506491)) (node (node (lf 1269787) (lf 837755299711893532) (lf 1269787) (lf 1269787)) (node (lf 175926021586976) (lf 8855473095452583051340) (lf 175926021586976) (lf 175926021586976)) (node (lf 61029808136231) (lf 138002266128458) (lf 61029808136231) (lf 61029808136231)) (lf 3408249))) (node (node (node (lf 2483101701) (lf 1026920779659116598) (lf 2483101701) (lf 2483101701)) (node (lf 15369281699) (lf 1008900881645305900) (lf 15369281699) (lf 15369281699)) (node (lf 6375989323) (lf 1080990361923174502) (lf 6375989323) (lf 6375989323)) (node (lf 8523800679) (lf 6493974574551758274586) (lf 8523800679) (lf 8523800679))) (node (node (lf 253959) (lf 1117019160485757030) (lf 253959) (lf 253959)) (node (lf 97318390243469) (lf 8855446060660679245876) (lf 97318390243469) (lf 97318390243469)) (node (lf 66526426882073) (lf 1103478675661520916) (lf 66526426882073) (lf 66526426882073)) (lf 3293449)) (node (node (lf 6641530511650192507012) (lf 954846691000483864) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 450613) (lf 954865382698156090) (lf 450613) (lf 450613)) (node (lf 140202699612367) (lf 1130511269750145062) (lf 140202699612367) (lf 140202699612367)) (lf 3162443)) (node (node (lf 119857237680274) (lf 9371954881531346681884) (lf 119857237680274) (lf 119857237680274)) (node (lf 14295802051) (lf 1008922871877861460) (lf 14295802051) (lf 14295802051)) (node (lf 925803) (lf 5903633718300100444168) (lf 925803) (lf 925803)) (lf 98965106622475))) (node (node (node (lf 13221798021) (lf 1144026464598868044) (lf 13221798021) (lf 13221798021)) (node (lf 10847144907794593103878) (lf 9150666019036560490540) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 5839167571) (lf 1130488177992351752) (lf 5839167571) (lf 5839167571)) (node (lf 2105595) (lf 8191237162221244547104) (lf 2105595) (lf 2105595))) (node (node (lf 2214731785) (lf 702645111867277336) (lf 2214731785) (lf 2214731785)) (node (lf 11879702699) (lf 9372026952319524274228) (lf 11879702699) (lf 11879702699)) (node (lf 123709622493337) (lf 1130494776001740822) (lf 123709622493337) (lf 123709622493337)) (lf 3227927)) (node (node (lf 963853893275631750) (lf 8486529178191163850776) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1126004373065261226) (lf 9371954898024021098554) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 123710025179297) (lf 1130525563669954602) (lf 123710025179297) (lf 123710025179297)) (lf 3490135)) (node (node (lf 121506572230805) (lf 7896017206044386557996) (lf 121506572230805) (lf 121506572230805)) (node (lf 56630687883331) (lf 8486484176279750525014) (lf 56630687883331) (lf 56630687883331)) (node (lf 69826438291535) (lf 7010456379322219577356) (lf 69826438291535) (lf 69826438291535)) (lf 1143997877296545816))) (node (node (node (lf 10268844169) (lf 1008923970718318603) (lf 10268844169) (lf 10268844169)) (node (lf 11812520072) (lf 8486340042399976734772) (lf 11812520072) (lf 11812520072)) (node (lf 1531272257522515988) (lf 1130534357481406472) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 141304358756543) (lf 104460584615998) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 5570224147) (lf 7527082313574408159256) (lf 5570224147) (lf 5570224147)) (node (lf 16174686383) (lf 9371864823832450269238) (lf 16174686383) (lf 16174686383)) (node (lf 122610245001371) (lf 1130507970409906202) (lf 122610245001371) (lf 122610245001371)) (lf 3162407)) (node (node (lf 2214797321) (lf 6715425576528734748700) (lf 2214797321) (lf 2214797321)) (node (lf 69823216705583) (lf 8043744298613848326220) (lf 69823216705583) (lf 69823216705583)) (node (lf 15369789603) (lf 138001460625470) (lf 15369789603) (lf 15369789603)) (lf 3539297)) (node (node (lf 1318945) (lf 8043618180232095678508) (lf 1318945) (lf 1318945)) (node (lf 99739700883462732043010058) (lf 1008926170412744794) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1974385) (lf 7969669061156398088212) (lf 1974385) (lf 1974385)) (lf 1116978477548142603)))) (node (node (node (node (lf 1335429) (lf 1035926879402246196) (lf 1335429) (lf 1335429)) (node (lf 11208532131) (lf 8412679162496524402732) (lf 11208532131) (lf 11208532131)) (node (lf 121509793849485) (lf 1080987063388291168) (lf 121509793849485) (lf 121509793849485)) (node (lf 2056419) (lf 8191075027137100775446) (lf 2056419) (lf 2056419))) (node (node (lf 112711552966797) (lf 125353386131556) (lf 112711552966797) (lf 112711552966797)) (node (lf 26941055131685) (lf 8265105214304626065460) (lf 26941055131685) (lf 26941055131685)) (node (lf 122609976631447) (lf 137998105182220) (lf 122609976631447) (lf 122609976631447)) (lf 3285391)) (node (node (lf 117108525670547) (lf 9371765728147973521432) (lf 117108525670547) (lf 117108525670547)) (node (lf 1499191) (lf 1144014369366818870) (lf 1499191) (lf 1499191)) (node (lf 69825498701915) (lf 1130494776941264932) (lf 69825498701915) (lf 69825498701915)) (lf 3408193)) (node (node (lf 50031738740763) (lf 8412634117704157593628) (lf 50031738740763) (lf 50031738740763)) (node (lf 13624713411) (lf 1117004865827848268) (lf 13624713411) (lf 13624713411)) (node (lf 15503999142) (lf 16845176912) (lf 15503999142) (lf 15503999142)) (lf 3539321))) (node (node (node (lf 4630618117) (lf 1144014369970962486) (lf 4630618117) (lf 4630618117)) (node (lf 11611185285) (lf 8486529189186280128556) (lf 11611185285) (lf 11611185285)) (node (lf 7449862223) (lf 9372026979807314968678) (lf 7449862223) (lf 7449862223)) (node (lf 7986667575) (lf 8191327230915257237530) (lf 7986667575) (lf 7986667575))) (node (node (lf 1187975) (lf 136348502524010) (lf 1187975) (lf 1187975)) (node (lf 846773498580074636) (lf 1026919678201331764) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 66526963769369) (lf 134700107087892) (lf 66526963769369) (lf 66526963769369)) (lf 3293453)) (node (node (lf 7822230220957683957892) (lf 8412679151501408124952) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 991287) (lf 963872581952913466) (lf 991287) (lf 991287)) (node (lf 1144037465621446862) (lf 137999850012710) (lf 1144037465621446862) (lf 1144037465621446862)) (lf 3178833)) (node (node (lf 1286173) (lf 9150611967044938924060) (lf 1286173) (lf 1286173)) (node (lf 125908377182403) (lf 8486529211176512684116) (lf 125908377182403) (lf 125908377182403)) (node (lf 925797) (lf 6125039683181291503624) (lf 925797) (lf 925797)) (lf 125353386082315))) (node (node (node (lf 319495) (lf 1008922871206674443) (lf 319495) (lf 319495)) (node (lf 12282355879) (lf 7822239241346715402292) (lf 12282355879) (lf 12282355879)) (node (lf 14430150867) (lf 1130494775062216712) (lf 14430150867) (lf 14430150867)) (node (lf 2105565) (lf 972865487422292000) (lf 2105565) (lf 2105565))) (node (node (lf 5436088337) (lf 7527046284777389129752) (lf 5436088337) (lf 5436088337)) (node (lf 11745452199) (lf 8043618185729653817398) (lf 11745452199) (lf 11745452199)) (node (lf 16711950553) (lf 137998776188950) (lf 16711950553) (lf 16711950553)) (lf 3162395)) (node (node (lf 1253401) (lf 9371972893730832941080) (lf 1253401) (lf 1253401)) (node (lf 12685107381) (lf 9150611983537613340730) (lf 12685107381) (lf 12685107381)) (node (lf 9445746397716005191840) (lf 1130511270421233712) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3473755)) (node (node (lf 8117414157133615939724) (lf 8486313016404165951532) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 98531217821735768159698950) (lf 8486529212276024311894) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 140203907735783) (lf 7969687071156861091852) (lf 140203907735783) (lf 140203907735783)) (lf 837755296490422283))) (node (node (node (lf 221195) (lf 1080981567373705302) (lf 221195) (lf 221195)) (node (lf 58827831877675) (lf 8043699249423435006004) (lf 58827831877675) (lf 58827831877675)) (node (lf 121510599237781) (lf 1130485979237498892) (lf 121510599237781) (lf 121510599237781)) (node (lf 1153061709118423230) (lf 999906875724660804) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 10403111059) (lf 8412526029114077249560) (lf 10403111059) (lf 10403111059)) (node (lf 16174686353) (lf 963870382929657910) (lf 16174686353) (lf 16174686353)) (node (lf 9224371956933029609626) (lf 137999044706330) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3309863)) (node (node (lf 84122774184073) (lf 8486313007608072929308) (lf 84122774184073) (lf 84122774184073)) (node (lf 140200551866551) (lf 981896876067078220) (lf 140200551866551) (lf 140200551866551)) (node (lf 1876069) (lf 1130534361105285182) (lf 1876069) (lf 1876069)) (lf 3457387)) (node (node (lf 6509830173) (lf 7822338316140471222316) (lf 6509830173) (lf 6509830173)) (node (lf 120410416455883) (lf 8855464095949909688410) (lf 120410416455883) (lf 120410416455883)) (node (lf 62129856913489) (lf 7010483405318030360596) (lf 62129856913489) (lf 62129856913489)) (lf 1008900883591462956))))) (node (node (node (node (node (lf 155653) (lf 1144008872412823596) (lf 155653) (lf 155653)) (node (lf 123705863938201) (lf 8486421102795223040044) (lf 123705863938201) (lf 123705863938201)) (node (lf 119860593524939) (lf 1080983764853407834) (lf 119860593524939) (lf 119860593524939)) (node (lf 17181843694) (lf 7010555462912068419604) (lf 17181843694) (lf 17181843694))) (node (node (lf 80999653353768227677749252) (lf 119853881704459) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 90068884532267570048622602) (lf 8855355988668131672116) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 9003002017000365523092) (lf 1103473177566429196) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17249067233) (lf 8781650089261079969866) (lf 17249067233) (lf 17249067233))) (node (node (lf 46732801122323) (lf 9371756720948718764056) (lf 46732801122323) (lf 46732801122323)) (node (lf 3959840787) (lf 1008906379203444790) (lf 3959840787) (lf 3959840787)) (node (lf 14832853197) (lf 1130494776672829472) (lf 14832853197) (lf 14832853197)) (lf 3309873)) (node (node (lf 119307817394325) (lf 819740901202378780) (lf 119307817394325) (lf 119307817394325)) (node (lf 139650796044462) (lf 9150593979034708475980) (lf 139650796044462) (lf 139650796044462)) (node (lf 134155788370084) (lf 138002265882694) (lf 134155788370084) (lf 134155788370084)) (lf 3482023))) (node (node (node (lf 1335443) (lf 1116991672695062580) (lf 1335443) (lf 1335443)) (node (lf 1017906985415508131) (lf 8412697176895033917484) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 120960037978252) (lf 9371981942711529554020) (lf 120960037978252) (lf 120960037978252)) (node (lf 2007269) (lf 855766397270605846) (lf 2007269) (lf 2007269))) (node (node (lf 139275) (lf 1117018060974129252) (lf 139275) (lf 139275)) (node (lf 3288703013) (lf 8265123228703135580212) (lf 3288703013) (lf 3288703013)) (node (lf 122060220809366) (lf 1130485979774369812) (lf 122060220809366) (lf 122060220809366)) (lf 3449251)) (node (node (lf 99516071190661) (lf 8412634115505134338072) (lf 99516071190661) (lf 99516071190661)) (node (lf 65424633159703) (lf 8486421110491804434490) (lf 65424633159703) (lf 65424633159703)) (node (lf 105785658223678075989245982) (lf 1130514568150859812) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3227973)) (node (node (lf 85232590957988797898440714) (lf 954848890023739420) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1613893) (lf 8412679184486756958292) (lf 1613893) (lf 1613893)) (node (lf 66528037642343) (lf 138003608305758) (lf 66528037642343) (lf 66528037642343)) (lf 3383707))) (node (node (node (lf 11074084997) (lf 102261695397899) (lf 11074084997) (lf 11074084997)) (node (lf 99517413499013) (lf 1035922479409578028) (lf 99517413499013) (lf 99517413499013)) (node (lf 62128917192781) (lf 9372063014101892137072) (lf 62128917192781) (lf 62128917192781)) (node (lf 17181909236) (lf 855771894828744736) (lf 17181909236) (lf 17181909236))) (node (node (lf 1695919) (lf 1144046255808168048) (lf 1695919) (lf 1695919)) (node (lf 7449485359) (lf 8855473082258443518004) (lf 7449485359) (lf 7449485359)) (node (lf 136904298930391) (lf 1103503964429336596) (lf 136904298930391) (lf 136904298930391)) (lf 3260687)) (node (node (lf 84023517438318590189256710) (lf 8412697165899917639704) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 991257) (lf 8855419042361449857082) (lf 991257) (lf 991257)) (node (lf 53332689952801) (lf 1130500274902138922) (lf 53332689952801) (lf 53332689952801)) (lf 3391829)) (node (node (lf 1279039888305635348) (lf 1080949679992946716) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 14295801989) (lf 1035944469642133588) (lf 14295801989) (lf 14295801989)) (node (lf 630829) (lf 7969849198544423469064) (lf 630829) (lf 630829)) (lf 810731499300257803))) (node (node (node (lf 1122313) (lf 116555346771979) (lf 1122313) (lf 1122313)) (node (lf 11208532105) (lf 819754095341912116) (lf 11208532105) (lf 11208532105)) (node (lf 14430134467) (lf 134699301781512) (lf 14430134467) (lf 14430134467)) (node (lf 69826438225983) (lf 972868784883286054) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10805715081) (lf 8412490000317058220056) (lf 10805715081) (lf 10805715081)) (node (lf 16040583343) (lf 9150422830154240180278) (lf 16040583343) (lf 16040583343)) (node (lf 52232909840411) (lf 137998776467478) (lf 52232909840411) (lf 52232909840411)) (lf 3375389)) (node (node (lf 18143619768329) (lf 1143997876692402200) (lf 18143619768329) (lf 18143619768329)) (node (lf 12684992669) (lf 1080966172667363386) (lf 12684992669) (lf 12684992669)) (node (lf 6913040483) (lf 1130525564072607792) (lf 6913040483) (lf 6913040483)) (lf 3277151)) (node (node (lf 4228128799) (lf 6863008545114027376684) (lf 4228128799) (lf 4228128799)) (node (lf 1769608) (lf 9371981935014948159574) (lf 1769608) (lf 1769608)) (node (lf 140203773452495) (lf 7010483400919983849484) (lf 140203773452495) (lf 140203773452495)) (lf 1026906486007955484)))) (node (node (node (node (lf 548875) (lf 954862086109429812) (lf 548875) (lf 548875)) (node (lf 1008894837687255184) (lf 9371864818334892130348) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 44535388921925) (lf 9372026973210245202010) (lf 44535388921925) (lf 44535388921925)) (node (lf 17181843632) (lf 972858889278717972) (lf 17181843632) (lf 17181843632))) (node (node (lf 81000834017453136196747268) (lf 1035951068658057312) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 102816082649251) (lf 8265096207105371308084) (lf 102816082649251) (lf 102816082649251)) (node (lf 52232775720983) (lf 1130500272888872972) (lf 52232775720983) (lf 52232775720983)) (lf 1157564758855909600)) (node (node (lf 46732801187861) (lf 7896026202248525037592) (lf 46732801187861) (lf 46732801187861)) (node (lf 3557072917) (lf 9150611981338590085174) (lf 3557072917) (lf 3557072917)) (node (lf 15101304989) (lf 137999447277600) (lf 15101304989) (lf 15101304989)) (lf 3391803)) (node (node (lf 972861642219094152) (lf 8043618171436002656284) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 516129) (lf 9150611993433217990732) (lf 516129) (lf 516129)) (node (lf 61029942616135) (lf 138004682096710) (lf 61029942616135) (lf 61029942616135)) (lf 3539315))) (node (node (node (lf 1089541) (lf 963870384875814966) (lf 1089541) (lf 1089541)) (node (lf 10773348923200854310916) (lf 9150566939844758159404) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 6376005711) (lf 9150666049822886068324) (lf 6376005711) (lf 6376005711)) (node (lf 8121147495) (lf 855766399552307222) (lf 8121147495) (lf 8121147495))) (node (node (lf 647185) (lf 126450951569419) (lf 647185) (lf 647185)) (node (lf 103915460059301) (lf 8412724202890844700724) (lf 103915460059301) (lf 103915460059301)) (node (lf 48934106603545) (lf 1103473178103300116) (lf 48934106603545) (lf 48934106603545)) (lf 3211529)) (node (node (lf 117108525670533) (lf 8265096191712208519192) (lf 117108525670533) (lf 117108525670533)) (node (lf 12752183446) (lf 8265096210403906191418) (lf 12752183446) (lf 12752183446)) (node (lf 140202833862871) (lf 1130496976098770982) (lf 140202833862871) (lf 140202833862871)) (lf 3260743)) (node (node (lf 120409073885339) (lf 8486511165991677591580) (lf 120409073885339) (lf 120409073885339)) (node (lf 11953868503918561476612) (lf 981901274113589332) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 7181262891) (lf 5534689829625983565832) (lf 7181262891) (lf 7181262891)) (lf 3506559))) (node (node (node (lf 13221601413) (lf 1144016568994218042) (lf 13221601413) (lf 13221601413)) (node (lf 8412526040113556504708) (lf 1080958476085968940) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 101553901350691461298487312) (lf 1130484879457419272) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 2089211) (lf 8781505950983259668512) (lf 2089211) (lf 2089211))) (node (node (lf 2214731789) (lf 6715317487938654404632) (lf 2214731789) (lf 2214731789)) (node (lf 4228243495) (lf 1116991671688314932) (lf 4228243495) (lf 4228243495)) (node (lf 136903762043033) (lf 1130488178931875862) (lf 136903762043033) (lf 136903762043033)) (lf 3195157)) (node (node (lf 118209782161559) (lf 1008889886529028120) (lf 118209782161559) (lf 118209782161559)) (node (lf 1414164371814563866) (lf 8486511182484352008250) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 12986944728738332016672) (lf 1130514568553513002) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3359063)) (node (node (lf 88521223397525) (lf 6715425585324827770924) (lf 88521223397525) (lf 88521223397525)) (node (lf 125907840311429) (lf 1117009263874359380) (lf 125907840311429) (lf 125907840311429)) (node (lf 69826572574823) (lf 7010429357724455305228) (lf 69826572574823) (lf 69826572574823)) (lf 981868290710913048))) (node (node (node (lf 1188963496839159814) (lf 1144030862645379156) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 11812520100) (lf 8043618184630142189620) (lf 11812520100) (lf 11812520100)) (node (lf 8043744303020015894674) (lf 1103503963624030216) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1720444884026638398) (lf 7969849220534656024624) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 1543675923) (lf 9150359763266782461976) (lf 1543675923) (lf 1543675923)) (node (lf 11216124826914795126800) (lf 8486421108292781178934) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1558295504352788506) (lf 1130494776270176282) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3490077)) (node (node (lf 18143619751945) (lf 8486276978811053899804) (lf 18143619751945) (lf 18143619751945)) (node (lf 8523341879) (lf 9372062984415078187066) (lf 8523341879) (lf 8523341879)) (node (lf 6913024035) (lf 138001460543550) (lf 6913024035) (lf 6913024035)) (lf 3440993)) (node (node (lf 4228112407) (lf 9150404810258172526636) (lf 4228112407) (lf 4228112407)) (node (lf 58829979623499) (lf 9150666042126304673878) (lf 58829979623499) (lf 58829979623499)) (node (lf 1080995317645164718) (lf 855760901994168332) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 1080949681536499740)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008905279020367883) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1335331) (lf 954857686116761644) (lf 1335331) (lf 1335331)) (node (lf 44535388872717) (lf 9150612004428334268512) (lf 44535388872717) (lf 44535388872717)) (node (lf 1666396739890462770) (lf 6125039690877872898070) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 95118293049477) (lf 1117015861950873696) (lf 95118293049477) (lf 95118293049477)) (node (lf 102266125508770) (lf 8855392017465150701620) (lf 102266125508770) (lf 102266125508770)) (node (lf 103367511432038939215151126) (lf 137998105100300) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3219847)) (node (node (lf 99516071190675) (lf 819738702179123224) (lf 99516071190675) (lf 99516071190675)) (node (lf 134153036538004) (lf 9371981917422762115126) (lf 134153036538004) (lf 134153036538004)) (node (lf 8265136760400524181660) (lf 1103503965234642976) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3522875)) (node (node (lf 32437673631771) (lf 8855274910680699322396) (lf 32437673631771) (lf 32437673631771)) (node (lf 1597507) (lf 9150621000632472748108) (lf 1597507) (lf 1597507)) (node (lf 108203214782563847118798886) (lf 1130534361910591562) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3424633))) (node (node (node (lf 4630585349) (lf 1035927978913873974) (lf 4630585349) (lf 4630585349)) (node (lf 125905692565667) (lf 8855446056262632734764) (lf 125905692565667) (lf 125905692565667)) (node (lf 7449731147) (lf 1117019159479009382) (lf 7449731147) (lf 7449731147)) (node (lf 8523800663) (lf 7010483408616565243930) (lf 8523800663) (lf 8523800663))) (node (node (lf 385055) (lf 1144040757645852683) (lf 385055) (lf 385055)) (node (lf 846773498580123812) (lf 9150593965840568942644) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 66526963769429) (lf 1130500273425743892) (lf 66526963769429) (lf 66526963769429)) (lf 3178765)) (node (node (lf 7822122132367603810436) (lf 9150539907251877609496) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 3691421721) (lf 8855392020763685584954) (lf 3691421721) (lf 3691421721)) (node (lf 140202699579599) (lf 137999849930790) (lf 140202699579599) (lf 140202699579599)) (lf 3195211)) (node (node (lf 119859250954395) (lf 8486529180390187106332) (lf 119859250954395) (lf 119859250954395)) (node (lf 15369543875) (lf 8855446078252865290324) (lf 15369543875) (lf 15369543875)) (node (lf 876645) (lf 7010438362724686807048) (lf 876645) (lf 876645)) (lf 116557292929035))) (node (node (node (lf 1105927) (lf 963886877550231636) (lf 1105927) (lf 1105927)) (node (lf 10847144912193109417990) (lf 9372062976718496792620) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 6107603027) (lf 1130491476527284232) (lf 6107603027) (lf 6107603027)) (node (lf 2056413) (lf 972865486348484640) (lf 2056413) (lf 2056413))) (node (node (lf 3288473609) (lf 9150287705672744402968) (lf 3288473609) (lf 3288473609)) (node (lf 11879702695) (lf 9372062981116543303732) (lf 11879702695) (lf 11879702695)) (node (lf 16711885013) (lf 1130496975025029142) (lf 16711885013) (lf 16711885013)) (lf 3277079)) (node (node (lf 7896026202252887867526) (lf 1026904285038542872) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1126004373065261210) (lf 8486529196882861523002) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 123709890961569) (lf 138000118644778) (lf 123709890961569) (lf 123709890961569)) (lf 3359067)) (node (node (lf 88521223348365) (lf 8043591158634331406380) (lf 88521223348365) (lf 88521223348365)) (node (lf 12027664488512300269574) (lf 9371927891819419615318) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 110621361578709332567638062) (lf 7231817308207136849932) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 810733703893778460))) (node (node (node (lf 1187977) (lf 1035945571099918422) (lf 1187977) (lf 1187977)) (node (lf 11812503688) (lf 837768493851426868) (lf 11812503688) (lf 11812503688)) (node (lf 12544182333624451366932) (lf 1103463281961631756) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 140203773386943) (lf 1071961172301447230) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 10134659219) (lf 7822230218754297856024) (lf 10134659219) (lf 10134659219)) (node (lf 11879686289) (lf 8265096208204882935862) (lf 11879686289) (lf 11879686289)) (node (lf 120410684874907) (lf 1130511268944838682) (lf 120410684874907) (lf 120410684874907)) (lf 3211559)) (node (node (lf 5972959257) (lf 7527082315773431414812) (lf 5972959257) (lf 5972959257)) (node (lf 69823216705567) (lf 8412679180088710447180) (lf 69823216705567) (lf 69823216705567)) (node (lf 15504007363) (lf 1130522266477199422) (lf 15504007363) (lf 15504007363)) (lf 3391845)) (node (node (lf 2214846493) (lf 8412553061706957799468) (lf 2214846493) (lf 2214846493)) (node (lf 99740291179273090748661770) (lf 9371954915616207143002) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7584211049) (lf 8191029990041315360788) (lf 7584211049) (lf 7584211049)) (lf 819749699241558060)))) (node (node (node (node (lf 1597573) (lf 98965107064884) (lf 1597573) (lf 1597573)) (node (lf 11476967587) (lf 8486466138791496826924) (lf 11476967587) (lf 11476967587)) (node (lf 120960038027460) (lf 1117015860944126048) (lf 120960038027460) (lf 120960038027460)) (node (lf 2056403) (lf 720658410730946582) (lf 2056403) (lf 2056403))) (node (node (lf 774704907479523460) (lf 125351439925259) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 26941055131661) (lf 8412679166894570913844) (lf 26941055131661) (lf 26941055131661)) (node (lf 122060287959250) (lf 1103503963892465676) (lf 122060287959250) (lf 122060287959250)) (lf 3293443)) (node (node (lf 117110136283283) (lf 8043618169236979400728) (lf 117110136283283) (lf 117110136283283)) (node (lf 4228309031) (lf 9150666024534118629430) (lf 4228309031) (lf 4228309031)) (node (lf 69825498701911) (lf 1130496975964553252) (lf 69825498701911) (lf 69825498701911)) (lf 3522881)) (node (node (lf 50031738707987) (lf 8486421093999130017820) (lf 50031738707987) (lf 50031738707987)) (node (lf 14161584323) (lf 1144026463994724428) (lf 14161584323) (lf 14161584323)) (node (lf 15973802150) (lf 138004682096720) (lf 15973802150) (lf 15973802150)) (lf 3187075))) (node (node (node (lf 2483200005) (lf 954865381221548043) (lf 2483200005) (lf 2483200005)) (node (lf 15369347237) (lf 1026915280154820652) (lf 15369347237) (lf 15369347237)) (node (lf 14966972619) (lf 9372063008604333998182) (lf 14966972619) (lf 14966972619)) (node (lf 2039929) (lf 7010510433512864399392) (lf 2039929) (lf 2039929))) (node (node (lf 1433745) (lf 136347495776267) (lf 1433745) (lf 1433745)) (node (lf 1433647) (lf 8855464075059188760628) (lf 1433647) (lf 1433647)) (node (lf 14564384981) (lf 137998641971220) (lf 14564384981) (lf 14564384981)) (lf 3326221)) (node (node (lf 7822230220957885309060) (lf 963853890255241240) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 8120623129) (lf 9371909862027747311674) (lf 8120623129) (lf 8120623129)) (node (lf 1144036915530088654) (lf 1130522264866586662) (lf 1144036915530088654) (lf 1144036915530088654)) (lf 3211601)) (node (node (lf 18143888236565) (lf 9371972895929856196636) (lf 18143888236565) (lf 18143888236565)) (node (lf 14295867589) (lf 1026937270387376212) (lf 14295867589) (lf 14295867589)) (node (lf 925773) (lf 7010483398720960593928) (lf 925773) (lf 925773)) (lf 9060565003))) (node (node (node (lf 581639) (lf 1026937272333533268) (lf 581639) (lf 581639)) (node (lf 15503581351) (lf 7896026217641687826484) (lf 15503581351) (lf 15503581351)) (node (lf 14698586323) (lf 1130496974085505032) (lf 14698586323) (lf 14698586323)) (node (lf 2105533) (lf 999887085186564128) (lf 2105533) (lf 2105533))) (node (node (lf 5436219409) (lf 7822194189957278826520) (lf 5436219409) (lf 5436219409)) (node (lf 12819226795) (lf 8412553067204515938358) (lf 12819226795) (lf 12819226795)) (node (lf 15101272217) (lf 1130514567211335702) (lf 15101272217) (lf 15101272217)) (lf 3195163)) (node (node (lf 18143619768341) (lf 1035911484293300248) (lf 18143619768341) (lf 18143619768341)) (node (lf 12685107373) (lf 9371972912422530613306) (lf 12685107373) (lf 12685107373)) (node (lf 1153045214564941984) (lf 138000521019440) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3490139)) (node (node (lf 8117414155484147122316) (lf 810742498040643628) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 14564237449) (lf 1026938369899003990) (lf 14564237449) (lf 14564237449)) (node (lf 132507192058063) (lf 8191048000041778364428) (lf 132507192058063) (lf 132507192058063)) (lf 954848891969896476))) (node (node (node (lf 352267) (lf 1117010364392734806) (lf 352267) (lf 352267)) (node (lf 58827831894059) (lf 8265060178308352278580) (lf 58827831894059) (lf 58827831894059)) (node (lf 119311307415701) (lf 1130488178260787212) (lf 119311307415701) (lf 119311307415701)) (node (lf 9445881521099197104318) (lf 8191327254005001420868) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 14161207443) (lf 8486313005409049673752) (lf 14161207443) (lf 14161207443)) (node (lf 1080961229026328720) (lf 9371909859828724056118) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 9224362949183415074970) (lf 1130525562596212762) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3162411)) (node (node (lf 119307280507029) (lf 810733701947621404) (lf 119307280507029) (lf 119307280507029)) (node (lf 140200551866543) (lf 9150566957436944203852) (lf 140200551866543) (lf 140200551866543)) (node (lf 7047258181) (lf 138001863196740) (lf 7047258181) (lf 7047258181)) (lf 3506539)) (node (node (lf 53328528744465) (lf 7896125292435443646508) (lf 53328528744465) (lf 53328528744465)) (node (lf 120410282221763) (lf 9150612001129799385178) (lf 120410282221763) (lf 120410282221763)) (node (lf 62129856913457) (lf 720657309608706068) (lf 62129856913457) (lf 62129856913457)) (lf 1026915282100977708))))) (node (node (node (node (node (lf 286725) (lf 819754097288069172) (lf 286725) (lf 286725)) (node (lf 123705863938193) (lf 918828889097732140) (lf 123705863938193) (lf 123705863938193)) (node (lf 119860459299010) (lf 1117012562409242714) (lf 119860459299010) (lf 119860459299010)) (node (lf 140753663541424) (lf 855765300040679444) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 81000833945388945089052676) (lf 1117012563415990362) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 90068884532267569981440010) (lf 9150503893848021368884) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 9003002018649834291348) (lf 1130494775330652172) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 17249018097) (lf 999917870841004112) (lf 17249018097) (lf 17249018097))) (node (node (lf 29139004497941) (lf 6863008534118911098904) (lf 29139004497941) (lf 29139004497941)) (node (lf 1482805) (lf 9150593966940080570422) (lf 1482805) (lf 1482805)) (node (lf 14832853149) (lf 1130496975696117792) (lf 14832853149) (lf 14832853149)) (lf 3375413)) (node (node (lf 720660063086346376) (lf 9150404801462079504412) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 139650796011694) (lf 8486529206778466173004) (lf 139650796011694) (lf 139650796011694)) (node (lf 1099004218327990436) (lf 16844980294) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3359091))) (node (node (node (lf 1597587) (lf 1144013270459334708) (lf 1597587) (lf 1597587)) (node (lf 1351717) (lf 8486484153190006341676) (lf 1351717) (lf 1351717)) (node (lf 1695823) (lf 1080989262411546724) (lf 1695823) (lf 1695823)) (node (lf 2007253) (lf 855766397941694486) (lf 2007253) (lf 2007253))) (node (node (lf 139271) (lf 1117018059967332363) (lf 139271) (lf 139271)) (node (lf 97318390292645) (lf 8412697181293080428596) (lf 97318390292645) (lf 97318390292645)) (node (lf 1777753) (lf 1130488178797658132) (lf 1777753) (lf 1777753)) (lf 3514795)) (node (node (lf 117108257235077) (lf 8855355973274968883224) (lf 117108257235077) (lf 117108257235077)) (node (lf 105015642742935) (lf 918836585679126586) (lf 105015642742935) (lf 105015642742935)) (node (lf 123710025195735) (lf 137999715794980) (lf 123710025195735) (lf 123710025195735)) (lf 3162439)) (node (node (lf 85232590957989897410068490) (lf 963856089278496796) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 55531042021443) (lf 963886875604074580) (lf 55531042021443) (lf 55531042021443)) (node (lf 66528037642341) (lf 1130534363252768862) (lf 66528037642341) (lf 66528037642341)) (lf 3408255))) (node (node (node (lf 13221568645) (lf 1080966172666970123) (lf 13221568645) (lf 13221568645)) (node (lf 125906229502117) (lf 8855473077860397006892) (lf 125906229502117) (lf 125906229502117)) (node (lf 12396716473473078771788) (lf 1103458883646619656) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 140754200461528) (lf 855771895499833376) (lf 140754200461528) (lf 140754200461528))) (node (node (lf 113261375783046) (lf 1144050653854679160) (lf 113261375783046) (lf 113261375783046)) (node (lf 3154468903) (lf 9150620987438333214772) (lf 3154468903) (lf 3154468903)) (node (lf 123709622509721) (lf 1130525562193559572) (lf 123709622509721) (lf 123709622509721)) (lf 3293455)) (node (node (lf 84023517546404981246148614) (lf 9371927857734559154200) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 34638576050203) (lf 9150566947541339553850) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332287299617) (lf 1130507971483648042) (lf 53332287299617) (lf 53332287299617)) (lf 3424597)) (node (node (lf 1279039888305635340) (lf 1116978477548781596) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 15369543813) (lf 8855473099850629562452) (lf 15369543813) (lf 15369543813)) (node (lf 1957999) (lf 999873890375745544) (lf 1957999) (lf 1957999)) (lf 819738704125280280))) (node (node (node (lf 9739988966106397196292) (lf 1080980467862077524) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11879637129) (lf 8855256909476329340980) (lf 11879637129) (lf 11879637129)) (node (lf 14430134419) (lf 137997836664840) (lf 14430134419) (lf 14430134419)) (node (lf 1720444884563640414) (lf 999890383050244134) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 11879456905) (lf 8486276976612030644248) (lf 11879456905) (lf 11879456905)) (node (lf 8781505959783715651750) (lf 9371783759039157452854) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1558297154224275530) (lf 1130534358420930582) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3391773)) (node (node (lf 2214797335) (lf 9150666008041444212760) (lf 2214797335) (lf 2214797335)) (node (lf 1564735) (lf 1116994970223198266) (lf 1564735) (lf 1564735)) (node (lf 6778806307) (lf 138000521297968) (lf 6778806307) (lf 6778806307)) (lf 3318163)) (node (node (lf 2080595991) (lf 7527091331768779194412) (lf 2080595991) (lf 2080595991)) (node (lf 14497120392) (lf 1080981565830152278) (lf 14497120392) (lf 14497120392)) (node (lf 140203773452463) (lf 7231979437793722482700) (lf 140203773452463) (lf 140203773452463)) (lf 1026906483658555403)))) (node (node (node (node (lf 286739) (lf 963869285364187188) (lf 286739) (lf 286739)) (node (lf 123156108116120) (lf 8265096202707324796972) (lf 123156108116120) (lf 123156108116120)) (node (lf 5436448843) (lf 8486529217773582450784) (lf 5436448843) (lf 5436448843)) (node (lf 974931) (lf 999880487445594132) (lf 974931) (lf 974931))) (node (node (lf 95118293082253) (lf 123154362876000) (lf 95118293082253) (lf 95118293082253)) (node (lf 837765199746654370) (lf 8412670159695316156468) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 48934106488855) (lf 1103486371706159116) (lf 48934106488855) (lf 48934106488855)) (lf 3162371)) (node (node (lf 46732801122309) (lf 8264961083723387158552) (lf 46732801122309) (lf 46732801122309)) (node (lf 1387137825643986964) (lf 9371972910223507357750) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14832804045) (lf 1130514567882424352) (lf 14832804045) (lf 14832804045)) (lf 3440955)) (node (node (lf 972865490711134344) (lf 8264979100320919928860) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 4228259873) (lf 9371972922318135263308) (lf 4228259873) (lf 4228259873)) (node (lf 61029942616103) (lf 138002265931850) (lf 61029942616103) (lf 61029942616103)) (lf 3252619))) (node (node (node (lf 872488965) (lf 981884783385329718) (lf 872488965) (lf 872488965)) (node (lf 11611185315) (lf 8412724198492798189612) (lf 11611185315) (lf 11611185315)) (node (lf 7449747535) (lf 9372026978707803340900) (lf 7449747535) (lf 7449747535)) (node (lf 8121147479) (lf 8781505945485701529622) (lf 8121147479) (lf 8121147479))) (node (node (lf 253963) (lf 1080990363466727526) (lf 253963) (lf 253963)) (node (lf 95119232770189) (lf 8486511179185817124916) (lf 95119232770189) (lf 95119232770189)) (node (lf 66526963769431) (lf 1130494775867523092) (lf 66526963769431) (lf 66526963769431)) (lf 3227913)) (node (node (lf 117110136348821) (lf 8412670144302153367576) (lf 117110136348821) (lf 117110136348821)) (node (lf 12282282134) (lf 8412670162993851039802) (lf 12282282134) (lf 12282282134)) (node (lf 140202833862863) (lf 1130500274633703462) (lf 140202833862863) (lf 140202833862863)) (lf 3293511)) (node (node (lf 120409073868947) (lf 1008892085552283676) (lf 120409073868947) (lf 120409073868947)) (node (lf 11953940561512599404548) (lf 8412724220483030745172) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 61030076604459) (lf 5903624711100845686792) (lf 61030076604459) (lf 61030076604459)) (lf 3539327))) (node (node (node (lf 11074183301) (lf 954875280248963148) (lf 11074183301) (lf 11074183301)) (node (lf 1368103) (lf 1116987273641803820) (lf 1368103) (lf 1368103)) (node (lf 12396716473473078771728) (lf 1103464381204840456) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 2056411) (lf 882793493264105504) (lf 2056411) (lf 2056411))) (node (node (lf 3288473613) (lf 8264843990133075312664) (lf 3288473613) (lf 3288473613)) (node (lf 7449468967) (lf 1144013269855191092) (lf 7449468967) (lf 7449468967)) (node (lf 15101272277) (lf 1130491477466808342) (lf 15101272277) (lf 15101272277)) (lf 3162391)) (node (node (lf 118209782145171) (lf 9150593950447406153752) (lf 118209782145171) (lf 118209782145171)) (node (lf 1414162721943142426) (lf 1008908578226700346) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1585320401054597152) (lf 138000118448170) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3408215)) (node (node (lf 88521223397517) (lf 7527082324569524437036) (lf 88521223397517) (lf 88521223397517)) (node (lf 125908377182341) (lf 1144030862041235540) (lf 125908377182341) (lf 125908377182341)) (node (lf 69826438324327) (lf 5682272791614206427148) (lf 69826438324327) (lf 69826438324327)) (lf 1008889888475185176))) (node (node (node (lf 1122437) (lf 981902375571374166) (lf 1122437) (lf 1122437)) (node (lf 96768164659336) (lf 8264979113515059462196) (lf 96768164659336) (lf 96768164659336)) (node (lf 48933972254741) (lf 1130525561388253192) (lf 48933972254741) (lf 48933972254741)) (node (lf 141304358887647) (lf 8781505959779352690736) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 1812111379) (lf 9371720692151699734552) (lf 1812111379) (lf 1812111379)) (node (lf 11879702701) (lf 918834386655871030) (lf 11879702701) (lf 11879702701)) (node (lf 12765570287405265141786) (lf 1130496975293464602) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3522845)) (node (node (lf 2214797333) (lf 774704904928591900) (lf 2214797333) (lf 2214797333)) (node (lf 8523341855) (lf 8412670172889455689804) (lf 8523341855) (lf 8523341855)) (node (lf 15504023779) (lf 1130514569895690302) (lf 15504023779) (lf 15504023779)) (lf 3490145)) (node (node (lf 6375596055) (lf 9371765739143089799212) (lf 6375596055) (lf 6375596055)) (node (lf 58829979639883) (lf 9372026971011221946454) (lf 58829979639883) (lf 58829979639883)) (node (lf 1144046262788145326) (lf 8191327223218675843084) (lf 1144046262788145326) (lf 1144046262788145326)) (lf 1080949679992307723)))) (node (node (node (node (lf 1106053) (lf 1026919680147488820) (lf 1106053) (lf 1106053)) (node (lf 2617548835) (lf 9150539918246993887276) (lf 2617548835) (lf 2617548835)) (node (lf 121509793849541) (lf 1035951066711900256) (lf 121509793849541) (lf 121509793849541)) (node (lf 2056437) (lf 7010483406417541988374) (lf 2056437) (lf 2056437))) (node (node (lf 112710479093893) (lf 1144037459715145824) (lf 112710479093893) (lf 112710479093893)) (node (lf 102266259726498) (lf 9371900851529957670964) (lf 102266259726498) (lf 102266259726498)) (node (lf 122610110882003) (lf 1130514566540247052) (lf 122610110882003) (lf 122610110882003)) (lf 3227907)) (node (node (lf 117108257235091) (lf 8855256894083166552088) (lf 117108257235091) (lf 117108257235091)) (node (lf 134152566636692) (lf 1080963973644107830) (lf 134152566636692) (lf 134152566636692)) (node (lf 1826911) (lf 1130525562998865952) (lf 1826911) (lf 1826911)) (lf 3277119)) (node (node (lf 50029725442067) (lf 9371783744745506291740) (lf 50029725442067) (lf 50029725442067)) (node (lf 4765294659) (lf 9371981929517390020684) (lf 4765294659) (lf 4765294659)) (node (lf 15973802210) (lf 138003205521488) (lf 15973802210) (lf 15973802210)) (lf 3449251))) (node (node (node (lf 1409392645) (lf 100064618692662) (lf 1409392645) (lf 1409392645)) (node (lf 125906229436579) (lf 9150593961442522431532) (lf 125906229436579) (lf 125906229436579)) (node (lf 6375989319) (lf 1144040757645885542) (lf 6375989319) (lf 6375989319)) (node (lf 8523800631) (lf 7231979445490303877146) (lf 8523800631) (lf 8523800631))) (node (node (lf 647199) (lf 131950455947370) (lf 647199) (lf 647199)) (node (lf 846773498580123788) (lf 9371954894725486215220) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 53332287332377) (lf 1103486372243030036) (lf 53332287332377) (lf 53332287332377)) (lf 3195149)) (node (node (lf 7822230220957885309074) (lf 8043744270026546003992) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 8120623157) (lf 8043744288718243676218) (lf 8120623157) (lf 8120623157)) (node (lf 1144037465621479638) (lf 1130514568285077542) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3244363)) (node (node (lf 981886983818403986) (lf 1026906484061798428) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 117111747289283) (lf 9150593983432754987092) (lf 117111747289283) (lf 117111747289283)) (node (lf 876621) (lf 7969669054559328321544) (lf 876621) (lf 876621)) (lf 117656804573195))) (node (node (node (lf 73735) (lf 1008922871206674439) (lf 73735) (lf 73735)) (node (lf 88859811120685952352403462) (lf 6863008549512073887796) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 6107619411) (lf 1130493675550572552) (lf 6107619411) (lf 6107619411)) (node (lf 2056381) (lf 999887084515360800) (lf 2056381) (lf 2056381))) (node (node (lf 5435957257) (lf 6641602569237720039448) (lf 5435957257) (lf 5435957257)) (node (lf 12819243183) (lf 7527109351664846848054) (lf 12819243183) (lf 12819243183)) (node (lf 14564368537) (lf 1130500273559961622) (lf 14564368537) (lf 14564368537)) (lf 3293463)) (node (node (lf 963870386017198214) (lf 8855464059666025971736) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 1126003273486385306) (lf 1026922976736215098) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 1153045214564942040) (lf 1130534359763107882) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3391835)) (node (node (lf 103914654638221) (lf 8264952087519248678956) (lf 103914654638221) (lf 103914654638221)) (node (lf 12027736546106338197510) (lf 8412724221582542372950) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 110621361578709332299202606) (lf 693631313126834188) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 810733698323546123))) (node (node (node (lf 1253513) (lf 1035945568885194763) (lf 1253513) (lf 1253513)) (node (lf 1400875) (lf 8855274923874838855732) (lf 1400875) (lf 1400875)) (node (lf 1531270608053633044) (lf 1130484879725854732) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1153061709118554334) (lf 972881980096708670) (lf 1153061709118554334) (lf 1153061709118554334))) (node (node (lf 10403094675) (lf 7896017195049270280216) (lf 10403094675) (lf 10403094675)) (node (lf 16174686381) (lf 954863183674900534) (lf 16174686381) (lf 16174686381)) (node (lf 9224371956933029675210) (lf 137999044624410) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3227943)) (node (node (lf 5972893705) (lf 8264952078723155656732) (lf 5972893705) (lf 5972893705)) (node (lf 96114251522628260181950494) (lf 963882477557563468) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 15504007331) (lf 1130525565012131902) (lf 15504007331) (lf 15504007331)) (lf 3457383)) (node (node (lf 2214830105) (lf 837764095804915756) (lf 2214830105) (lf 2214830105)) (node (lf 99740291233317385788735498) (lf 8486529214475047567450) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7584211025) (lf 7010456383720266088468) (lf 7584211025) (lf 7584211025)) (lf 918828891043889196)))) (node (node (node (node (lf 1204359) (lf 98963160465419) (lf 1204359) (lf 1204359)) (node (lf 15235063971) (lf 963864885371519020) (lf 15235063971) (lf 15235063971)) (node (lf 112713499443340) (lf 1144037459111002208) (lf 112713499443340) (lf 112713499443340)) (node (lf 1859795) (lf 8781370837496880168982) (lf 1859795) (lf 1859795))) (node (node (lf 918820095555379332) (lf 1080989263955099748) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 3288703019) (lf 8486466143189543338036) (lf 3288703019) (lf 3288703019)) (node (lf 999917878962176150) (lf 1130525561656688652) (lf 999917878962176150) (lf 999917878962176150)) (lf 3318163)) (node (node (lf 86321931657349) (lf 8412553050711841521688) (lf 86321931657349) (lf 86321931657349)) (node (lf 4228309015) (lf 9372026953419035902006) (lf 4228309015) (lf 4228309015)) (node (lf 69825364451415) (lf 1130500274499485732) (lf 69825364451415) (lf 69825364451415)) (lf 3547567)) (node (node (lf 85231410240267290920763402) (lf 918820093004709916) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 15235326147) (lf 9150666036628746534988) (lf 15235326147) (lf 15235326147)) (node (lf 130857387704486) (lf 1103503968992739416) (lf 130857387704486) (lf 130857387704486)) (lf 3219847))) (node (node (node (lf 4630683653) (lf 1008908577555300359) (lf 4630683653) (lf 4630683653)) (node (lf 12148056197) (lf 8855464070661142249516) (lf 12148056197) (lf 12148056197)) (node (lf 16040714443) (lf 1117024657037197418) (lf 16040714443) (lf 16040714443)) (node (lf 8121032793) (lf 7010555469509138186272) (lf 8121032793) (lf 8121032793))) (node (node (lf 1695889) (lf 139647037456490) (lf 1695889) (lf 1695889)) (node (lf 3288719403) (lf 9150611980239078457396) (lf 3288719403) (lf 3288719403)) (node (lf 136903762043093) (lf 1130514567077117972) (lf 136903762043093) (lf 136903762043093)) (lf 3162383)) (node (node (lf 1237015) (lf 9150548914451132366872) (lf 1237015) (lf 1237015)) (node (lf 434201) (lf 8265123232001670463546) (lf 434201) (lf 434201)) (node (lf 1843297) (lf 1130525563401519142) (lf 1843297) (lf 1843297)) (lf 3244369)) (node (node (lf 18143888236557) (lf 1035913683316555804) (lf 18143888236557) (lf 18143888236557)) (node (lf 15369609413) (lf 8855464092651374805076) (lf 15369609413) (lf 15369609413)) (node (lf 925741) (lf 720650711867850760) (lf 925741) (lf 925741)) (lf 702645113813434392))) (node (node (node (lf 1122439) (lf 1026937269984591883) (lf 1122439) (lf 1122439)) (node (lf 15503646887) (lf 8264961099116549947444) (lf 15503646887) (lf 15503646887)) (node (lf 14295916739) (lf 1130500272620437512) (lf 14295916739) (lf 14295916739)) (node (lf 1810621) (lf 8781650066171335786528) (lf 1810621) (lf 1810621))) (node (node (lf 9731940489) (lf 7895981166252251250712) (lf 9731940489) (lf 9731940489)) (node (lf 16040452267) (lf 8486340043499488362550) (lf 16040452267) (lf 16040452267)) (node (lf 136904298930329) (lf 134700241387542) (lf 136904298930329) (lf 136904298930329)) (lf 3244315)) (node (node (lf 13745439023113) (lf 8855473066865280729112) (lf 13745439023113) (lf 13745439023113)) (node (lf 12685107357) (lf 1035930175990972474) (lf 12685107357) (lf 12685107357)) (node (lf 1153045214564909216) (lf 1130514568956166192) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3539291)) (node (node (lf 8117414157133615890572) (lf 8855247897879028072492) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1769668) (lf 8855464093750886432854) (lf 1769668) (lf 1769668)) (node (lf 132507192058031) (lf 693631315408535564) (lf 132507192058031) (lf 132507192058031)) (lf 954848888546885643))) (node (node (node (lf 614411) (lf 1144031962157006934) (lf 614411) (lf 614411)) (node (lf 58827831861283) (lf 8412634130898297126964) (lf 58827831861283) (lf 58827831861283)) (node (lf 9003002018649834406084) (lf 1103469879031496716) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1148555359906676926) (lf 122052099571782) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 14161240211) (lf 810731502924365848) (lf 14161240211) (lf 14161240211)) (node (lf 3959857203) (lf 8486484158687564480566) (lf 3959857203) (lf 3959857203)) (node (lf 9224371956382669815962) (lf 137999044902938) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3195179)) (node (node (lf 88520954929289) (lf 6863008536317934354460) (lf 88520954929289) (lf 88520954929289)) (node (lf 140200551833775) (lf 9371927886321861476428) (lf 140200551833775) (lf 140200551833775)) (node (lf 6778560549) (lf 138001863278660) (lf 6778560549) (lf 6778560549)) (lf 3539307)) (node (node (lf 6509830169) (lf 8043699245025388494892) (lf 6509830169) (lf 6509830169)) (node (lf 120410416439491) (lf 1035947768177016922) (lf 120410416439491) (lf 120410416439491)) (node (lf 62129856716849) (lf 7969714097152671875092) (lf 62129856716849) (lf 62129856716849)) (lf 1035922479140667403))))) (node (node (node (node (node (lf 548869) (lf 837768490630152203) (lf 548869) (lf 548869)) (node (lf 123705863905425) (lf 8855355984270085161004) (lf 123705863905425) (lf 123705863905425)) (node (lf 119860593516738) (lf 1144034160576118874) (lf 119860593516738) (lf 119860593516738)) (node (lf 16175186096) (lf 8781505944386189901844) (lf 16175186096) (lf 16175186096))) (node (node (lf 81000834017446539126980612) (lf 1144034161180262490) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 102816082665643) (lf 9371864822732938641460) (lf 102816082665643) (lf 102816082665643)) (node (lf 1761367) (lf 1130496974353940492) (lf 1761367) (lf 1761367)) (node (lf 17249018081) (lf 122052770775120) (lf 17249018081) (lf 17249018081))) (node (node (lf 46731190542357) (lf 7527091320773662916632) (lf 46731190542357) (lf 46731190542357)) (node (lf 3557187621) (lf 1026920777712959542) (lf 3557187621) (lf 3557187621)) (node (lf 15101305045) (lf 1130500274231050272) (lf 15101305045) (lf 15101305045)) (lf 3424565)) (node (node (lf 7969714099905612644488) (lf 9371765730346996776988) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1144019321196298414) (lf 1026932872340865100) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 134155788124324) (lf 138003608223814) (lf 134155788124324) (lf 134155788124324)) (lf 3391859))) (node (node (node (lf 1597603) (lf 1144013269854748683) (lf 1597603) (lf 1597603)) (node (lf 55528894341157) (lf 981879283881033772) (lf 55528894341157) (lf 55528894341157)) (node (lf 5436465227) (lf 1117018059967381604) (lf 5436465227) (lf 5436465227)) (node (lf 2007221) (lf 7969849206241004863510) (lf 2007221) (lf 2007221))) (node (node (lf 253969) (lf 1144039658134208523) (lf 253969) (lf 253969)) (node (lf 103915728511147) (lf 981883681927544884) (lf 103915728511147) (lf 103915728511147)) (node (lf 53332287348821) (lf 1103469879568367636) (lf 53332287348821) (lf 53332287348821)) (lf 3383707)) (node (node (lf 117110136316053) (lf 9150503878454858579992) (lf 117110136316053) (lf 117110136316053)) (node (lf 104465886920854) (lf 9150503897146556252218) (lf 104465886920854) (lf 104465886920854)) (node (lf 140202833862875) (lf 1130525563267301412) (lf 140202833862875) (lf 140202833862875)) (lf 3211591)) (node (node (lf 102814874558611) (lf 981870487788011548) (lf 102814874558611) (lf 102814874558611)) (node (lf 55531042086981) (lf 9150548947436481200212) (lf 55531042086981) (lf 55531042086981)) (node (lf 7449960523) (lf 138004682096744) (lf 7449960523) (lf 7449960523)) (lf 3441023))) (node (node (node (lf 10000375941) (lf 1116994971229945914) (lf 10000375941) (lf 10000375941)) (node (lf 125905692565637) (lf 9150620983040286703660) (lf 125905692565637) (lf 125905692565637)) (node (lf 12396644407632502292496) (lf 1130480481410842632) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 16712106200) (lf 7969849211738563002400) (lf 16712106200) (lf 16712106200))) (node (node (lf 1187857) (lf 1144050653250650123) (lf 1187857) (lf 1187857)) (node (lf 4228243499) (lf 9371981916323250487348) (lf 4228243499) (lf 4228243499)) (node (lf 16711885015) (lf 1103512760522489876) (lf 16711885015) (lf 16711885015)) (lf 3326223)) (node (node (lf 84023517546408279781031942) (lf 8412724187497681911832) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1414164371814629418) (lf 9371927876426256826426) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1585320401457315920) (lf 1130511270018580522) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3490133)) (node (node (lf 1279038238836817932) (lf 1144000075715657756) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 125908377247941) (lf 9371981933915436531796) (lf 125908377247941) (lf 125908377247941)) (node (lf 62129856929895) (lf 8191327221019652587528) (lf 62129856929895) (lf 62129856929895)) (lf 954846692946640920))) (node (node (node (lf 9739988966106397196292) (lf 1080980466318344203) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11879620745) (lf 9150404814656219037748) (lf 11879620745) (lf 11879620745)) (node (lf 14698569923) (lf 1130514566271811592) (lf 14698569923) (lf 14698569923)) (node (lf 1720444884563640382) (lf 8191327237512327004198) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 11879587985) (lf 774702705905336344) (lf 11879587985) (lf 11879587985)) (node (lf 1450033) (lf 7896125297933001785398) (lf 1450033) (lf 1450033)) (node (lf 1558297154224275482) (lf 1130491477735243802) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3440925)) (node (node (lf 1677910025) (lf 9372062965723380514840) (lf 1677910025) (lf 1677910025)) (node (lf 4228341815) (lf 1144016568390074426) (lf 4228341815) (lf 4228341815)) (node (lf 7181492323) (lf 1130534360165761072) (lf 7181492323) (lf 7181492323)) (lf 3375457)) (node (node (lf 4228112411) (lf 8412535047308448284716) (lf 4228112411) (lf 4228112411)) (node (lf 1663051) (lf 1117010363385987158) (lf 1663051) (lf 1663051)) (node (lf 1144046262788341966) (lf 7453340366678639755276) (lf 1144046262788341966) (lf 1144046262788341966)) (lf 85770967531548)))) (node (node (node (node (lf 548883) (lf 981883683873701940) (lf 548883) (lf 548883)) (node (lf 123156108116112) (lf 8412670155297269645356) (lf 123156108116112) (lf 123156108116112)) (node (lf 44535388921869) (lf 1026943867457142880) (lf 44535388921869) (lf 44535388921869)) (node (lf 811091) (lf 8191327227616722354196) (lf 811091) (lf 811091))) (node (node (lf 112710479126669) (lf 123152416636939) (lf 112710479126669) (lf 112710479126669)) (node (lf 95669055742114) (lf 8486457135990288580660) (lf 95669055742114) (lf 95669055742114)) (node (lf 52232641372183) (lf 1130507969470382092) (lf 52232641372183) (lf 52232641372183)) (lf 3187075)) (node (node (lf 83417800140907063963435012) (lf 8412535036313332006936) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 103915996881045) (lf 1035927976967716918) (lf 103915996881045) (lf 103915996881045)) (node (lf 14832803997) (lf 137999447359520) (lf 14832803997) (lf 14832803997)) (lf 3473723)) (node (node (lf 972865490711117960) (lf 8412553052910864777244) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 401441) (lf 1035940071595622476) (lf 401441) (lf 401441)) (node (lf 57731273252903) (lf 1130525565817438282) (lf 57731273252903) (lf 57731273252903)) (lf 3375481))) (node (node (node (lf 1409359877) (lf 1008906381149601846) (lf 1409359877) (lf 1409359877)) (node (lf 12148056227) (lf 8486511174787770613804) (lf 12148056227) (lf 12148056227)) (node (lf 5302214727) (lf 9372063007504822370404) (lf 5302214727) (lf 5302214727)) (node (lf 8121147447) (lf 8191327228716233981974) (lf 8121147447) (lf 8121147447))) (node (node (lf 647179) (lf 1080990361923141643) (lf 647179) (lf 647179)) (node (lf 103915460059277) (lf 1008905279691817012) (lf 103915460059277) (lf 103915460059277)) (node (lf 53332287348761) (lf 1130496974890811412) (lf 53332287348761) (lf 53332287348761)) (lf 3260681)) (node (node (lf 117110136283269) (lf 8486457120597125791768) (lf 117110136283269) (lf 117110136283269)) (node (lf 104465886920854) (lf 8486457139288823463994) (lf 104465886920854) (lf 104465886920854)) (node (lf 140202699612375) (lf 1130507971215212582) (lf 140202699612375) (lf 140202699612375)) (lf 3342663)) (node (node (lf 102265051635858) (lf 8855446047466539712540) (lf 102265051635858) (lf 102265051635858)) (node (lf 13758931139) (lf 8486511196778003169364) (lf 13758931139) (lf 13758931139)) (node (lf 13355938164155175485482) (lf 7969660047360073564168) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 85770966892555))) (node (node (node (lf 13221666949) (lf 1035940071326973963) (lf 13221666949) (lf 13221666949)) (node (lf 10846928735012479320070) (lf 1144008871808679980) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1728595) (lf 1130485978969063432) (lf 1728595) (lf 1728595)) (node (lf 2056379) (lf 7969876233336327274528) (lf 2056379) (lf 2056379))) (node (node (lf 5435957261) (lf 8412417942723020161048) (lf 5435957261) (lf 5435957261)) (node (lf 7449600047) (lf 9150666023434607001652) (lf 7449600047) (lf 7449600047)) (node (lf 136904298930389) (lf 1130493676490096662) (lf 136904298930389) (lf 136904298930389)) (lf 3211543)) (node (node (lf 819738705199775878) (lf 9371954879332323426328) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 105015911211163) (lf 8855446063959214129210) (lf 105015911211163) (lf 105015911211163)) (node (lf 123710025212065) (lf 1130522265135022122) (lf 123710025212065) (lf 123710025212065)) (lf 3424599)) (node (node (lf 86322065875085) (lf 7822230229749414133804) (lf 86322065875085) (lf 86322065875085)) (node (lf 8412670172895966150788) (lf 9150666041026793046100) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 69826438324303) (lf 5903651734897633214476) (lf 69826438324303) (lf 69826438324303)) (lf 1116976279532273688))) (node (node (node (lf 10268844169) (lf 1008923973335646294) (lf 10268844169) (lf 10268844169)) (node (lf 11141415048) (lf 8412553066105004310580) (lf 11141415048) (lf 11141415048)) (node (lf 1531272257522516036) (lf 137997836943368) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 141304358887615) (lf 882809987549134910) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1812127763) (lf 6715425574329711493144) (lf 1812127763) (lf 1812127763)) (node (lf 132503030849709) (lf 9150503894947532996662) (lf 132503030849709) (lf 132503030849709)) (node (lf 121510733439179) (lf 1130500273828397082) (lf 121510733439179) (lf 121510733439179)) (lf 3178789)) (node (node (lf 1677893641) (lf 9371720694350722990108) (lf 1677893641) (lf 1677893641)) (node (lf 69823216705591) (lf 954875278302806092) (lf 69823216705591) (lf 69823216705591)) (node (lf 15369789635) (lf 134702925742142) (lf 15369789635) (lf 15369789635)) (lf 3514795)) (node (node (lf 6375858207) (lf 7527109346167288709164) (lf 6375858207) (lf 6375858207)) (node (lf 58829979607107) (lf 8486511200076538052698) (lf 58829979607107) (lf 58829979607107)) (node (lf 1144045712428351662) (lf 5903633724897170210836) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 1116978478555529244)))) (node (node (node (node (lf 1204357) (lf 1026919677798285323) (lf 1204357) (lf 1204357)) (node (lf 2886000675) (lf 8043744281021662281772) (lf 2886000675) (lf 2886000675)) (node (lf 112713566560397) (lf 9371981940512506298464) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007251) (lf 720658408449245206) (lf 2007251) (lf 2007251))) (node (node (lf 112711552835717) (lf 1035953265466703883) (lf 112711552835717) (lf 112711552835717)) (node (lf 1417261) (lf 8043744285419708792884) (lf 1417261) (lf 1417261)) (node (lf 122610110881943) (lf 134699570298892) (lf 122610110881943) (lf 122610110881943)) (lf 3252619)) (node (node (lf 99516339626131) (lf 9150404799263056248856) (lf 99516339626131) (lf 99516339626131)) (node (lf 1098981675319459988) (lf 1116992771199942710) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 53332690034775) (lf 1130534359092019232) (lf 53332690034775) (lf 53332690034775)) (lf 3350935)) (node (node (lf 50031738724379) (lf 8265060165114212745244) (lf 50031738724379) (lf 50031738724379)) (node (lf 5033746499) (lf 1080976068272013388) (lf 5033746499) (lf 5033746499)) (node (lf 130857387704486) (lf 138003608223824) (lf 130857387704486) (lf 130857387704486)) (lf 3506553))) (node (node (node (lf 2483134469) (lf 1116992772206690358) (lf 2483134469) (lf 2483134469)) (node (lf 12148121765) (lf 9371954890327439704108) (lf 12148121765) (lf 12148121765)) (node (lf 7449731143) (lf 9150666050922397696102) (lf 7449731143) (lf 7449731143)) (node (lf 7986798679) (lf 7969849208440028119066) (lf 7986798679) (lf 7986798679))) (node (node (lf 81605370723245044590002182) (lf 131948912394251) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 846771849111306380) (lf 8486529193584326639668) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 66526426865689) (lf 1130507970007253012) (lf 66526426865689) (lf 66526426865689)) (lf 3244301)) (node (node (lf 7822230218758660702340) (lf 8265105198911463276568) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 450585) (lf 8412679170193105797178) (lf 450585) (lf 450585)) (node (lf 1144037465621479630) (lf 134701315129382) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3260747)) (node (node (lf 119859250946194) (lf 8855464061865049227292) (lf 119859250946194) (lf 119859250946194)) (node (lf 125907840311491) (lf 9371954912317672259668) (lf 125907840311491) (lf 125907840311491)) (node (lf 876589) (lf 8191029983444245594120) (lf 876589) (lf 876589)) (lf 123154362793995))) (node (node (node (lf 188423) (lf 1008922873824018516) (lf 188423) (lf 188423)) (node (lf 12282290339) (lf 7527091336166825705524) (lf 12282290339) (lf 12282290339)) (node (lf 5839151123) (lf 1103473177297993736) (lf 5839151123) (lf 5839151123)) (node (lf 2105589) (lf 8191327234213792120864) (lf 2105589) (lf 2105589))) (node (node (lf 3288604689) (lf 6715389545532692463640) (lf 3288604689) (lf 3288604689)) (node (lf 16040468655) (lf 7896044233139708969014) (lf 16040468655) (lf 16040468655)) (node (lf 136903762026649) (lf 1130507970141470742) (lf 136903762026649) (lf 136903762026649)) (lf 3326231)) (node (node (lf 963870385950048390) (lf 9150611964845915668504) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1126004372998013082) (lf 8855464078357723643962) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1013431976714764448) (lf 1130507971886301232) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3440987)) (node (node (lf 8117414157133615939732) (lf 8412526040109193527340) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12027736550504854511622) (lf 9150593984532266614870) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 110621361574202983892762670) (lf 693631313797922828) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 819740903148535836))) (node (node (node (lf 106507) (lf 117656804737110) (lf 106507) (lf 106507)) (node (lf 32438747504683) (lf 7822338320538517733428) (lf 32438747504683) (lf 32438747504683)) (node (lf 1531272257522401300) (lf 1103464381473275916) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 1153061709118554302) (lf 8781650082664010203198) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 14161191059) (lf 8264952076524132401176) (lf 14161191059) (lf 14161191059)) (node (lf 132503030833297) (lf 8043744286519220420662) (lf 132503030833297) (lf 132503030833297)) (node (lf 9224371956933029675162) (lf 1130514567479771162) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3260711)) (node (node (lf 88520954929301) (lf 8412526031313100505116) (lf 88520954929301) (lf 88520954929301)) (node (lf 105015911309487) (lf 8265123241897275113548) (lf 105015911309487) (lf 105015911309487)) (node (lf 1035953273856082082) (lf 138001460822078) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3441003)) (node (node (lf 53328528777241) (lf 9371783753541599313964) (lf 53328528777241) (lf 53328528777241)) (node (lf 113813212455107) (lf 1026940568922259546) (lf 113813212455107) (lf 113813212455107)) (node (lf 7584210993) (lf 6493974571253223391252) (lf 7584210993) (lf 7584210993)) (lf 981879282806915079)))) (node (node (node (node (lf 1335431) (lf 1080962875676033076) (lf 1335431) (lf 1335431)) (node (lf 11476983971) (lf 8855401020266358947884) (lf 11476983971) (lf 11476983971)) (node (lf 120960038027404) (lf 9372026976508780085344) (lf 120960038027404) (lf 120960038027404)) (node (lf 137455329886418) (lf 747680006213517334) (lf 137455329886418) (lf 137455329886418))) (node (node (lf 918828891648401540) (lf 1080989262411497483) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 24741897609229) (lf 963869283418030132) (lf 24741897609229) (lf 24741897609229)) (node (lf 118761685926038) (lf 1130534357749841932) (lf 118761685926038) (lf 118761685926038)) (lf 3350935)) (node (node (lf 99516339658901) (lf 9371783742546483036184) (lf 99516339658901) (lf 99516339658901)) (node (lf 3691307031) (lf 9372062982216054931510) (lf 3691307031) (lf 3691307031)) (node (lf 105784551419033653416149022) (lf 1130507971080994852) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3178821)) (node (node (lf 85232590831888008332066826) (lf 9150503880653881835548) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 14161633475) (lf 9372062994310682837068) (lf 14161633475) (lf 14161633475)) (node (lf 62129454243941) (lf 1130525566756962392) (lf 62129454243941) (lf 62129454243941)) (lf 3416479))) (node (node (node (lf 9463472261) (lf 1026922976333217803) (lf 9463472261) (lf 9463472261)) (node (lf 15369412773) (lf 9150611975841031946284) (lf 15369412773) (lf 15369412773)) (node (lf 16040845519) (lf 1144046255204073578) (lf 16040845519) (lf 16040845519)) (node (lf 1693419988264484952) (lf 7969786161343779700768) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 1433735) (lf 139646433312779) (lf 1433735) (lf 1433735)) (node (lf 3288719399) (lf 9371972909123995729972) (lf 3288719399) (lf 3288719399)) (node (lf 119311441764505) (lf 134700107169812) (lf 119311441764505) (lf 119311441764505)) (lf 3211535)) (node (node (lf 47832447000599) (lf 9371909843336049639448) (lf 47832447000599) (lf 47832447000599)) (node (lf 991285) (lf 8486484160886587736122) (lf 991285) (lf 991285)) (node (lf 53332690018385) (lf 137999850209318) (lf 53332690018385) (lf 53332690018385)) (lf 3342673)) (node (node (lf 15944730714125) (lf 8855473069064303984668) (lf 15944730714125) (lf 15944730714125)) (node (lf 13758931077) (lf 9150611997831264501844) (lf 13758931077) (lf 13758931077)) (node (lf 827469) (lf 8191075019440519381000) (lf 827469) (lf 827469)) (lf 810731499300257799))) (node (node (node (lf 1237127) (lf 1035944471588290644) (lf 1237127) (lf 1237127)) (node (lf 8486322024707295297670) (lf 8412535051706494795828) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14295916691) (lf 1103486371437723656) (lf 14295916691) (lf 14295916691)) (node (lf 1153058959936684220) (lf 855774096133701668) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 10805715085) (lf 8043555118842196099096) (lf 10805715085) (lf 10805715085)) (node (lf 12819226791) (lf 837769593363054646) (lf 12819226791) (lf 12819226791)) (node (lf 16711884953) (lf 137998776270870) (lf 16711884953) (lf 16711884953)) (lf 3277083)) (node (node (lf 1677910037) (lf 1080947480969691160) (lf 1677910037) (lf 1677910037)) (node (lf 12685058221) (lf 8855473085556978401338) (lf 12685058221) (lf 12685058221)) (node (lf 1153045214430691488) (lf 138000521101360) (lf 1153045214430691488) (lf 1153045214430691488)) (lf 3162463)) (node (node (lf 2214846491) (lf 9150395803058917769260) (lf 2214846491) (lf 2214846491)) (node (lf 14497120392) (lf 9150611998930776129622) (lf 14497120392) (lf 14497120392)) (node (lf 140203907735759) (lf 8781343810401557757964) (lf 140203907735759) (lf 140203907735759)) (lf 963856091224653852))) (node (node (node (lf 1155085) (lf 1035947770123173978) (lf 1155085) (lf 1155085)) (node (lf 90067113590792198824411146) (lf 8486421107193269551156) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 9003002018649834406036) (lf 1130491476795719692) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 17249067257) (lf 999917870841004102) (lf 17249067257) (lf 17249067257))) (node (node (lf 945840594210685075) (lf 8855247886883911794712) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 3959873587) (lf 981884781439172662) (lf 3959873587) (lf 3959873587)) (node (lf 15101305051) (lf 1130534358689366042) (lf 15101305051) (lf 15101305051)) (lf 3178801)) (node (node (lf 119307817394327) (lf 7527091322972686172188) (lf 119307817394327) (lf 119307817394327)) (node (lf 105015844192430) (lf 8412724216084984234060) (lf 105015844192430) (lf 105015844192430)) (node (lf 13134550210374361710628) (lf 1130525565414785092) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3285391)) (node (node (lf 6509830161) (lf 8265060173910305767468) (lf 6509830161) (lf 6509830161)) (node (lf 981897982156300482) (lf 8855473103149164445786) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 62129454063665) (lf 8191075026037589147668) (lf 62129454063665) (lf 62129454063665)) (lf 1080958477629521964))))))
set_option maxRecDepth 524288 in
private def p32673 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x14ec6aa84871e8628e607480ef14713d0e02b864f0c960e041c1831905760b7c0a38d411e831b5410b8f3f849e3cf634e86f89e77147428a8581092a186c25185b314393ce606183829e6f0e0c79ac2df06593cce37c80b70d3a1b12798c38f1acd3686327864d1e5d058632782db052102b6327864b015a0e0a058c217049d02b605980b1015a193c326864b01860b7c16d8f311a8235546d282170a7614dc24383810632093c37986f70d261a6437e86d304fe3ccc67f81b701d203e407a8ce5199207840a28d1702c215446d04f338ca2193430a81e50332339424b814b0c8a237c1a18a2a9e63193c32681ed03d2339467f8f2f81f206da796c0b70dfe3cae3cd86bc9e5306e40dd81bd1992327c793c04701353c9621a8d8a8b03160432886150c853a4e05d83828d4f18a433386a39d2618fa2c0c6510c3218542c086a71e4a180c3514f259b4e185430c85810b46165479246a38c9a292c51483bd07661a8c5034f258c9a290c51283bd07661a8c50146a78c3218542c0864d0d4d133e30c84ce947319ac67f46a7877a0ecc5268a2b14121a8e20283eb1b2519ae327864d036d12567908495147e19ac6d0863d1b4d19ae30c84a51472133e12e8596892b12543268a230c9629041b28f251b4a19ac3d087a70d4e1a8c3a0874f1e4e129426184dd099e154450c88e3141e345c31984550926056c2384f278ca218543224f258c9a288c3258a410ca2185428e8a191e47130c32244958c9a288c3258a41145a14646d28495018614da790c64f0c960e0278fc64f1e3b192c78dc2e3070528e63258a4106ca28e43188a3b0b9a199c3d086a70e82193451186550c2a0d0c19f88e313ae0c4c08081271dd6283a78cc6810bb219da350c6250776143423e4495892a1a841bf4f178c42134c32046a58d4a1e5a77ac07504e13ba60fb85488d433ba451f8495145a3bd435084a5096612e450788e31e2b1164789c14b093d3c3e1a4861109cd1a864f986a107060b7c1a188e30ff7052c19646a18ff614bc299837d1446031428a8f0f0a921da435086e5067e0d0c4eb88e300ea052c264818b0202047c4b48f11832e070a787c1f103fa238c0a584c91e1b01c40c64f0b8c5219a2783c361023e3be631383129deb125477986730ce23bd43018a3c9deb16c451d4ee99dea3bc450c8a2d0a2a134c5078ee903fa3be2774c451094a15243b486a10e8611c47748ef989be238a77acef10c42125477986710c893bce1c180c30a713bc626386469dd318840808107021225a477489d6892b0d9451685151dea279c1bc8a411de2125435387a10cd219ac3068629147e3c1c5078f0b094a132c47181fd1df23bcc2a44f0b9dea279c1bc8a4106ca145424a86a70f4219a43148a3f0cd63bf451e85c914753bf63108efc9e0f188425e8a3b0b9228f477ec6850c813be631084710202041c084896913ae0d741894495945a3bd44f38ef10a2a1d043b38ef90a9207c40fe8efd11c6283c0a58f07092a3bfa784c33f13ad3c1e08084711e0b113c77fc4c9093d3be651684a51df2283c2598a3f0c8f18843234efd83f207f44b48eef11c53be677884590c4a129477a89e7145a127c0a588e30972191c51f4ef7843a00a2778cef513ce0de4520864f06ca28b428a8a190a7214d4319843b0cd21e843d286a70d421b8c3a087670eaa3bc4507845b0a0213ec0c881ab12d207e40e186250a920404252847e9de3129c7784ef5945a145418c8339147e3bf44b481f91dfe286477b83850ce20cc44eb8ef906b2188477a86451dda04042528a0f1e071524228876b1e031d142384eff945a3bf44b481f9067228fc28a8ef91dfe0cc44eb4eff86b2188418c836509963bd432281010cfe29041c2863505b61e841aa86a703221b8c0e14efd867228fc198833713ae3bec47146358c6a19a277dc35d023e3bd277cc33711c53bde061837b0a713bd631083129de71d0c3cf87689de31144238846f0a92151c08081f103f225a41ae8ef103ae06440d584e714453bc62828511144628042058e889ddf189422c84bf0a1e048423f4eed8c4a049c1894eeb88a611c2774c36106251e263c486129dcf1b9c3a2c7950e891d4e3a987a30dc53b9631086429dc71d6c3b787109dc31d0476fc7a30ea53b763a0874b8f461d2a1a9c64f06a51c1e3ca87069db7008c01285769db3088416e828e9daf18e4257813f09253b5616c828e9da71e4c3ca876a9da3188c2c04ecf8cfe190a766c35306aa086c765c2db051d2e165c28ecb0b3e16945c94ecb973a16845c84b8597162e242d18b848c931a1c32443558c9e0d52764c0bd04153b1e3958ec58efe1b4a761c35906213b060608028843b087430f4ebf8876101a75ec0e302fa082275dc43f0189382630e849c9be7383c6f9848d1c113ae6213844a87370e6c1ce861e9d6f05dc75ac0f302653ace28484229d6302e41074eaf89b21922756c6210c893aae325864f16cd3aa61e984471d4f1c94752c79b0e713a8e63384e318d93a86313823f0b0d3a7e23184650c2e0c4424cc249046a00a224ac499092a062274ec61b0c2e14441b1865e9d37144432f47738f3e1dca74cc61b0c2e3a5e284865e9d2b0fac2754e938f1e3a463d187a09d1f117422f80289d1b3a342db823f15913a3611d823f13b93a2e10f82d904bd3a2628b845509c9) (ReplayFast.packedGroup 6 0x1b047bbc78d0e513dc632886150c860d0c61b4f6b8ca2193c30a8641186e09ac7b582db1edf0ab41484f6b9aa618f46a74d598bfa17ec6cc470380f63d8430c859d058619443048d590e06358437886f50d1e1a5c37f86c11ed617f46c28cf91b2e10dc0f480b69ed7193c6188b5f04f20baa381c07b0586193c69c8ceb1a7a10b42fe81e918622d7c05b82790d8a1c0c1754f6180b2016c6994d5980f60b0c327864d1ab210b42fe8c3117fe2d7c13c82eb0dfe1a3c35e86f1016e35840cc8cea9ab319343258d391b0a358421b8f6a814b03747a380ad0d260b0c326864b014a02ac06d8d591ec234e46c28d611ed71be434e872d07aa0f5c1cb84871b1a10ec29d4f6180be193c3258d4d1a72361416d8387018a0c6421d82531b1a1be41cb869d0e5a0f526acc0db014a0b0c3278f611ed635646a68d3905b63db6128821305293dae3278f6b1aa13d8606d8d9701b602941618d591a72358610b82509ab3036c05580a50df21a743968d8507aa0f5c1ca84891afa0f6c6ca46939e8e02b46968059059a1bcc3498f6d1a86085c1388d5f1ec2358c7b782510df21a743968d5b07aa0f5c1ca84891ab20f6c6b04f61859a01647b0872d0d3a1be47b84f618de601647b0843b1ab635742c88f75872e0f527b9c397091e0f627b8c2511edf16346b24f6d8c9e3dae16d8291055a09aa7b4c59107a93d9e01182949ecb0164327824f0162084c6a182db05293d8e7a48d068d27193c32583811e8e02b43498d5e8de710dc6ad46939a5a068c0b08d43042e0b3402c8319049e1bd434b86c1191601dc067842d016e0cb46d08cef03d2358c03b842d0df21a7439686f30d261ccc7b0843b1aba356c2d6840f072e0fca7b0c42d00b21934325853b090e356c2c883d69ebf019400181409ebb3d5c05b4f539ea602da7adc78d0da13d661c78d0a9eaf1b447aac78d0d813d4e3618f519d8a0502381c69d0e053d3e0f281e919c13d2e00383d49e8b16b466d4f3180f201ec6764f2b81b6034c63449d98b9a2762793c1d31e4d3a4e03280b705033cac35440ad850202b432a864f0c963d0c1598a3985b60e0a46fc49b02a1133e15f80590c9e192c05b86c10d2e0e0437a8319049d0a06327864b142e3cc47a280ad0562359c46f8c7101a60ab46aa8d41042e0a0415e8e930c9e192c51c83811a82016418c832d049e133c13ec27d0de128e60dc820891bf3d1405682ad1aaa350410b8281037225bc67f8e930562359c15e8f31041201640ac817d19ca28e418f81e511bd3cc67988d169e8f193c3258a1685033d1c0ac8f451e62345c7a48cff1e420c641408c7100aa02b41588d67055a355415e8f4b0d1e1b3437880b11a820c946728a391e9b07940a04f4b9e8e3c847a280ad0562359c1408c7101a63cc468b864f0c961aa42678f369e8f3c8418c8f45015a0ac46b3828118e201547988d17055a355415e8e930c9e192c1c182df1a8202c4378868f1e8d3d260e6896e9e8f034c02a86a90412074c6648f39805e05bc03244cf80aa05640bb8065005e3322140c64f0c960e047a280ad0562359c7988d1704c635041568d55042e016415e807b052e1944326861506320cb46d0824f19fe1bc4379823b0d1e1a4c6d386430c0a133c37f86db0dfa0a0479c8ebd03a602646648403170a03b46c983eb033e029c17585ff1b353ce6327864b1e713cc67a280ad05623cc27a2c0ad1e86068e32a864f056a0ae416d81a29d27193c3258e929e470ae40d1c21b052902b60b08d55015a3c8c7a18d670536327c06f81611aaa3c8c7a18d67015a0a6c64f82991a52012404d81cd19fe06e40d14ea99b26200e2138d9a8347200c05681611aaa3c8c7a18d670536327c14c8d290092026c04f8409057a01ec0d187371b26138c6d28d9b1d52121c6c58427072e016c1e987250d1e1ce422485ff1b4d3aa6327864d0c963ce429d47378812193432584171b1636046cd805b08520e5434c8da5087614dc29d853d090e3aa236fc79b0e491a66214805b03d202dc35e86c10d1e1a5c39c8729088e145c1e941a39ace0a6c64f81d3199203b415e807b0346364c20b8d8b1b36016c21486991b4a07a40cf80b70db61e7435f46998c9a192c21d85370aa20f720d1cd670536327c0e98cc901da102403d86510c9a366c30484271e8a1cdc34c86df034609e41748c029e8b01ec1f883971b153d0e327864b1e7f0b541c148038c9e192c1c182d51006359a79dcf3f0d893c8e68b838f146e0b546b34a378c9e192c1c14a1785be0e0a4b7c64f0c9a06ca46fc141049e1b4c3bf86f68fef050403284958d9a09f63cd86a8815b02b40b08d5500f61944327864d0c96185424a87f7144e27c413e827b07020e0c18c80bb01860b7c16a8d411ace093c37a86970d8216041c78d1712de285c0a588df04220d0c7918a2a92df192c32687f7090e14ec6d28f25016e200e06d8d9a892b1254328864f0c9618541c083830176030c16a8d670b020e3c68b88031442052c476821106863c8c52948038c96193c4fb8da119fe065c4b788030c9a121c29d8da50a2e138c51b8d930406101c01281508b03193c325838305be0cb41c044959e76160424a864f0c960e041c18319064a0aec16d8d411aaa016410b824f00f61bcc34986fd0b660a0279dc0ad0c9e19343258ce51e7636941c180c305b6)) (q (ReplayFast.packedGroup 6 0x3cfa35cc7650d710ac607082b11ef93c8610f82d905293bae77581050212268a775c93102162342755cce10cc633924fac61b094605fc24d42818502019a3c9c39707a51a9635287468eab1e943a8c79f0ea91d0e3ca87928e0333c46d08cd68d931d443b787aa86071e7c3a1410f821e0c1c7dc83030d921c04384cd09071e355a380c6c91b42355c326864f036e06cc7a4802301ea06e46478cb700ee033401a80830d6a1e743808709052a0aec16e82eb1af217f46b847098caa185415a832b062627a419889da8d93368419586458c9e19147e78eaa86070c0c183c10f1f721b2430a86190c960c1c678870905ea19141b48c3f0652098412e8cfd0b0630d42cf8c288e130c1c67886c90c960da4527464586ce192c1b48b18860f368419586c90c960c1c17a8a4f13d20da44fa8cd6860f0cac364864b060e0da41b38b18860f0cac36486150ca2335c4fa89e9060e08ec3218d77160e2c5c2d28b14860f193457f86550c2a19441888d1f14c60c2c183833f067a0d2458b89130e12191426b87a3094a2bd43a08eea93eb195430a8651063e0cc419c8d2f04c20c447e646c98caa18543278eab13ea0bb451b8fcb1b420cac56f836b19ae0c7c1988d2f14e60984188410f8c96193c7db86c9021e3c847e54fcf86d62b7a7e5ccf11d56195430a86510c9e0dac56f832904c20c443218a731f7b0cfc5b24f218c2a19443278da106562b7c19c864316c91b260878fb906060a5c3658da11d56193c1958adf06d6355c7908d4486073ee413bcfc319e1089e319851b0cd1043e7dc8fbd19e219ac7de810f19e2368466b8057052e1b2c6a28277044e34bc05886f90eca1b5436483030e261c743d680e901ea32dc0af8141028a07b43198668844f0a5c3658d451b420cac1138d571e430a6c647838f1e923422113c6550c2a18641308d1f0622160c5318227160d043e7de8fcb021e0c647908da1063e335a7e4cd6d086635e2365c64f1f91043e6d083191e42335c02b82970c9e34bc7e78d1f04c608641308c610526355c7dd81671a8a034c14d8065191e1aac0da879d196e1b2c0758331021d3f3e33586550c2a089418883191e42194407a8cb706160ce47e6c64315953f2e7de8cf106323c827e4c2931f8b008c335430386063ef67de836706d23f127e3c03300d13f163258b191f8a33a432a86150c32192c1888acd0b06089c6144fc586ca0ca41308fc3871233ba7e0c31b19d53ef61b38da106ca0da4364c64b06562c62181c34906960c0c17f82fd04ee3ef47dc829719e231846d08cd71f7e323c06e8703036a073465b8d0902b6368466b80dd0e06073468481e1036a32dc02b81410d9a1b4c3cd877f0d921bdc08780b1007634bc1318d1e9f7f0a7c14d8d1f04ce355a7dec64d0c9e3ee46788da119ae3efc68481b71e9203d46478cb7019205747de4fbf9b42335c06881631f7b3eec02a80650d521aac3cd879d0de21b2c0588d2f021e323c14f829b1a3e09846ab410f8c9a193c0da8cb7021e06e40d941b58c9a193c0da4fbb8c9a193c016802f191e32dc0dac0f5039e06d27dbcfb707053ee651b8fb785c60b540524fb585fe0dbc1a44fb381be3c9a63ac16302ba32a47a48c748f431e8c3d08f0a9f6333b42d68cf69d473a8c6284faf8c96194421f8f8a9f5b193c1c14fab8c32192c7d4c5990bdd3e9e1cb80129f4b10d46994f8d81ba1c0a652cf8d194a31d40dd8c7a994b07040de8ca49f1b32a467381bf18fd3e2e30585ec9ea33e3466581df199917467a880590d861bdc05b85d104a90a861508f8b190d3e8e2168d84899f085c2674fa1842e164412a4f8180b202c47c082529f3f334c6578c5b1a3705740a042a185420a6c68d4f9d8f1a1ab27c4c0591f113e6e2d68d349f33015c05b8f57028d3e5e326864b090e123c29d8d3c9f2b036c05b4f938f461c227c8c39908453e3e18f8b0e9f1b07840f28ce69f170a6464045818c962c6458a85cb161d029605285809f1300bc0324f879a6a34fe2c88d82814b02947c38d3e9e5b3cb41754d3f9e8e34fc0564f87814a02b47c2c5910b1a36227c1cceb0b1a33f269fcd330b1634fa7c0c5911a913dfe2e585c7180d3df6024809a9ee3301419f8aa69eab3d5437a4f4b8b923002795c6bd0f361aca4aec04b013d1c0e01f809a8d27193c3258b610b922d720d1c64f0c9a2ffc5af8197137d058632a8653007e01040ed40a59e8e3d8430c859d015a1a4c1618651014a068c0b08703190e34ac6a480cd086e1a3c62d80750c1235342fe8f7112b91a3e01685cf00d2094435480110d1e1c941ea47039b4202947a380ad0d261c0c06d80cd193102967a38da10d2602b40528f4b1e561c0a7b5c433086e360a34ecf6b1ac21be42e7869d18ce1cb47ba4f6b8c9e19346758d350b5a0e5c5ae8bfd07aa066434fc72f016e1a7c36345cf8de21be4347869d0d521cb42e74f4b9e8e3d2c7b086190b3a36840568f6b0d251a5e34b86c1016d3dae32886091ab13d2e32782db05220ab41344d599e560b0c327864d1e6233b46a48d4d18b610dc2fe8bff16be0664457c0b70d7a1b0434786970d521ca42e7cf4b00d102967a38f610c3216746d080ad0d260b0c328864f0c9a192c05287030c1235644578c3117fe2d7c61c85cf1ed60f6c51b82db19da35246a38199072a3dee05b8f7987aa) (ReplayFast.packedGroup 6 0x1e6c3ce878d0e721bf439483d50b1217a42f8844908120fac205840f050635fc64e895d852e2572813c0550c9e3f2c14a8d3d04360b2c8018d269f4f015421a86971f4d3ede06980c919153e9e02a8fb68143028417182bb0186138c3268fa71ad635b46b88403080e10241c9904e9f4f028417082d70576030c27181e9033601e402a864d0c963e9c8258403080e10241c9839920c216242f385f120d6357c6c28d7d01a610d4813506b83d201e402a80d5085641a605b86bd0f36419639c8448a0c307a403c90611abe36140698435115d41860f4807900aa0354215904f1a66415e10b8f32a09701543258d8d1aba34d406a842b042e02dc79986bd0d7e16243cd879d0bce1bfc37e85f105d63cee2db82848143194c326864b0ca23cec2f680a10806412c20340a18c96028482b4f3b8142418427181e900f2192c3278425087a360c6b68f3b1b1a0e1c81e80d5063203bc2478f99057a3d0c6ae506189c6192c327904d20a641561c18d44a09b192c82640a18ca619343258651014210f420184070bda412e010839920aa0312050cfa7058e418427181e9033601e402a864b207a363407780d5085602dc35e86bf0d821e6c3ce878d0d521ce436d86fd0e5206748328d8d01aa02f482580a104fd3e9e27181e900f2193434c8fa7087a00842035067871a3432830c05f0336194c326864b0ca23e9c1639061087a100c20380c50bda0e6482ad0550845418627181e900f201543258d8d01aa10ac05b86bd0d821e6c3c687390e524184832c5ed0bde17c42c48d8320c710ac06a8055089a145c1eb506180f2138c6c680d503d2015421580b70d821e3439486bf0f3a1bf436d86bd0f361ce4354805f017a360c825827f01420674074800f0006417e1e9806720bb121c0ac8150a09701540028068814306e432982972096026c050804b0835412e6c6842b0ca6192c327841f192a02045948519088d3e9e27181e900f21a64829904b1a911a666c6842b2091066e0cc819b0d3241741718fa71ae94176325864f1f4e416e1c18d74a0b30084062505789c641363279019870635b234cd01900f21934826843d0806101c204839320ae0aec1718d710d3235aa82bd04d0c9a10f42018653080e0e64211802120ad413680c84e30c96193c78d8d6ca033138c326864f068a413400f8021017e030414a90189f4f01e432783451aa23f2c16e9053052a34f46c7821304360b2c69380311b2e015406a8427016e1afc3ce86911f4e361a79dcd8d08563cea82bc64b0ca217b4062905581c2182a79dc0550c96193c6b68d8d05c603541c38319064a34d416282171e7602da826c4e3068a41346a48d8320a7193c16e8295004e193421e8406a09b0d140cc904ba09610d427180790ca61934824843d0806101c204802707260e64211904d01be413c06282dd1a99412602a864f1a9636347e582dd01aa4122825c43509c601e4329864d0c9e412c21e8403080e102401383930732108c826904f1a9a414616e8294a09f01e434cc0d50d31413632782bb0582031414a80e11a85412e02a864f1a1a352c0688fcb05ba412614a8d3504360b2c823cd23200702dc0189002a08b36942478ce4a087186c251864d0c9635146698d511aaa123c3318bd2a027192c3279012a0830d140d2503f868a0fce2d6901707e540f667084e319b540ee81d82c71ad540ee7e58d48a0731e3434a501f9fde35141648d789d57101c80f83991ad1148e798864d0c96193c2918b47034a03bc75545239fce0d146698d510cc6123c29150378812100a81ac04b013540ce68281bb195d40c60ae8066a05f1024223502d82ba050a815c399080d40a602a9027816e1af43cd86a91f8d409602a802b00d1408e0878fb119fd40862d683f49fdf0b1c7f7501f8d7a1e6c35480551f8d4076203839907c1406e326873d0e7e1e3438b87290d8e0f5405b8393072e0b1c80cc4071a953f8e2a18fe287e70a0c2e183f2a02f0b1c1a2800f002206941f78284a02b0e2c6835013891e198c59d48af80aa22ba808c48f1f313aa67b58ea8a01f3fcc1608d44a01b0d1459e500ba0160b341678d2ea01735041658d78a0130e34682500789c62c02802c0b720071af43cd86a900d13cce7998250a003109c05b47878f3e1e1c30946b981061ae437c4fff842e0d1414b827e96031934325864f16020d9c1b58b469ffb015401880649ff7121c29e85349ff316242f74ff79aaa3f6c6944ff580aa019a438c6530ca2186c03d8d051a92123c251855b1a9a150c4384ff3858e0af46ab4ff1805a00bc64281b519593fbe1678d549ebf0e2c6664f258a8611323fbc0550d621d9437c824f001a00143fb46b180aa1ac436a8f5e887310e47924f559eaa094a580c64d0c96193c580836915b13fb621880b69fd7355c1908cd49fd30b5c2f74fe79fce33fa7edc21b1fb53f9e1a28d548e471e343914fe58c9e0aa41484f2b9e5602da7f1c0b7089a3a9435e4fe185ae180a7efcd43068a355a7eec3b309313f6e32782a505253f6630c85989faf0154064808300ce3e7435b4fd581de05027e9c4550a2e139a7e8c6550c9e3f3e15c82b71f9b0b4414a4fcb8c9e3c8263ac7a50e171e7c38541b38caa193432781b30ca619ac07a81dd00fe368463a8ca302d6333279bcf3706553ede39483d48d771c5c35d4f7d8c9e))) (q (q (ReplayFast.packedGroup 6 0x22bc2c4825f043234a4267c03100d10b960d18d7f0142175417284cf01a603546b882d51abd133e0508d7f034617541728d790c9a030c203839907260aec21c81e900f2015405b86bd0d821e6c3c686a90e521cdc16a84cf1f4e16447e38d308e6f02846bc80551ad63da469742e58c9a030c2038393057618642ce8275087207a403c80550c96193c1b2834505ca1cdc05b80d51b0a366c3318b610b2234e239bc2bb0c3216740f4864b0c9e1cdc3318b6116ce171c1788b688e6f1b0c3bf87150d821e34394843900aa35046c5906d0a3a0f4a2eac7370baa212e06980d51ae23d0c6af44cf9ad634cc2678d5a8bab028421c807903d2068c39b8d790592015405b86c10f1a1bd439486bd0f361ce46bf8a17109601e40f482c900aa02dc2ea904e9097192c32786971095285e50b8d848bab17544e3504f8c96193c7c0c3831a5d175636287650f020b242c885d496770c641c34a1785920154325864f1a7235c410b8591070e0c6412a49c78c96193c425c3831ad51cde0508d7f0c3216740d181e900f2192c3278345058e1cdc3318b6110960354827484b8cc6192c3278b670c3216745b085c716d21944304843900aa02dc35e86c30f361dfc39c871506ea198c325864f0c9a212c32989c70806101c06289f58732038421149c78cc6192c32786190b3a2d8421c80bd13ea16444e38d3893eb0c6c69949c78c96193c5b385c70b221134792853d0a2e340c10889f516751cde39b80d51b351cde6a082c70872015405b86bd0d821b0c3cd878d0efe1ce439487151b1610e48368d9b0d2f0154326851d0a320f4c2238393081210120d1c64b0c9e1cdc0d18fcb142e35120d1c0a10e6e35e421c81e900f21a5c0d182bb05b60b446b58d2f1aae164406988ae83471a5c05087371af235fc325864f1392068c1c1900a834719343278295004e10142048291052e18642ce843903d201e402a8651016e1af43cd86b30e7241cc83884171fca026430489c70a323e040d1844b209f34e42c88d849f0317242e58693032e26f26bcc0ad1af11a5e39b80a1087207a403c80551aaa34ac6a282cd209e272434b8f80a09f02846aa8d2b059a35246bf864d0186100c20384090726413a7c0c6f5059a192c327838706323e0239bcd7f0c9a1cdc06182bb0806101c204839320ee3f2c83a50779afe193439b80c3080e009c15d864f20ee0b44149907b20fb034c06a8d5ea0f702843268d7f0c3216742038399080610e40f4807900aa02dc35e879b0d5241e433189c78ca6192c328864f0846182404c89c7032e2d9c5b085c716d1271e32589c6a0f301547e38d80a0ef35fc32687370186101c1c9840308120aec83acd49209f413c6a647378142272439b8fcb186a3522825c6510c06412a61acfcb087201e40f480551fde02dc36287650f02355433185d50baf162c6a945d58baa175a4e4c0d3019203546a68d5f1fca326239bc0a106ca402c3268d7f0c32167421c81e900f2015432586510c9e02dc35e879b0d661cdc3318c3505220a5414b8027080a10244e4819716ce2d842e38b690c123f948389073805a021a4e4c409052e015405b86bd0f361acc30c859d0c96194404490711fca026430489c79392271c2e389c0a0e33214649906f8b2222ba61ac663014210e403c81e906ca402c02a80b70d8a1d943c086190b3a192c6a48d2b0b2230d42eac5b10ba91cde03c864d0c9e35541488295052e009c10d84051a52102439b8031010e327a836c31b06e9416e1c48d5c9b23162c6c8504b8c96193c5b3861916d2171c823c59516c140166c986190c96193c8254d7f8142138c21c81e900f201546c680d5200a0aec05b86c30efe1c548238d4b1afe35b416f82d51a6a133c6ae4d7f89c636346c9864b0ca2193c1a286631afe0b4c8364d7f89c635fc6c9504b8b3a3e1c5b05047887201e40f48d8d01aa015415d80b70d8a1d943c08d9305b60b446b68d5d0cc617f42e985b71e5940162718d8d01aa02846c9843903d201e402a904b208e352c16480b70d7e1b043ce878d0dfa1bd4802806120b63d1c6b6505b9b1a364c32586510c9e0d1433180c520b6039c836c6091aba17f45b4505b9b1a194c32586510c9e156c686854316a14016164864b0c9e34d482d8d6d070e0c64802505b9a6a085c1648079068a3cee79d827ea08f01543278fcb052a34d410d82cd208d412e0508440a00b01540584d7f868a07a4164866306ea138c0cdc31b1a69028632680a1033610f420184071b0e10241c983991afe00cc6cb807900aa0354214904b05760b8c6ba81e72009412e21480d50c9617b42f785f10b1211247539060857b163c6d1429d81a610bc457419b8142363c03c80550c96365c06a84270336030c15d82d705c20b8c16e8d631a7a35d46a8821703ce3ccc2c485e70be20a74796419b8142365c325864f0336412c6a882bd03ce416a15ec64b0bde16240508d8f20d635d415e8d871eeb109c02a8f74a0d7192c2f78589084e035403c8055058e02dc35f86c10f3a1e3436d86fd0e52405c6c3906180aa0f52825c64b0bda19443278291052a007c06282f70c15066e0508d8f1b2e192c327819b20b50af66c7842701aa01e402a87290f1a1b0405b82bd1e86358a0cdc0a11b0e0e5c05e842701aa066c03c80550c96079c8138d51058e02dc35e86bf0d82) (ReplayFast.packedGroup 6 0xb1c0f3807907e50a0e050864b0ca23da469082831b2610fc7b7c2e11f15348601882c700f2079c02a80b70d821e3437a8d211a6a3dae18d80b09ed300c4163807903ce015405b86bd0f361ce4050864d0c963da416982831b2610fc2f685370be2363468cc53d08990a0e01882c700f2079c02a80b70d821e3439486bf0f3a1bf436d86bd0f361ce435483450142193432590171a3208ac1e9840907d6103c2439025050614ec14b80bd087e027c64f4f69814218643258d211b2610fc1724d2180620b1c03c81e700aa02dc360878d0e521afc3ce86fd0db61af43cd8739068a028480b8d1900aa1934325822b07a60fac24382850a76085c21f8d409a330154326864b1a32175e21f8d9a84570154326864b07a63fec223403183ce028403c80310456175c8298d211f46362a690c4370852366a2ebcd4908523532115c64d0c9610ec29d8487080e0e641c98021004e0d9402a864f0bae3f2c829829520160b4405b86bd0d821e6c3c686a90e5241e44e4822b1a65272602a83d28baf1934325843b0a6e14f42038393080610246a484cf0e4a1e6c39c84471a9900c67b78f6b1ede0b3c0f3807900aa02dc360878d0e5200c47e58d4b00ca3522267c0550c9a192c68c40659f9635342eb8f7480633dbc16781e701423ea40ca806503ce01e469982cf00aa02dc01880bf04571b043c686f50d7a1e6c37f86a9059e01543278d5b04560a5c14980230426086c1278d2106320c847fe8cd902b2053a115c2cf05d617f46c240318c9e0a4414a82970426086c35e879b0dfe1bbc1678d5b1a4200c411585b905d50196167807903ce015405b86c10f1a1bd439486bd0f361aa432782191a6a3e1c128825304260044002831906420a541ec806519b602fc24389c8843301e402a80b70d821e34394864d0c960e5c10c84cf0186346629d848707a5133e35e879b0d52015432782950436133c68c4219872e015405b86c10f1a1ca4326864b0c9e16441ec84870a76030c14a82131e65065603c8055016e193c1688fdb07d20a4414a82970426065410c8d829903039c2af42198d7e1e7434886bd0f361acc03c80551a42324c0188218832b01e402a80b70d7e1e7434886bd0f361acc64080311a4634d464283970329348e02a8f6899031afc3ce86910d7a1e6c359807900aa348c6408397005a06560ca80829f530b3c03c81e700aa02dc360878d0e52352c6958d490b223dd46a64f6f81423ea46c98ea91aaa3f2c1b2900b03ce01e402a80b70d7a1b043cd878d0d521ca46c58d29872e0154326864b0c9e0f4c0348487005a00c429d8c9f1a52030c7b74fe58d821e3437a86bd0f361aa46aa8fcb1a820d9480580550c9e3fdc16882151ffa0a541278159003e008c18c8321029e33927d4c1e700f21934325843f0a6e14f47f28fcb05c217b46a4904b0be23ea4392879b0e7211346a64fe59f4e40bc7f2904ba07e360c823c4271b0940fe21784291b1940be16082cb1a593f9621f81e700f2015432580b70d821e3439486f51f5235247b682dd1ff13f1e325865105ba3e2a7b6c0550c9e34cc6a482dd1ed93ea6326864b087e14ec24380550f2641227d3c64b087e1864172c2d71f510a8e07380c483470c847cc40a18142068c15182e51afe0dd46ba4f698b223cca6bfcd7f00f2079c1a28f6896d3192c328864f0bfa18245b485cd16c53da66d28d87086e0b2402a80b70d7a1e6c360878d0e521afc3ce86fd0e72365c7b490610b16368a7b4c2c90c9a0e4c0088405050a102482585c9089127260ac815485cb02840d18da51b0e10dc03c8d511f9634f4166859113920b946ba81e71ed127260d18d5101a627241688d629ed322bc6c342a383460a8c6bfc0d51b2d34c669e8da50c32193c6c38b618b3a271e2c88b5c87d30b447f242a38346363c1518d7501420dd67a180a485cb192c3278a38854702840d18da5086601e402a81e7059e02dc35f879d0db61bf439982a31f9640fc6a842a38142068c6d2843300f2079c02a82cf016e1afc3ce86fd1a7a0a8c6a885ad068a085c14242a3834602846d2843300f2079c02a82cf016e0b946b182a30bf6368a151c2cf0c9e3cb414b829304360a8c69342e58d7e1e7434886bd0f361acc0d1807900aa193c1688fe505220a5464e8297042600b410cd07301060fa40cac1950025068e0508d7f03460b9410c837501aa1a5e7a38d7086eb068c0508d7f05ca08646bc82c9087207a403c8055016e1af436086c50f361e343b287390e521e041ba8f471aae35ac6b885d38d2e17f439b85d286eb028421c81a31afe0b9410c83751af11cde02a864d0e2a171c39b471580aa193438a437585a601e40f482c90c96193c1ba82d3138e015405b86bd0f361ce4360878d0e5219342fa8737889a112428b840907a60e4c2024375870635c210cc1e900f20d1410c82d320fa086416982c70872015405b85d50d7a1b04331879b0f1a1ce439487368433086406a8d9b0cc60dd406a8d85142f162c6cc4219858e086239bc7370712357a39bc64b0c9e2d9c326843900aa19443048b690b8e17f46ad8715a0c20f5c1c98517205e10122eac3891acd086632586510c9e08643318b6706ea171c3018b6886eb1864325864f208d086621c8055016e1b0c3bf87150d821e3439486bd0f361ce435480611b16366c34b83750632)) (q (ReplayFast.packedGroup 6 0x3dbe060884b90963d6619481569097079c06180790c9e008c07480f3052a06940cf8345206502860f3803100f2003c1cb81a5068a4122018c031109602821ffcf591ab50dd6260849e81430ffc1ba80a099031ce422640a1814200c46b54697816e3d5c0a143ff8062028478f8d6a814300c41ff869701411b1e05b86bd0d821e6c3c686a90e52019c00383d2818f192c3288f6e81430ffc64080c70062028403c80550d8e35e421b84cf05861ca43c686c1016e066430c859d0ca234e4304859116452da61c983971f023632363c3ff018e00c47d582e31ae10ffe640864d0142192c06385370a7a14ec243803100f2015421483ff1f962c946bc8f471a8a355c16485fd089a1cf439f878d0e2e1ca436383d7016e06645b44b2585c241321ffc42919021934050864b018e14dc29e853b090e00c403c80551ea235e41618b25033202dc6ac83fe964b18642ce8b2520313d462148055209a0aec17182dd1a8a34bc10b8f5107a60e4c1cb8f811ad93d4632587250e5a1e6c3b287390df2113412885f10b12179a0efc1910c96193c0ef8f511a1241561928386a09f3f2c6a64f6b8982157a640c0c701421934325853b0a6e3dac329865116c21304640504d8852192c2f685ef0be23a9e2c48ea69ed700c47b5869c899f10dc326864b0a76121c02a84cf07260e5c7c08f8707ad3e063268406899f10dc2674f6b8062031c1728d791ed616447a18d2e9ed7015406380a10c9a192c29d84870a6e14f401882e51af23e041ff84370c32167403c8f6b203310dc3498ea787ae3a9c22643ff886e193435e86c10f361e3439c8729088e0f4c1eb840907260ffc7c34f818062031c1728d79086e18642ce864d0142192c29b853d0a76121c03c8055072e0f4c39287290f361e3439c86c1089a111c1f58b291ed7066405b82bb059a413a594c5f10c96193c5b385cb1645031e01880a1087e031c6b580a5018e00c47a18d6a818f00c4050843f018e35c405280c700621a767a18d70818f00c4050843f1af210ec212807900aa194432780c705922ca4304869d1e8e35b46ab85ad0bfa2d8c0cc80b70d7a1e6c39c840d08913566360878d0e521af43cd873900aa193432583971eea0f4c2c884871a5a14d42fe8d18965300c4050843b16523d0c6b64b29965200c4050843f1af2031c32586510c9e16b45b38b3b16ba172c3018b62967718642ca4b29814210ec06180310c96193c80c842500f200c4050843f1af2031c1648055033202dc360878d0e521af43cd87390c9a192c1cb83d3090e14d429e85f508991a7601880a1087e35e406382c90876109403c819100aa018c30c859d16522cec7c3869c9677028421f86190b3a00c46bc80c30c96193c2d68b5d0b223e02594c031014210fc6bc80c7059210ec21280c300f20154325864f033202dc360878d0e521bd482782170b223dd412a8b3b1ad9031e01880c71f963d1c6a240c7814210fc32880c70c1200c46bc843b084a030c0c886190c9e167450b8291052e08640cc8b23164b16445b48d2c9647193c3498b5e84330b0c03c8055043235742fe8f2c85870b0c1668d2c942f01540318d431a5616446ac40c7818600c4325864f018e3f2c82a40c78062028421f8d790876030c30c859d018e41340ca8a1707d23d0c6a24a1780623d0c64741958ca601fc207841f0c96193c5928b290b9a2c8a063c0310142109406180790332065c0ca80ab018e0fa451b8d44818f00c4050843f1af210ec2128c87018e32120cac031014210fc6bc843b084a352c69a80c7859a0652055c02d072e103c04286b70d6a1e343ce87290e7608aa018c03101aa3614050803101a2032406a8c9901a6357c4e48345018e018c326864b015614dc5b08a170806343c20b855107bd2d8603082d3018902ae050843b0155285e17282839b1a366c2d68282939332641f48d4c8df735541f48c9e815700c406a80c901a602ac05080550bae36346af8c99072e0fa46a683f30f3a1c9c50b83d487e71b6c37e873307e50a0e30c864f16c234e2018c0a10c9a192c01882c7068a0a0c21d853713923dac37d903f1b0a41b63258651085a3dbc6c546fb8c9a028421d8407073235ec03c8d33042e00cc02a80690d521e6c37d8f3aa0af16dc13f4f6b93921934050864b050610ec29b80310ca210dc2148d9b1afa0b8481f8f8a9afb193421d840707320b1c02a8d391afa00cc03486a90f361bc47b5503f8c9a101c1cc802108060b4c06280e11d652726141864d014210ec203864b0a6e100c20483930a76121c01882c700f2079c02a80b70d7a1e6c39c86c10f1a1ca44e4853d088e3612141c283207e360c141903f208d3ae632586511f150b9630c864b05c90a0e01882c703ce01e402a80b70d7e1e7436d86fd0e660a0c75c83f31b053ae61418031058e01e40f38055016e1af43cd8739014236446c58faf1d72360a7d7c64d0c9614dc29e82e11f5e3ea6169864b1b0a17b42f8844c9d731934050864b1b2214dc29e8031058e01e40f38055016e1afc3ce86fd0d7a1e6c39c83451a66085c14283eb1b163e8c2f385f11d7236127d1c0550b123cca6c8c43f1b150a0e01882c700f2079c02a80b70d7e1e7436d86fd0e660a0c1f9807903ce015405b86c10f1a1ca435e879b0d523da46c890609ed3015400380689a433e1c82b43f3868a) (q (ReplayFast.packedGroup 6 0x1934325864f167a2fcc5f8827b06e23512050c6c10f1a1ca435f879d0db63dd483080a11ad9082e3258f7d041508a67aa80b68417082c1148d7090ff35e4697864d0c32192c32785910b3a21fc5fe8b3f180203142e482d117fe3514177827914491bbe6bc83970b223dea114c20b0452109417284cf9b0a10dc6cd42298452082c37781e700f20154172900b016e1b043c687291902133c6c24c818c9a192c29d848700aa212c6c546ef8062193430c864b0c9e10fc2eb8d851a7216742c88b3f06d23002114c20b1a72079c03c805504520b9480580b7201600c432686190c96193c2ce90710dde164443f8bfd167e30041a286630b9235448268bfe8ddf1afc3ce86fd006201e4326864f1fca0d1410b9057168108a60f3820b006201e402a864d0c96193c0618c81201602dc35e879b0d661aa43778d971b36198c5a383451a9a27247ed8295052200b469280190046084c14b8ffd0452020c0ac8305020a06e40988cc0a0930d142d58b409903079c105807900aa10f46c68d391b0a0e5c16580b70d821e34394822b07a92fbe0bf872e8457163c6cc420b97de08ac697820b0062193432590490a7614dc17284870a7a35e46b5864d0c32192c29185910b3a1c946008bfd0f3617246405049806201e421f843b1ad635e46b68591072e3dd46bd87270f3a1cca115c22b17df1094214842d05ca362a115c20b04560b948058bee9ed30b440624bef8c9a192c29d848705ca01e40f38055016e1b043c687290a461afc3ce87330d7a1e6c39c86a90a6e14f46c5844708122fbc2018d8297df00c403c8f69081e408464983e91a91148e02a884a8457079c105803100f2015421f843b201602dc35e86bf0d821e6c3ce878d0e721ccc39485231a6634d46a08397209208aa291c07903ce015405b86bf0f3a1ccc37e86bd0f361aa421f86190b3a10ec060803117de360c2918f6907e12fbe03c81e700aa02dc360878d0e521afc3ce86db0d7a1e6c35480310c9a193c5f78345034a2cfc074800f000603bc2c883d300ce41746724bef80f2079c02a80b720de3f92105c20b17de35aa83ac42b1b0d2fbe5f7820b00620b94838507385a20a8a838c64d0c32192c3278d871b1616743318c01168e301c44385c7068a302c6a4904d85a23ffa813c055016e1af43cd86a900d200147994fff8c9e0a447d5c2f701892fbe1058bef1ad535ee81083f11a8a103c1f48c8e97df082c018805517de35ea7acc04b013935ee06180310c9a1864325864f1b0e362c2ce8663168e301c60083450b8e352460582f505212fbe0f38425018601e4327843d1b0634cc16580b70d7a1afc3cd879d0d661b6c37e87330a460fc400390171a920fa41488c93052e021a291c2cb017a01e4204840b081e35ec64983e9009635247ff809e841700c403c80550c9a1864325842904160b94805859d0a4635d46978d7903d2164405b8c0117fa1af436085c90f361e3439c8729089a146c425452384160b948058429006201e40c880550c9a079c05b86bf0d821b0c3ce878d0efe1b6c39487631096121c5f780e71f56101c0108025018a0b447ac85229f571b043c687290d7e1e7439986190b3a10a401880791f5641848138f870b220fc4824d021081e40ce69583e91909409e360878d0e5210a401886190b3a3eac83090199a8240362c78da69f571934325839707a2363c6c98f7f8cc630025f7c05508520b94360878d0e52212c35f879d0e661b6c35e879b0e721aa40f386190b3a00c4326864b1a462fbc201840708120e4c2248f7f20c12fbe32886530ab610a4018807917de41847c3859107ea34f468185c71e49348e32886530ab600c4326864f1b4a345c7f2854320192fbe018807900aa1934003800f072e0f44033819f1a1a07dc5f7484b87a60f5c1c983971f023e1c6c9420b885200c403c80550c9a1864325820b1aea34bc0f4884b1af2402c2ce8591016e30045fe86bd0d8217243cd878d0e721ca4226851b07ad212e214803100f2015421e8d6d072e212c7ba8b778b1e35da425c7270e521e743c687330d820fc405b840f058a1aee64783e91a89082e214807900aa079c35d900b088202dc35e86bf0d821e6c3ce878d0d521b6c394820b090e2ddc4258fab02b205dc0338007005e418466485911959212e060803110952dde03c81e700aa02dc361877f0ec61afc3ce86db018600c40c8864f0a4641148138295091e084c6918cd084171b043c687290d7e1e7436d86bd0f361ce435481e7017a10a4018807900aa19341e983d70726001c007840500ce06940cf840902b20d140dc84471fca14f40fb85910416340a35dc1e701860304214807900aa193c5bb86bb090e406405b82c7059634f4695848f09120a546688d3b004605fc0a850198d76121c5bb843d0852018c35f86c10f3a1e3436d8729014241846718fab02fe0f8a7d5c0c10e5f0ca40aa46bb887a079c061842900f201543278da3016e0b1c16590491a560e5c1f4829107a6321414b872f081e1aec8394da380aa1afc360879d0f1a1b6c39480a107a52dde21e81e7085200c403c80550ca61934328855b1b4602dc16382cb209234f46958d0307d2150c20f8c85081e2dda6d1c43d018210a401880550d7e1b043ce878d0db61ca405083d320c2121c4258ce399c6163c69e848f19a1338e6d1848f19c5) (ReplayFast.packedGroup 6 0x34f46978d4108760d146ac8f8716450e1e13a800f057a00c41618d2f00ca3502161c07900aa02dc35f879d0db61af43cd86a90062064481380690b22000c6bc8fe703490af680582c30159086632a800f0186193c0c881df070e0a4414a821b05720a5c013807900aa02dc35e86c10f361e3435487390e520af44578441043234a46c948af8c9a10142048417089217f483c43878c3216743288609142e355215ecd2d20de359a0efc0c30c96193c21f81df070607a20efc64f0186192c1c181de8417192c061864f070e0c647b28d2c83bf10fc03c81df1a7a35d416582bd204d077e21e80c3001e01e402a864f0416077c14a821b0ebe34bc6ab8d1f057e400a3afc00f00f201543258651205e1b6605b80a10b121a7630585e8841710f405e80c3001e01e402a864b1fe602dc35e80a10f36162439c85e90be211342248ffd081235b46ab840f08163cb4647895d1ad1077e21e80bd0186003c018807900aa192c6a18d451a560b0405b90270d7a1afc6d185890f361e74243848f0bd21aa437f86db19a617c403482eb1ede00b40178297190e3c9c657400f8416003c0158d850056109421784350c9a192c6cb8d8d207e14da015c4250c9a192c214842720ea14dc81f8d82801f00ac00781e70d39003e007802b1b090196326864b0c9e0d143318b46801f082c1698a370056082c1698fcb00f2015403286d9203e02dc6b8800f00f2082c7e582d30056019436c80310c9a192c32781df068a2d1c3318d9a8db3015432585ef1a9a16246b88b69058e3dea34cc43f1b2d0196015820b1f9600c4032901f1ae201e402a80b70d7e1e7437e86db0062193432781df068a2d040d2800d20ad077e015904f04150196326864f087a36346b890491a9900ae10582d300c200ac03281e70546077a290c53b06ea14da032c6990056082c03c805500ca40ec05b86bd0f361ce429086d91ad63f2c018864d0c96193c6c385371b1640fc6a4834516821cc62d68d828db33ebc6c3452180f201541058065207602dc35e879b0e721b642908d6a8db300ac10582d300c23ea42a182a31a150196015820b1f9600c403c80550c9a192c36c8731203e02dc35f879d0e66003c6a28d791aea1ab429b903f1ad9003e360878d0e521afc3ce87330db6082c7e5803100f20154326864b0ebe14ec29b8487207e0f4c032800f20811d7e01880791b4a35446bf86ad1b1d1cc610582d31f961cd43988d748e6b0154326864b0a7614dc243853d16491cc6031864d1aa241ac80e8d8e8db300ac1058fcb006201e402a864d0db2407c05b86bf0f3a1ccc2908d451af21ab47558d6c8a4300ac10582d300c20a8c361877f0ec614541058fcb00621934325864f1a46198c5a38521068a150c68246d98056082c1698fcb00c200c403c80550c9617b42f886d90dc20a8c68446e18a2a28947f146d984160b4c015864b0bde16242f685f11f960184151807900aa018c32686d9190202dc80e80a08db3406c792402b84160b4c325864f070600aa356c39720411a66105864b05a63eb21fac64d0c96193c5a38b3d0a362cd20c9c1e71ad500ae0c98d6b04163f2c01581930062193432586510c9e362c6a4834516822d1c2e486031685064e015820b05a63f2c018807900aa193432783f503ce077c0f48d451af210ec6b683970b5a35ec5a0873503261e3405589a70d5a323c0e98f39196d0fd61058fcb0056407c018807900aa02dc1fa86bf0f3a1ccc34c8d751af210ec6b683971af51a661058fcb0056407c03c8055016e1afc3ce86db0d7a1e6c35483f5006241747e58d5108760196360878d0e523f2c7f280651a950fd6015807907ea35e4457858b1aed0fd603c8055016e1afc3ce86db0d7a1e6c3548515088200c4326864b0c9e0fd41a28b47205206840d286631b0206e4074800301da0e640338cc9080a056402783bb02650fd661a820a8057082c7e580310c9a193c21f843d03d200ac13dcd6b1a9241246c141e983ce07a46ba402b887e082c7e5807900aa3df405b8bf100f201547be80b7087a10fc10582d31f960184018864b144a320401582c71ada0e5c34c85e90be21b843cd87250db21cc41e983f5090e123c244827b19ae35cc0d2817f01d20542370c0550d521ce40358069089a05640b7802d0a7a32dc64781d31d911a661cb803100f201542c48f750e4a1c9c3cd879d0d521b6c399806907ea000c13d81a48057082c7e5807900aa3df405b8031087e2894640843d017a0b4c3258d450d320e5c01585e90be21b8429e853f1a9e1d7c354879b0e4a0f4c2478cd302fe08423afc05500d601a40ac816f005a3b2465781d3190d1b8603c8055089a1cf439f87390f1a1c5c3cd86ad0dc21d7c034852100060dc40d24a258ca619440f885430ab62892015cfcb00aa16247ba87250f361aa4035806902e2059c0ba816f005600b40198c8119a6353c6578c871a8e074c23d8eb69efb10f421f820b05a63f2c018807900aa192c35e86bf01421e6c3ce85890d521ce436d85e9204a17c4224844d1efa35d46a8905d868a41360d2800300d13df6204864b087a02842c485e9017a3df47fe8d6d081e3d546474ffd80621934325864f1b460d1428d8b469efb1024325843d014216242f480bd00f2351434c840f190e3d5617a809e990334241638d0497e335d41638d50944b))))) (q (q (q (ReplayFast.packedGroup 6 0x162401582c700f6000c02a864d08520b9439a820b016e0b0435e86c10f361e3439c872920c6112481b8d8e944b000c06880c901aa343c64c8f4919f11d7e001843f041610f4212802b058e01ec16b80550c9a193c05b86bd0d821e6c3c686a90da227243af8cf90d3236840db8cdf01d203d450bc48f205a33024e4c00300aa19343278cf51b4206dc66c80f51976257601790308ebf000c02a864d0c9e0b0467b8d8f1b4206dc66d80e901ea123c8168cbc8d3f000c21f820b087a1094326864f058233dc6c78d35045736840db8cdb01d20c84808402b85ae000c32a86530c9a193c34f822b1f963534676802b12de06dc07a875f16c222be07080e703b91d7e0018ced1b42334c326864f036e03d4657815d005e043c02a843d087e0e1c6a885c90de70fbc033c48f00ce1b661e986ad8dbe1aa2267c0030c9a193c67882c31a8908ae172869f05ae000c21e843f099e17241c3820b059608aa34fc0c901aa2722115c07d084a0b5c0018055016e1b043c68729058233e434c822b1b423dcc66f45c9800619343278cf505863522267c0030c9a193c67582c31a550e1e001864d0c9e33dc6a582c39ece06da160c003021e0fac018420b83d607bc6708da119f500c603e80550c96001c05b85890d7a17a43cd85f120c9001e02a807d0d3e3dd2001c00301a603546af8f43000d003e6978d790c9a18642ce8d6b0b222ff2003c00301aa032406980d10062195430a864d0ca2193c6af8d711a1e27241a2800704c2349418886431b3229ac5a2830b068218f4660891b03063652003cd710c9a193c69c832906362b62001c2c11e3e0b0400380031ae23614007820b084a031c001842f086a36346be8d968583082c00184ce84f71bcc6b3420b801e082c0528f1f0417000c6b8800704f6000c0078031068a192c327864d168e2d043288609070e366a003c00704163f2c1c48d4484f7000c13d807900aa001c007820b1f96403c05b86bf0f3a1bf436d904f1ae2000c007803100f20d140d281a1001a03b40dc827f052e0a6c14c8cc119323494063804d017a026a15ecf9b1a8109ee0f38d708417000c0188d7103270ca458040078006003c6af4003801e19440018425085241b43058006815b0d141908ad8800f10a42168d8b0c9610947ec85e68007003c00180a5015a001c0c98d6b1f96003c32880030c12001c018864d0c9e362c6a485fd068a2d0a0c9c0ad001e19440018609000e00c40c941df8c9a192c2fe86631815064e30c8d8b0b3a093a056c00f000e356a001cf1f000e003c018864d0c9e000c7e580c7087a09ea001c0070326001c6b58007015a01e402a82c1016e1af435f879b0f3a1aa436d82bd001e001c05682c103be3f1c00141df806201e402a864b0c9e030c21f81e91a6635ac16580b70d821e3437a81df0b1217a42f88f2d052e2c041488319016235220efcd3300aa35847b640ad801e356a035c60b0bcd001e00780310c9a18643258651000e18240358f47015a167412782c31a5a16447a58bfc80d7003c32880070c12077c01880550c9a192c0358fcb0b92082c0f381e91af214ec29b85fd049e121c29e8ea68417001c0358fcb203e00c400786510c1217240ef807900aa193405b86bd0d7e1e6c3ce87390e66082c6bc8d450bfa1ab422490371ad9082e003806b1f96407c03c8055016e1afc3ce86db0d7a1e6c39c86a90062003c32886090b92077c10582bd868a1b62105c64d0c9635542fe8c0b089a198c29e85371aa101ae0078651000e18240ef803100f2015430c900b0b3a01ac05b81e71af2093c6ab406b8c32167480586510c12193432586bd0d821e6c3c686a90e521bd429184870a76082c127904500be01aa127c5fd058501ae24380551a824114034806b000a0564127831902a9082e30c859d0c9a192c6ab8d2d1ace358c050c6630b223002003c1df001e192c328800705c63e2a003c00f03be031c326864b000e079c0f4853b0a6e121c29e8f50800f077c007807900aa192c0508ff3016e1af435f86c10f361e743c686a90db61ca437a86d9068a34bc81380b100d201ac2c48319000e05642f783d3017e121c09f815519ad0286007820b014240bc15f8d2e8143077c03c80550c9602dc001905305ba3fe4050400380f2015405b86c10f1a1bd435f879d0db61af43cd86a9006234ac6a28069000600140d28367049d082e0078d571a86414c16e875e83bf003c018864d0ca2077c7e5820b1e8e18242e482bd03ce07a46bc8d45087617f46b685ad18050af6018800f03be3f2c1058f470ca218242e4901f00f2015432680b70d7a1afc360879b0f3a1e3435486db0e520af436c83451af217f42d48c028db300c403c805520991726326864b0c9e3f7c6b38b41168e0e1e2e48b42857b1944304864d0c9635146a18d550bfa302c60186630b9a35447ba843b1a95082e0ef80c30c96193c21f820b03d241547a7420b8186192c3278383041508666b1848f19a9082e21e80c3001e01e402a864b0ca2082c7f986d8841710f40ef8fcb0186003c03c80550c9619446a28d4305821b620efc00f0062186432881df0c12167415e821903ce35e416185fd0416355a161c64d0c96302c60185cd17fd082e02a8d2d041616442e74219801e077c052800f03be0af410c827500f2015405b86190b3a194430483870586) (ReplayFast.packedGroup 6 0x352c66981eb059d0f6602a8ce51aaa35040f583211e820e1a1bac2d10c9a193c0db80f501d23684001810f00aa192c105822b059e35246c38d3519b632f410b866306420574572814104f21b4c4f6877f05de1bdc58e85c704a90b3e326864f036e03d40748da10006043c02a807d086616b46958caf19a6057419081410da61dfc36180b701a203246828f49190d08ae001820b0c9a193c0db80f501d2368402a8d551b4a0e1c03d84390da61dfc36182cf016d001e015806700060154326864b000e14ec243822b0806101c204802507260e643358cf319fe3e0c019843707b21c943cd871f075a000c2d9810e8457019c326864b000e14ec24385370056402c30d822b1b420dd2115cea90006015467f8ceb19ee17242c883971fb60f64674872d042a1d9437c8250800f00ac30c859d2016019c00180550c9a192c1058007080e00941c9866b19fe33ec7c184370cc60f5445987290f1a1b0451280b6800f00ac30c859d2016019c001810f0c96186c75480070e62368439a832f09460b44044807b0a4616b47c38d8f19b6198c11545238c9a193c0db80e91b42000c1058ce5208a35041908f99059f034406485a8800f00ac75480030416402c033810f00aa193432780d5000e36840db8735065e03a407a82d101120b3c03d80b70d821e3439486d10a460e1c2478f44800f0354754800319fe33ac67b8591000d1cd632a86530c9a193c39a45c98006408a033c0670b92030c060802b0e623684326864f036e008c59d875e8e63000c67c45c980ce175c2e48d848baf030c001810f0c9a193c2eb843b19f236340db85ad00460a546a645c9805618642ce80670006192c30d8d9b19f234e46cb85911b42198c66f84a30457123c5f140898c3216746a882c10455019e06180c10056193430c864f00ce17243958da1036e008c04445c98006019c2e4820b0056402c4e445c98186000c0878d9108761cc42e449c981aa109406180550c9a193c3958da1036e008c07480f5052a35246998cd9197601ec190815d1ea51cde2128003021e0154031807b016e1b043c686d1070e16b469a8cdb034632f21c3c05519ca33240d18d4080c71094061805500c60e1c6958cd300fa0c8405b8f571f3d1cae0018cf48e2b035421280c300aa001c1c3868f99b632f42e8c07b088f00bc0ae8e9280cf00ac0338da100620304326864f036e008c30c80c3011316543af40318c9e030c32681b700460a5407a80e91b42000c087832f006210ec044837183d6339466d82bd8b5a334a044cfef01aa1094001810f00aa0224160807b016e1b043c686d1057a01542c88ce51992068e1908d1a811318642ce80d5084a030c02a864b000e364c69a838719b632f410b807b034500c66d0832f0c32167432780c30c9a06dc01182951fde03d4074802512de06e406a84250006043c02a861b04161104251840508120b3c018904300f602dc35e879b0d661ce422484470a7a150c1fa827901120dc42e385a99a2e3d2464f43718c9a192c600851b17a10b3e001820b0c3216747f780550c9636946a88d3d19c2331403d8591042e068e190815d0ba22c4a018cfef01aa000c087805500620b0403d80b70d7a1b043cd878d0e721ca422387370a2e33940d18d40858335542c88d2a806318642ce8fef01aa0154115807b006108ae3258d551a56334c33183211625019e001810f19fe019c7e585a919d9019e0018cff059e0354212810f0c9a1864325859d19d616441158fb1087633ec0338f7e8457000c02a83e90d1e31ea033c00319fe33ac2c886190b3a0b3c06a842500aa192c105844119f6198c4598031816e1af4360879b0f1a1ce439487148057000c32a86530c9a193c16b8a25005633c44b781b7003a03d416080030e0233c4326864f036e03d465b815d1f760154212843d087e35b46ba8d6b072e019a015c02b0c960b5c2f682e505f22d82015c02b144a000c326864b0c9e186c212843d087e082c395803119f21a646c68da1036e01f466f84a301d2123c5e98b3506e208aa395c003087e082c2128a2505ae01542e4807b058e02dc35e879b0d522722018c003087e082c21e84250056289416b864d0c96193c30d8031070e33dc6c7807b058e36840db8cdb094603a42478bd3166a08ae1b78f98806308ac7e58003087e082c21280c1144a0b5c02a864d0c9e00c46d081b7004603a407a875f0b123dd4003872b058e1dfc6a88cd3195e1b4c457c48f20591d7e195825e806308ac7e58003087e082c21280bd144a0b5c3258ced058e00c400384090816103c2c48cf318f617a40258f548457000c21f820b087a109451282d70c9a193c3af8d35070e33dc6c782cb00f608aa3afc003087e082c21282d70c9a193c3af8da1036e008c14a88af058e28de1658d2a915f0e5c03e8a2500aa001c05b86c10f1a1ca467183d28ebf000c21f820b084a289467582cb000e1bce2c78cfc8057289416b80030caa194c326864f005633c44b781b7003a03d416080030e0233c4326864f036e03d465b815d1f76043c02a8425087a10fc6b68d750de635aa015ca2505ae000c32a86530c9a193c3af802b19f21cd64b781b7003a03d4160c8af018900ae512875f00061954329864d0c9e00ac1608cf512de06dc5b080f5115d0b06512875f05c900ae32582d7144a1d7c2f685f10bde)) (q (ReplayFast.packedGroup 6 0xcc82f4063800633fc21b8cef01a6194421d8cf90c1233ec2e981de806310f406340098c9a00ac00180550c96002405380b5041610ec29d8f81028a121c1c983991b4233cc67a80330db201a2004c007205e1934001864f0012356c67a8d3301a636840db80f506e90026003802b205e018c326864b0c9e186c0048da1036e0cbc0128407006210ec66f8d391b36365c25183210cc6123c57d4009a05e018c001805519fe33bc6758f83086e034c81385cf00120942031c00300aa10f48298f81004a0e643358cf319de33d46758ced0066034c03486a90f361bc43798d608057000c087802b00ce3f2c2e48da106e200ac0338fcb0b92193432781b701ea001c0688da11fde018c02a808919b632f46a5802f02ba01ec05580b7084a41b46c640ab80aa0a02044c02b00ce3f2c2e4864d0c9e06dc07a800701a236847f7805500fa022405580b68113000c0878fcb028e015435e879b0d5202242d6895d195d022635e879b0d5201544ae8cc880cf018c3958da100ce07ac66c4067800e00ac031900b0e56193432781b701ea03446d084470056402c00380630e5636841978067011202ae219880281131b2c03e864d0c9e06dc07a80e901a2368402a80b70d7a1b043cd878d0d521b441c3808901563fc46689031195902ae03e8055016e1b043c686f50d7a1e6c37f86b3052e000c08782eb0b8e2c04799825307d6001410a8321010e333c1568c788113015466a8cb3034634b2033c64d0c9e06dc07a80e91b420b3c1ec40638056001c001810f00c63f2c2e48da101a201ac1b885c90c9a193c0db80f51b423fbc75480550112019c3478d4a80cf193432781b701d236847f78003021e0154325861b00fa051c05b86c10f1a1b44033853b0a6e121c24f85510366050a033cfef00aa01f405b86bd0f361aa4001810f1b42193432781b701ea25bc0dc85d700ce02ac2d6838d0b5102262e4864d0c9e06dc07a80e91b423aa4001810f00aa022403e80b70d821e343688147045216b4822902d199108a602a8caf115e35420a3c2bd19c9022602a8d4b19b632f46c7807b02ba123c34b406b9aba350c2d68d6680c700ac0038003201601ac6d080630416051401885d680c7001c015900b00d6193432781b701ea03a40118da101a2192c30d81470a4200ac805800700d63684068864d0c9e06dc01180e901ea051c7548055045602dc360878d0da20a740158007201601ac6d0822b0c9a193c0db80e9065e0344754806301121b2c14b82288457186c25186190b3a01f46c98cdb1b1e3e1c2478874845318642ce80550a463cb42c8869306ce08a2044cd5d1fd6335410c807d1f31018e0358da101a2193432781b7004603a407a81471d5201540318089045601ec69041478c9e030c14a873680d718642ce8ea90006192c3288cff19de33dc675859100d6182467c8b230bfa0dcc61c406b8b2201f40018cef01a6015418d82288057001c01580c70056001c37b8da1028a001c01586f71b420344326864f036e03d475c82dd01d240bc02a864b087214ec243806b1a5633446568d3500f605740a186d30efe1b0c35880b680d700ac32580070ca201ac015864d0c9610e429d8487000e1bdc6d080d10c9e06dc07a8eb905ba03a481780550b121c546b0807b042e1be47d187650daa1ac466d8321028d1ac61978003021e0fb45804439800e00ac37b8da101a2193432781b701ea3ae416e902f00aa10e46958ff119a232b469e807b02ba3e947494439800e00ac37b8da101a2193432781b701ea3ae416e902f0e2a1cb435884388e5b192c39685e686eb33641ba8cba8e5b194430546b1842e01ec02a85891f46358421886f919c233143b2832102ba1ac238accaf06ea334a37bc00319ee000c7e3869f99da16ac08744479a6a10e666d8cbd06eb0c840ae87f6828b000c326864b0c3607ac0f1820b199a14ec29b8551093d034606880d31ec63eda031c397085e01f4817864d0c9e06dc07a80e91b42015405b86bd0d7e1b043cd879d0f1a1aa434886d10dea018c0a2829d99a232b47cb902c828b193432781b701ea03a46d08055042e004c0178ca3064202c2031c64d0c9e06dc07a8da1195e334c0a28d2a8057001c00180550c9a193c0618425087e2894105802b1b4206dc01180f5052a0b240318d8319b232ec03e844680c7001c32780c30c9a00ac0db8023052a0b2407a8da1000610fc10580c100c61d7c2c4829c85933fcc8078d42853b1c546a68d8d1abe01ec14e4067944a0154657895d19a5018e32780c30c9a001c01581b700460a5407a80e91b42000c21f820b144a109402a902f00c601ec05b86bd0f361aa40338a251a72337c660814582ba3e22033c007205e000c21f820b144a193c061864d005606dc01182951b4203a407a806300f60cbc34f8b008057000c7e140078006043c02a864d0c9e00ac0038cf10e0235e40db8fbb004a03d465b815d00ce01ec16485ad1ada101c212843b144a35d40f68e9280cf001c26782d11a89001e01586530c9a019c0038fcb05a61cd42e48403080e27d45b0400780ce000c326864f000e05142038cf5004a06da0a2c0070056402c0338003021e0154326864b0c9e1cac6d081b70e6a0cbc07480f505a20dd429d848707b210e42d68d3519b632f410b832102ba0514369877f0dee34fc12a44399b42) (ReplayFast.packedGroup 6 0x35048068d8a814b00ac003832f1a8a352c6958cd30642355430c8d490b3a0b042d38b0e805700ac34f8cf68057001c015832f0c9a186c7d384a3014a02b46b68d2f1ad635d466b848f09c60c7c57b40ad8c363e9c251864f068a2c0481e80ad1a6a360c6c78321091e2b5a056c61b0946194c327903d09c634f46c3832115be2b5c1f5848d15aa367c1ed841a814b0cbc001864d0c9e31646278c611d4602b2015c32f1a8a352c6958cd30642334c326861b1f4e35242518d51091e138c57b40079e6202940039023034a00aa069cda50ca619440d1402b8056039402f86530c2a1864328861b0b3a05140be80d3090e084475e80670a7a06e40b082670b060f741948603029e009407480f308fe0f3c20481b3068a35b46978d7903f635c20d9cea91ec206cc0ce86dd0db61e343ce87290e76212c2228d890bf2362a0a2c02b01ca194c326864b0ca205146b68d6b10fe138c10c8d74828b194c326864b0ca20d140a28d93200a198c10c8d8e828b194c326864b0ca2051410cc5370a76125c2af4145868a192c32781450b5a2d9c3318d30828b18642ce8d8b1b4a138c0a241a38ab6068c6cd41a5800e02940d2802b01a605f405e84410a5208420fdcd771f0a16b42fc8c3083bf2ca45b141a5814a001c21280331e623d840d28d6d1a6a360c0688d93016e1b043c686f503363e820d2c0071e6202940158f61084a00cc0d28d2f1ad602d437741a5868a06940d9c2831b0906961a286190b3a3d84212864f034a16b41f98b5d0f3a1afc05b80d91a06164468541a5884a02f402f8d411a2e085c06c80b70d7e1e7436d86fd04fe0a5c794819d01d203b466481790652053a0d1c64d0c9e0d140328b3d0a86345a0a2c64d0c9e0d140329019167d00ae00186190c9e31646308c6718e20d142d6859d138e3192003c05f05ae001c07380c5000e039c001861b087e00ac0a28c50805710fc00380e70006186c0d1802b028a31b20d1c0e70006186c633814581a6126c033c17d09820842015c425000e039c05280331e62138c015879d0e4e1d84033817d01a6121c28f853d0421034e0be805f0e5d019e2718f61087e109402f80030ca6193432586510c9e31846328345072e2d1c0338b3d0a3e15542438bee80cf146c1e9402b89c610fc21280e70ca61944399806702fa00ac6b88d6b072e0fc42058d6907b61554108402b887e1bf436d84e30c9a193c1a2802b0b6e2d02033c6fd000631646308217068a16ac142400785ae017c0198003000e314467c8ce701ca019a003c00705c9003607280c4800f02940198f31084a10fc00380b501a2003468a80d90d3103466c680d91a1900361a280ab1ec21944329855b0c9a192c327861b09c600345a38b3d07ea1e7428d849b0e4e060448d81fb0f26342a05acd7101b23422006c6fd0db60d140068f3a8157000c62980d918d102960528d551a56351430c86511a9216746a682c10652180c6a9831b0bf22c42052c00318b6039402f82d7018a352c6768d45087e02266a8808589c6064a033c0d9000e0312019c033058e0b146974033946e3512003cf61087e109479880b7000e00cc0338fc119e1019e2128f61016e1b043c686f5087e019c6978d6b16ee3582033c3191602066c271831b1a7900ce2128f61016e1b043c686f5006633ac67a82170de60952019c4251ec202dc360878d0dea10fc19480b11a5e34d48038d3c805709fc006c00d042e069469a84e31a7900267ec85e8800f1b0c3bf87630d7e1e7436d84251a8a352c6768d4d1aa2341427185430a3e121c7b74003800e000c052864f1e3a000a003cf430007000c02a864d0c9e001c0048cf11aae1c046d081b701a2008c01280e901ea00ac6b68407080a35ac0618425087a10ec20484cf052a407c6bc8d7500f607b40d180b68057000c004870119e2193432781b701ea32dc0ae800701a23eec087807d005634bc7e58d45059216b46bc8031006607b46ba8063887e031a019c0551d2500c62178d6a805701f400180090e0233c4326864f036e03d465b815d12de06e400380d11f763e24355879d0d6a00ac0f08d091ae23d24647840f010900ae00380091aae000c3808cf10c9a193c0db80f5196e05740688f890d521e6c36686bd057e01f407480550c9602dc0a184250862121c29d8d748013001c00180550c9a192c015800900c23f2c16480310066029c05a820b087614ec7c08403028a121c1c984091b4233bc67a8cff07a633e43928ea5015500ce326800300aa192c328864f0c3600cc6c58d5b19ea35240698da1036e01ec0128407080a109421d8409016e36143048d8709461af42fe81df0cc61e6c5f687390a2e112a019c64d00aa193c30d803300c625bc0db80d1004a03a407a8407080a109421d84090946019c04481a3016e01ec03b8cd31aa2321c7a488708347015435e86c10f361e3439c86d10156337c50b8d96815717f4224408980aa355467285d11991019e0dc8003021e192c6b18cd5043232cc6a18d670cc6404c017815d00f609e47eb8a210132322a031c00300aa19343258cef19963cc467f80d3086e02dc35e86c10d8a1e6c3c687650e721ca43c080631f020e4c1e98487091e14ec67d4033800601546d08cef1e6233fc0698437016e1af436086c50f361e343b286a90e721ca43c080631f0200941c9839919e6))) (q (q (ReplayFast.packedGroup 6 0x1ce436881e502b205f466b831f1fa902b66bc8d2f0c3216746b5824f0b22066459140678c32192c3288067087e02b2033cd571a5e35d427183291aea07a40018c6101c60afc02c80791ae2068c35f86c10f3a1e3436d86d100ce335c077831f033e05040dc81590411019e071805d0ca619440be81550422019c2aa4193810a001c384408985ba17ba042c079000e000c0f3902f010a02240c98c671a6a35746c98d8d00b210b406d85fd016e1af4360879b0f1a1ce436881e502b205f466d819b1fa907960718d190421064e04280070baa0ca42d38644810f192c043836915e1029658885cd0b01022600381a5000e02141c4902f03ce01e4696827b1ace01646af8d5b03ca0e5c2c88f78810b001c82d8655000e022416e864f05220a5410d82b9014a037c00f80c5087e0e2404240a5800e069400380890caa0b743278291052a086c15c801f0006064c21f80c501ba0292114c6530c9a192c328864f1a0e358c271855b1abe150c59e836917e506968338d5c8113001c044905a8347036c21580b6832702140d18192810b02146b141a389c606861c68d1481db000c052c1a318b902260038089071234b2044c007034a0294044843f01d906762138f9481db18643258651015b182c2cc85e68113016481781e7015a02241a28217010a365c21380e300f2358c06d80b70d7e1e7436d86fd04fe0a5c3818fb303723314076819c815b1954329864d0c9e0ad420f80ad068a08a40d08d5f1b2e0a6c27189f08453021464e41a18c9a193c20789ef16420a6c2718d62815b1934325864f190e35446a684e3081e2c845be836f06522ba2052c007034a40bc329864d0c96194405280ad087e14dc7b5853a815b037402c81e700f206cc1a2821704321afc3ce86db0dfa09fc14b8703015a06e40d0819d01de40f210cc1e51abe343c6cb80d71fd9079621380b701b6036468340ad807e037402e86550ca6186c381809f03ae106c079817907b6237a052c6510caa001c329864d0c96107c0ec80ad087e14dc29d855f092e0cbc05240ad8caa0ad4329864d0ca2193c2ad81b3068a02b4271898b16422cf44f8808103f231fa0d9d0091a85069681781e700f2000c62c8c6918b6317402c80db084e0d1410b80b70d7e1e7436d86fd04fe0a5c14d8299188e315402481a51f66037c625809b01da06e40ce41a58006068e1c68c5281a719443018d9b193e369c2078b8480cb138c03280d2832b136c2af40a58caa194c327841f03b206541a2808703460c8469c8d03014a32120d1c64f199a337c0528c78832b35346828d2b190e334c20781bd064225fa056c64f193a34546cb80a5837a103c4c440a18ca2194c2ad80030c9a193c7518c6d18d2314c2a18b3c810f19343278adf15b20fac56a4007814a18642ce808719fe33ac67b8cf1000e0fa43298329083e0c6c0564087800e09d404386bb1fb6347c01b8d2f00b202947e48d6d00f2402c32782d1052a084c6b583970142335c07781e500261a443ce86bf016e033c6b840a19a5e02946bc8d6b0b2218642ce800318c2001c13a86bb1ada193c16882950046007c1f486550ca60ca40a7841f1ae205e40be840f03b632944cd408783ce01e4052800707d2194c30c859d01420cbc20f80871a6a336c6c98f8706422c3c2da8aea810f194c1f4841f05a2193c1488297052a18642ce8f61042609d404380ad0346194c20f864b0642337c63c8cd9081e06542c8836f172902b61f482750c9602b40d99033034a34e2056c64d015a2bf20d9c64b0b22361464981a5881e2bb42e68af0815b2c3c1f58aea810f01e46728d9b0df63fdc6c580ef010d02860528ea91ec2193c00382d1052a008c00f8291052e0fa47ed82750caa194c050841f015a03940628329029e055c0bc818102fa14a40ed8ca5034a0c6c8198d3b1a72340c2a28997081e066a0d2c64b0c9e261c1b4897c81430294327800705a20a540d286190b3a000c326864b18b231c46328ea3014231b2052c64f000e0b4414a83e90006194c30d841f036610fc0528cfb19ea33c467b8c5119d633e463d81a5081e0cbc66584a30642123c57340a5800e06cc21f865307d2107c32782d1052a09d4001864d0c3602946308d6d1ae21aec6ba8d6b034a103c2718cd70946123c5b841b38c9e0b4414a801f0c963ffc2f640a580f2029400382d10c9e0a4414b829507d23f6c7b08fa7209602b40d281b31a6a336c6c18d8d192a363c165832101de07ee24780cf1f3106ce7d3832f1ec201e41f4864f05a20a541098291052e3f6c0d980ef200e365c6c38d27193a021e1cb8037081e033c043801320721ada0d9c653083e1934325864f207a337c63c840f16422df41b78ae8815b000c0568c66834b008c00f861b0652053c0ab8181093502b60018c5918d2315462382cb006e103c067800f9e56021a003c6190c9e001c052902303ce35b46978d451af216b42ce8d6b001e16440cc8b5c814b02946788fa7041502967d381e880570c6c0d14007814a00ac003832f0c3216740568d6d1a5e35ac6bc8cd70b2216b47c740ad805618642ce80a52046001c197864f068a02b469a8cdb1b263e1c1908adc815b02940159023000e0cbc056414586d625f2056c345015a18642ce814503470c7466841458c9e0c8466c8ce5028e271a056c6190b3a193c56f8add0b5a) (ReplayFast.packedGroup 6 0x193427a40c780be053a05bc05f02a902d602f81568163017c0a940ad80be0542055c6230b0d029631185848143189424240878c4a1202041c62508f901f6312848280d7189c18b40678c4e0c42032c64f06ad018e32783508077193427e40378c4e3b0a01ac0611d15000e0018c6e80670ef420d40318d16197a004c4c70c81001e004800720b635b2003c00703223684195810f0012000c326864f00fa00ec7a4896f036e06e40e58023003a00cc3808c611aae323c65b805701c6033401a80371f9635142d6829b1af2020c17080310d6e031412f8d6b0f1a10fc2c487291ee635d201bc00700763d240198c8f12de072c65b803503221c0402b80091aae193432781b7004606e403e8da10656186432586511a5e0c7c01b8d45052a0b746bc86050b2e35dc2fd80a5163900de15f80cd01620a6c35c4033800e3684004803b1e920644195810f00c600cc18e803680c70e2466a403b80121c240048389202900ce329841e805703ac0ad81408013001c6d08191000600247e5830704ca0cac6308c67189e316c01582c70b5a0c747a480e7007631c2015c009000e000c633800318a6078c03e82d31f9601846d0864d0c9e064c2c4875f004606da004c0071b42064400186550c2a1934327832f00123d244b781b70396008c032803300561c046308d2f191e32dc6a282671f7e0c4c68f8fd1063e019a015c64d0c9e06dc011806501d225bc0e580e71e9206440878da1005600ec0158653083e018c0358cdb02be32f2033c30b139501963278fcc80c7018c329841f00d6352c6c98cdb1b1a325403d81eb028210b40678f5c8077193432781b701d200740c8810f1b42194c16b80c5083e109421f820b006e352c66d8d8d192a363c6c1807b03f500de0328b008013001c6d080630322000c01b870118c235b46978d0903c201f41338d1f1aee0c7c10a803b04ea1b2c16886bb05ea032c004900b1af23f242c68f32807701f469780331a8a02c437c87650d8a35c405a9000806f001c0c88da1065e043c01b83e90ca6107c0568067160100de003803704ce00ea042c0f5005101ae580814707d6021c1908d2b0b5a350201dc0071b420cbc01980ad0c32088c580805d1b42018c0c8810f0ca601f41f683ef07d602847af81eb063a021c20f841b036a00fc042821701621be43b2869b00d60ebc01480e900260594654803b1a0102161c58d0280d71b1436a80b7028203ac65480d919810026325800880cf0fac7af831d010d01961f5808680c7015c02c8cd0806f06440878da10006193c62c8c6718a6313c16581e3064200dc63885ad18b60b447e28294806f01f402c80030c9e0b5c63480ab084e02dc360878d0dea00dc12a8213042e0a5462d4037800631bc2c78c64800f00dc13b8037000e000c1328c50806f001c7e580030caa18543268651006e31846b68d4502fa355c13186431a3e0acc188829900ce138c6ba80631af216b4032406793a60cfc5154037800e3f2c30a8651006e019c1a2808504c6190c82d80c70c16018c1c4864f1aca01ac6b38d5f0bf22d8a063c6550c2a0c441a283891ac6138c0634085806e000c1c48c5c80cf001c7e580370712350a01bc007006e019c132834500061864328864f18ce31c42d686030b2a077a01bc007006e019c132834501ce000c32a86150ca209843218311010a031e326864f168a0cfc535408583363a8a033c00700063f2c1328c5a80cb35e47e58d451aae000c63086550ca2098c3028d771a3e0acc2fd8299149500de01b80670e1100de0338037034901160a480fe806f0214003806701da079c7e582c900ca06cc1a282630caa185418882b30ca2190c0228f310c323aa42ca80c7006e037432a86530c9a192c328861b013e1c0c20d81d700ea0f6c1dd81370abe03cc07240378c3218542c18653083e034c01b85ad165101960d980650342358a01bc03701a2341c0668c7e81a3035c0658c8a818f016c1ff4037816e1af43cd86b3018e341c68e8c8b037a00dc14f8082818f0a8479640458ca619343278041007e05840228ca50842262c4c883eb1311021600382e100ce19440f38fcb05923cc432580c7087e06cc042822904321afc360879d0f1a1b6c37e8729202e1a747e5808503ce16240cc83d51b0e36146858d8909c6036c2ff86e080cf019c0be800680cf019c0018c6704ca001a033c067000e3f2c798826501a1039624f853481a3079c7e5901f0006193c6388c5b086616b41a2884107e61e7435f80ab016d019e033800705a6000c325843f0bda17bc2f8858901a231846b68d09006235c405a8d6b00b60e5c1ea87250f361ce422684490a8a102c6b983db1ad1034600382d30c96019c21f85ef0b1217b42f88fcb1e6219340f380e51a9636340688d83058e016c21480b70d7a1b043cd878d0e721ca42268ffb07ad03960f3800705a6192c033843f0bde16247e58f31032603940cdc43f16c1066621790468327000c62d80ab18d23194163842700b60e5c7bd4067800e019c0bec00304ca3182056c38b1a1902861c58d0480cf001c7e5826500cd021632886530ab6193c02d8d491b0e361468583450a8620f2033c00318b60d14050400780ce001c13b4067800e000c3288079010a31846b68d2f1aae016415f819300ce35e47e48d710c12036c2fe80ad033a1af4360879b0f1a)) (q (ReplayFast.packedGroup 6 0x1c9c6df47298d5a1be637e86f88e4f055c29c46ad82ae1bf405f83850e3a0304030805f098e137c29c87d10f8a0dac356472583e206120b6c05f00ba05b2380c83310be21cc228813f0e011c86228846e8e3b01741f1425584aa166a355c05f08b2127a246c05f00ba371c6db848d1b8918d605c805d02b207f41088dbe8a97152c323416d8c6a1aac0b681651b551aae02f863500ba36c40af8dac8c6b05c40b781671bdd152e31a84d302ae03042638539094a1bf438e8721018214e402f805d1066222c42f88730d5611440f8854a8e4301847438e7d0b1e399231ac4df0c691c7606080bf00c23b942cd86850bd918d637e87c50f9a055c3e884a506d618d438dc7ab036a151a0eec36303b91be60fe882e8a97152c37c8ed68e2f07f4437471580c217642cd471386c23a6a36cc1050db11c26030805f06f20cba381c7c703fa215a380c4931dba11ba37fc24500cd1bf6030805f06591bee2b685988df31d2c3b346f78c3a088a37ac295051e1bce1ad83528de3006c01080271d1e021a14ec68105391bbe1ae8e9a8ddb037c0e6809a8dd7118c1d0861e8dcb05dc05646dd8dba187a370c34312290c4618883068dbb10f41d084008db7081436246d98f7a1f1c08587c0820b04143e981090fb50416083810510151b4e48885a1121d0716273875303891b462ec80e48d9b18ac31f46cb89a61a82362c50b0ab51b0e314863e8d8315b476846bf823601aa35ec11504111aee28c84e48d730d8c04c82b48d6b0ecc1e28028801f00b400746b380ea09ca358c7410e96124a356ce29063e3982355c13f1c3205c46db44c389863ab2354c07503151a96288841e8d3f135406b469d8b8a199a34dc07503190a7e6f5829f1cbd1a560d0870e8997132c75641c183821a546fc81bf1bc507060e08e328ab314ac2ac46998a32139a0dece371c8e06f46f446978d4a11c20e0cdf50382374234ac1bb037a372a349c6570ca21a46110861e8d1f187c11083548d1b3a2425685170cfb1d4433dc7690a9119e672081bd1c6919de091806a8ceb102c2098de68cd719ac29f85451ca119ae73d85431c9d192607082a9013d19161a781ae8c8718c4333464185a20a9410d828c8c371e843c7461580be1282309c46108710b9617282148bf7013409b45eb85b603122ebc0570d2d175602880288ba715cc30f443781220ad210bc4370b16085a2e8c0f90169173e1b08ef883bb144404c81dc8b93114425384708327158c0c9458d88a216322d6c51b0b57089c2d4c5490b4f06d43d5458d894e089c23887450f4d16261b586348b0f1a14772458588c2034a09dc0f5035d04d609d80170269160e1b282268b03079c3b4455d8106155e30e8ed08a7b0b6c1c2452388b6020a290c6210d0a197a28fc50108b6035a27ec51b044e0e1e1c5854886af0e1c1ab44fb877601f227cc1ab06a913b628e84ec89ef026421144f58a0602640d581da89d708fc0a844e9878211640434425878202821c3c425070d138e3a28476899f1a242af449d88b2035a212c3bd115602ac11d8424892f0f1c052449582960caa242c35d03560d4a241c36906951206282843888ff132423ec07507c911362b88ed0889715bc76844478296132424e4445829612fc24e44398356034a219c3c11da110c632d8602885f03d40d8442d8a3213a2213cf010ead10962db87fc87ff04ac03e43f58ae215bc01443f3896611bc1d1842287e3116c06543ef85de3eaa1f6c35b0cbd0fa607285e10bbe08142ad43d98bc203121ebcf930695081610280c487ab048406b43d38216071a1cbc23f00cd0e4e1e08082870f213c2da88aa86eb1c440d1831c86e70d341b8cf930dc50d5e44b85b311550d4617e834c868b086c147431d80f201dc18bc1f903890c5621e85ea8627114c275431181be0312185c50301990c1e201840707323aca02ac2170d5a0152175c50b03b90b963568ff4859f00fc04e42c981f206ba163c4db0497157432c855682ab0554107421d8c3e0874014856f049507ae0f5832102810b162bb861e8583039c10442bf86c2019a15ec199068d0a863408602853b177c072429b8d0614ac071429980be0312148c50d0cbd09de2868276850b019c09d428389761164350428181e602d213fc2e31d7509ee17e83468333078c0cc4279872a085a13bc3bb0835097e1de8ed083ab075404d42558ce60b8c1c2425380463be4125425182de3fd2077cff5092a03ba127c67f1d5908ae3418e9684531a0c29580e4801f01dc007405b80b6173a10cc0771fad07863278ecc8057078401540698c423aba02ac05500d1022e03b808a842f016c1ea421580b60f4a109c05904a1082e02c82528287015c0a1414180ae0502004c621001107ee3ca878883d31e543a741e78f3e1b92009c78d002505f63cd817c83cb1c7438d41e38e3a1c4a0efc71d0dd906d63b7876c83671dbc3ad41a58ede1d1a0d1c76f0dd506863c18778833f1e0c3ba41938f46064a0cec7170e7d066e3ce872083331e2c30941938f0a184a009c695002505f6346801281df03bc02b8f4c82c3192c78c415b86b23bb20abc6211d9d0556310864882a7188c2c141518c4e0c520a7c06104bd051e325867c821f192c33d40ed8c9619da072c64b0ce9038e325867881af189423f40d38c9a13da068c64d09f1033632684fa8197) (q (ReplayFast.packedGroup 6 0xb240c8810b027606bc07a80e9028507ae0c284e082871e0425984a709422fac2dc8bde827706441d1810b1d5a03a625280cf88ee1d240ef808b83f2070a02cc60b0e8d015e32f832100ae1e5402c860a80af015c02cc2d10699015e32280e305920a5c15c860b043619ac14a80bf05760b64014813b01d2015c08681090216016410c808b0d6e3d6c0678143041e1d7a0a1c3db18c631ac0a18c4c819f34dc6b781eb19b901666468c971936322463b80591905015e6618cbf196a31cc6638cb1194210ac06781ef0bfa015c8344321869a0b44190434d852a007c06243218c8a038c305866b0ec1003e06d850307f6193414b835b035a0d3c144865f001e00a40f9c3bf084505762d885b3136d041664b8c9b0a8631f2007c01500be018409c832f00c2017c02e80530c4210240f6815d001e04140f9810b10d20cd441441f380c2017c02e82190fae317c62b83211899003e6618cbf196a32ac624842b019e07bc165800e82bb32346228c731922325c64d8c77190607bc0ae80d5086a03ac24782cb0bad07b6311873a81b713cc0c8850307f20fec326827507ce0a5c03f82ad0552105c1578097012219141a6838d0cae1e7c3c182c90f3602942b0856d0e020aec16e82d9028e0cbc3ce876f01b61ef442a8b2b175e2edc579820f0b9a0dbc2d88e4b1ce639b473b81f301b210ac79640db931a1f844d889ab130217341b785b11ce638b47368e77085607b406d8f2c8f7b0f4c37486e303423e4c2d78351169617345a8476f8ede2ec23ceca6d155e2ab455a8a5d0b9a3ed434ac6950b5d1e6e3c9879d0ede1e6c1e986e30b663e4c1a88b488f4716c43d0c5b318211e7e44685b3015622221c6c64d0cbe188c1b987830f260e343cecbad0b662ec21c6c1910c4609d43b7838d02161e6e2d989a8871b191409d820f194e32d41c68cb08edf26b43b78b4c8f272aac2d98aae8f070a1c0624373911216cc446434d855a01fc1a687830156064413a87850f2616cc4d0837316591e563c6878a8ebf1d7c29f85451a251e4e59889a306e70bf41b983168c8b0b6c322801d01891e362d885b317791e2e5e487898b722eea3c2ca8d0b662a423c1c1ad051200a443085b30156216a1a6c2ad01560d323c0cdfd1c16150c707474f8fd622b446188790216173428d8e108a83240419c88ee869b0aa403f819104ea15043a78023003a06b407c80f5052a17ac16e82d9041e11b41a687810b6216cc30389b68f0326d42dc860713850d3608583d30dce1b8c38387451f2611c423b8611061a0d342be832706622b6a3bfc9b50b72270a3bcc33f13711dd619f89c48edf042c17e8373038d1db619f88a28e9f1d3c0d74765867e1d6e61e85b9184d1d3e14380c500ba0f8239fc73f0b6216cc44e473f913216e445a466b85ba17b22a0c2a909e6193439f8023035a0a5416e86070e8d11b625285410a7e1514335846d1bfd15063a78e790a82393202cc05901b607bc190842b1ea51cfe154875b0e7e1d82241ca7309062b323b1c823067220123b0c6090e8d1d7e68885431b391d6e15482dd0c8a1d6c39fc6570e761cfa3adc0e31f151d3e2368e0d0a8237ea3a3c747157216c455d47478b7216cc564473f8d2200a239dc8150b66206a129c0f304a51ce623084468e6f0b5415145598d061562276c45509d913d61ae84f48e6b1a243054219805a0862068c50501a10b9628082e48dab144427b46138a0a184a015c057005501a6343806889871a1c26146d18d021b42357c6af0daa027a381c4030802116c21cc39900f90a4e2018401004e0e7c21c82928dab006400d86c7851e030c20040d18356034203dc07900f60d42357c0bb017a0a3c013840085cb06ac381427d89be3ab2128c4bb0105082e1b280ec83ab132425040b386b2018a054c6c70002002c17240a781be0752017c31f02ce03ac01780a9028202cc053820b04fa3fd2054c02f0daa3b1479e86af041602a4128428186b20d4a05bc0b70502063a399c52f0b091cc634180e28e5f013409c472d8e5a1cbc2dd85b9170d1cbe3968c250b7e2e5a396c5b10b6a16cc5c4472b942616f45e447298c6e18b43198c3a8e4f15b42ca471782161632167c0dd059d1c4e02080f302f204ca381c45b01a515d62ba80288d4718a43518664843f087c76a47018d220a5237fc0e5070513c621d84f10a6d17a61af86fe8bcf179c06185e88df336bc0b38df08d6312ac25784b117691ab63568857095a214a356c4b3095221ba31cc45308dd18d6340865e8a971344104414383da123c0a144738c2a21ea191ced10c3a01f2166c01d002a04e4268813084ab017c30e84a2842715b40a9416b8c3a127a02dc6270e2501560fc87ee802302e40ac821102d9001638e84c70d5a09540b3825501721ab40ac82110e3a12942a5805d064600140b584d307c21c0c1d187170c7211443588472800b0354060806100be386470d8e171c2614e4214858f00b600141668212800b004400280548647152c12a80d501721ab40ac82110182018402f86f91c32386c70b8e130a7210a42c7805b04160b3616682cb1c3a19cc70a42558182017c02e82550e4e36da12ac0b90d5a0564108871d094a018402e8729063204fc437871709a60f8431a8dc11b7236f41d1858f06420c8c38082551b751ca605c86ad02b20844060805d0e52) (ReplayFast.packedGroup 6 0xfec0f986b706de04e401480610b3a16c43a788908d6f16cc3d186910d6e042c2d889b68d6f16343b046918b6616c45ee41f386ca1adc0f980288cdf0cc458141f3812e07ca2e3c67f07f6171c3b785b3067e21a43488bbe8b8f0de433f866f07f6202c419836f027200a4030859d067e3ac444988c10fde0154458810b0b8e3802419c5b3103f0cfc1988b0a90170cfc3f3c331162d1f8e34083f907f6140c1ad80a905321c5c062473f867e310238bc0610db30cb41c246b7911a22f443087e70e2e21da2f9c50301a60a24234861d0be60fec06d469186de00a206dc0db00520dbc3a34641959a089c54f46018f52199a0b6c139005201740b686008be7193428180d30c2e0d6c32f8289050e11a434483fb0a060d6c05483f905960054062453f8672297a1b7c3cb048e0292165c13900523ac435b41ed877a0f82007c3f90322003c02986570d121a0c343866b02ba0b2414b82bb0c8a08640f682cb0b620fe433582c9052e191415d8219059613cc326836f067e310a165cf2105960d343b7833f138a2d9408583691c0e17cc702434d867e30f20f6c2750e8e07b42d8827504761f8a0f6c23b0c8105760f68289035a0fe402986890d0e140c1fd834d02b910d619f8c2a88570cfc617434d855e0b362d8833f11810abe19f88b883df0cfc46241ed80a61a2414481ad0a060fe41fd80db02bb1e0c014809103e5036e40d85b1103d014e06d805305760864326850305923c841fc834d052e19140f6866b02ba197c15784f303de0b341b7cf210592064413a83e70c3e0cbc2b085b106de15b4215853f02162ccc21a8bc48a7f264c4df843586a2173434a442b88560d4438781a10b5e17341988b1088572b845af836b0b9a381a1b7c5b10b660cc458442cd8c9a140c13a819105923c841fc834d052e19140f6866b02ba13cc30f832f059a0dbc2b6853f08562cc421a8bc28a7f26444de843586d20d4463a85f688570644281810b08560d4438881a3038607c42ad442b95be2d741b585cb1c0d0dbe166877f0f1215542ad8423094a07c41d1853e859b0cc458a41ef8a060fe414b864503da0d3479082c9059610ac19385b103dd0b2e198832716310576197815c83df2c7419a8c4282bb188c0f785b302ba1d84165810b0f1907be311877f01aa07bc165810b0f110b2e6618cb50cc6331a0f7cb63162a2f241b7810b1969035661480578b7230fa029c50307f20fec326835b0cbe014c39f8289035a0d6c281805680a71934281835b0cbe0a240d680db07f20fec2aa855b00a602a605c80910fee00a2029c623069e1e0c104805300ba017c03082cd0d22056436c810b198632d46508cab1972312465f81ef059610d424780d501511dde0fd87768e7f188c39f40db8322140c1fc864d04ea036c14b864503da0d343a386230cbe0aac320842b0b621f8e5688acf14ea0da4314834b03c61eb433385cd04262b0a320ca73159a120c564836903c61eb42fb8213158117de2e58642885715542ad84dd04110d3614b81af0046007414a8f69085507b61fc810f05ba0d3206dc50307f20fec326835b035a0a2432f81ed00af1e0c01480910ab6108c07387e2801f06441fc80db00ae003c3fe82c9052e0aec79086450432202c41985f7067e0cc41938b048bef19fc34285f705a2190414a822102a520ce4058aaf106616c45584833955e29b413a86810d0a2ad455983690c520d2c0f187ad0cce1734556856d0bad202e3c9880b0b661e8c34287da9017303c2dc8c190d0a1f1a3fec3fb0ffa202c4468811106616c444848338d0a205619f889290170a240d685030052200e1e584228ffb0a240d6865b0a060fe41fd83730f0600a43fb87a30f3e1fde17b84230fc7014415c47c7867e306a007c0570322140c1fc864d001e0a5c15d864504321f1c311865f054e1f8c071860b0bef09d433585f70fee0d4438881a30b6226bc5d98c1f02160da40e1838f1c051fde2d88b4e8bef2ec44d68c1d169a306408583691c0617dc70347eb877a02923f1caaf0b62182c55847e18b661f6e19f8c128f8f1ef43d1879e8f7b0bd4305479f981e16e460c41098212042c466405781b6033c02b479d8b1e1a8a3cac5b115251e062d9833f177d1dbe19f8bca8ec316c4616475f96aa0da461446b780be01740088601830a1f02239c5b118550b1625284b3094e11ca067c0cf07f2140c21183fb077a0b122ebc5d70c0e19040a945d78cb6180416e8f22858b13cc32682970c8a3c8432d86570d260b1414a82d105ba1adc0a385d70d151ade15c821b052a0b7430340cf8a06108c1fd81ad05121adc2818423077a033a29fc10b08ee3b9c0e140cf851206b42818423074606441fd83bf043200a405c820f0e761b6408580cf03f237fc29f8dfa8db31f8c2d987e68d6f0ef41df80290d232184302c5b310b517f602f805d030e1b643c040cf8216033a2ebc67f0d0a19ac2cd4057801e0a5c15d80568b0307e472e454d83fa2322215c2dd0c090e360fc854d0b02070a162c69105890c866fb83891bf10b660ae85b913690aee00b81ae852f02ec14a8023035d015e06d850308460ef402b421981ea04e20a1cacb02770ce4531405994ca0ce4567405787f2036c2818423001e0fec326840900ae0a9c02c860b0f2903a6256892880b3083c02c860b01d205743bf40e98746)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2a7a349c4070732108c32c860a862f16cc3498bc1175a268418b8ba88d271a4c1e987788d271b8c76f83130c830cfc5fd44f58d12156a18bc3170ea610b21b7c75307a5081634080e28153182c3408689040a1e142d98aa5157e25dc0548aaa840b2a44553897b155e2b34054c45303f214640e2400f87f60fe4281800f0132015e05487170352081402b421b85b61b6a102c4f501320d8c102821b06de190202bc3fb07f2140c04c80a90e2e06a41b180570572086c11c864089c72d8c2dc8b5480af1a541fd83f90a060264054871709e613d402b83630c9a0b4435b8f69052a039c0ee842302021ddc1d1819104ea1a4c345865f0c461e043c687a308e6138c1a846938746064434982750cbe038c31183650f1a1e041a585b30e1a16c43d187450ec630aa3c0c5b30b622d5a271c4b309c61c323bbc3bd0ec91d8e2598476840b0ae41688295040a00640ee82c7026d1c5e1b181db03b2034c23487170572086c02686408e2f13d4839469580ae140c34a46b786c6188432f82d10d260a5205bc0b703191a5604c8423077a1d1a27ac01f017e0a52054c09906c6140c1fc83fb050e06ac14484f50c26076406980f70dca3a7437980a900c20cb41c2867f0ec60cfc2f9c331106d02a60148737009a0ae202bc3f907f617cc02b809906c6140c0ed81d901a603dc74e868901521fdc335c11d042102a61b180a90c8117ce1fd83f900ae02641b181a901520a5432082d105720dbe02886d485971a0408740a9803e086c1f782b880af02641b18503050e06ac14484f50c26076406980f70dca3a7405486f30d021c5c2f5400f8a060fe413a800f01a6161422786170c3a11a40f98f2100ae0664155866b05960dbc1fd85f30f19175e3bb87e286df2cc45e48bcd06d209ec0f187ad0bee165c5e142cb8f2a2a42155c5030b0a034c22786170c3a11a40f9819907f60dbc16582ab0cfe17cc3c042ab8596140c06986170c9a197c155850301a618740a9878c85970b2c33f876e8597140c069861717921874326865f055616e4165436f87f6175a0ccc50307f619341f381990bae1a543c986850f020dbc41986408d2b1934281827516622f345d2836904f618cc0f187ad044e199c5d885c50d120a9e30482a70cbd175e2f98784833309d434086d10cbe038c07282ab06ca17142eb86b70b66054c596869503322ee235bc7eb0f09175e5488b31174a2f0c17e827b0c6e1c340fd85630597054c5dd4057801e07cc790850301a611a430e8617089e16141fc83fb00ae1d3c16585d70cd617cc35b47e38ace17342d746b78fc61e242d986870d6e1d842d8836916ad1f8e13a85b30d22165c3f1810b107a213c3d147618b661d8241ec4a703f2172418185b10ed230b428d85488baf140c1fd864d0fb60dbc320821b014a105c2eb81928fb70fe43c986890d0a16cc3ed8685107a10ac790827510aa215c08585970fc5215e19f858d06d22d6242ac599011120f619f8bde8fc726ec4c7836910790b2e1fd82cb0fc5212e10d80a48b571b0c31f862d15410b2e1fd87930d1216ac1b782cb1067086c05284170bad1e4e281864d032516ae2d98abf0f2629bc4bb8a9b0a36129c1b481f90b551d3e0f9850301a611a430e861707f61934419874f109619fc2f9878890a70cfc5ac484b8c9a140c06986170c3a1d3c32f82ab1095213e2d985b1067e0d1c615484b8b66054c2d88ee5086920f64c7819913651a5659b8bd904f6159c34a419985fa09ec2b38637033120ce32683fb0a06034c30b861d03e61d3c23487e38be61d1a3a7c6810327197c06dc2a70c15015e00781f30a06034c234861d0b0a0fec13a80db03260b342e380570d0e1d3c10d87eb0ec9015e281800f0b0a034c227861d08d207cc06d8193059a09d42e383fb0be609d402b4707834a1e5c36145f386de17cc32045c78d121a1439f85c71f7a0da413d81e30f5a089c3e342cd8326036c30e8617089e140c326865f054e0aac16687eb0e0d1d7e1b4827a8e0f185c32f82a70c160d1c3b242cd84ea182c3f58057859a015c3cf877f0216163406a40578ebe015c1b485b916c5190614a80bf00510b3659c8be906d20b322bec13d0925064e06d861d0c2e113c28181930d063a6415382ab0c161fac19f875b0d060d1e26c85548327064c340867f0eca0d1c0a382db0fc50d1e41987648327140c32682750cbe038c07282ab06ca064c3f5833f1dca1d6a15ec5b9181d064e2ec87eb059a0d1c15e810b1dca0cfc2e48b65184e30cc3a082fd0c6e064a15ec991136a0af44de4347969a305415e8c0e859b2f6c4d28b3902160bf41a3870d0e0e1d14186857d08e90af617e86370ac60af206dc4690c3a0fec539897b059a1904557883d0d12036c3a388418436054a41ec61d1079190654f84a7159a2a7c28d836903f216a432042cd88d2187430b82cc907b3a6415382ab0c161fac3a342cd90360fec16686810e8e0dbc2f9802890670b743f1c2950be7086c3f542cd8a06193432f82a70556182c0a9874683e7140c06984690c3a185c2c2864d06b60a24379865f0be607cc344868707f61d3c166802906de1e2619f84738b6611ca3a7c2af00520dbc3b245c7867e2f9a0f9c289050e0fe43f185c70cd61f8c1fd81f30e9e1e341b780290b6221923a7cbc910c200a41b7878883e71f8c2e383650a06) (ReplayFast.packedGroup 6 0x16cc61547e786722c1a0a3c1470f170cfc2764147828e13b414487110e1e1d4c48d83518406077408e811106a200a23a9c363051202643a9470f8a220d8c327828901321c4446f870e8e230084388414789da051c3f3878b0c9e0d8c28883e701aa1e7c46f875a9253080c48dc33d12c1237e31086870cbd035622980d50a321e543ab81b30ea21d143d5876910ae12d4253858911be16e44a98bdb11862c1a46fc95f17ca230c58a48b588c600a23f3cbf70b72300a0a3c83309c6051c3f348b391660cfc1b185110c9e148445a88df11df16cc5df48df89c6193c2d983630a2214841f388c90ef2304a464c4530a321e543ab81b30ea21d143d587690b122c2c42b84b5094e255c5ef88c38296075245ac5b3185d22ce1448759067e0d8c288864f0a4222c62d98bfa915f138c3bc8897867e114c1b185110c9e14841f38c1b1882146435d875703661d443a287ab0ed2162458b885310af152423881f102020772429c4a5096a129c4b0877b17cd1c3e38786d49083175c0ec477f84ba166a3afc205053a0d3c203885703b60764012801b0403080409b47598a220d8c32786230cbe026434487538daa0edc38787118182101a27bc4f7152113b632084ec828f0de40a343f38a220fca387c511076e0f2c2038029017a069c0ed81d902220842320c3bd0da90fce3c8830307e513b6327809906c614441f3878505fa19042d984ed0e8e2afc2908abd0dfe2aac27a82030e0b0d0c47c46ff88a614443ca87570e8a0fca320c4ed0e8e193c1b1851107ce148456584f709ea175e101834311f913de2888763074613da276c73b09c61d1c340829d07de1822271c43d080e0d461cc86d485fb2a9c2d98aa48417003c3a9827507ce082c0d182fd06a2120c2d985b1177a26dc37f8b5686a3120c186c5b30b622fe217ec00f0ea6082c0d182fd061a120c3bf430d834609d41f3848309c6065c1a8871103660c4c3c542fd801e1d4c10581a3180616e42418bf683470b74790827507ce120c16581a30b660c3417e8b2d178226840cb83510e1e06843f1859b17710bf624182cb03460f9c13a85b3061a0b74790845309da26ec4c782fd0bae166c4d945d78ace18c42eb44ed87ce09d42d986ff115a214a186c8ad0c81068e165827507ce0c343828b31179a268c0cb83510e22068c0d984ed085a2e945d885090d1213d42aa81f1098a3bac0e1470585960c3413a88ad0eea0f9c7de86ff832e0c4c7718350861b3c8413a8b41134e2eac603810b05fa0c343828f930ebd0c36186822505ea09aa165c2dd0d020b2c16d86fe85bb10f416e88968417003c3a9820b0907088414a80c3080e0d2e1d083991da10b46342822105a20a52110c2211081082e790827507ce1e1445887470416120c2d98a6f154a25dc55f819706261d740f1834b1f6a0d941948a5e890729cc553897b0eb2065c3ae81e309051d665398aa7115e25ea105c6810da222cc2d98a6f154a25dc55b81970ace0c4c3ac875d0342078c2d7834b0b8a082a459ca7315722b2c553897b1582065c22985630b4218ac18987570eba1d0c0fd81e30d9a0bfc1a584a9096e298c1b28a9f092a23f2458c8ad0e8d22be0cb8312915b1a1445682d185a2182a456c685052a009c455c407113b10f430148998cfe038c07282db087a225e14a8027080d22462d88bca8c030cfc300477b82961282333c5a30d9918061438873051209d41f386010b62310460289c508a6042c33384710e823a4476f831303221bd42fb872718651bd61b286f48ccf199c4468c328ccf129408584530c62172c11d877b03221bd41b286670f4a0c0c3a8847509ca0e8c28e80a517ce187424d477b86261d740d981df0f56070c1c585f68c030f9c61e8c4318120af43938c36857b18c42e687e3057a06841b28600857b1f8c3bd81b3057a0c4a3a9c2d90ea522361de86c091170ef4055487f8476054a43cc36b14c521d67448ee10b9121c61bc87e68ea71d4c34987648f1316c43c4887090e710f42f644278f2a114c25984268ecb1d1c3c4876490e316cc55d48658dd6101a42bc407004217aa3a9c693001e215c05e843d1dca072416cc3bd10bd0af60c886f283931a1c107865910660f9c432842300fe07243a387a30f1a1d842d885b3136e2fe4085875283931d1c3c580d510e20af443a87950eba077c16c810b03f20722438c9c31832300c41e875383f21e543a981c890cb1a1c1f383a310e21d1c3d1878d0ec216c42d989b717f2042c43248718e8e21c45e48bb1179a2eac4d1851903f2397472a85f91cb521c63cf83a301aa21c443988758b722fda439c79508a61d5c3a2847502160b62438cc03107a21963ca84531dc211d242fc23b01551d5628c87950eaa216e31885cb0cc9215e007884f909e3b9242ac4c70935213e32c84070732108c0488407050e4162152c271054a09ba36dc6210db520f64e1810b179120ce310867f01ca10f4203839f07421b6a349c7770d251fae32c86028f2b114c35d45818a3217342c0479380521e06232861e8eef10f43bb47798d12180a3bbc2f50c0d1d8e5538aaf15962b3422984b30d763b84237471788ca0534251470d867e3012349c00f080e00841f786928db7193c30f4693801e1b6c15686928db70d6c007840700420a1c15c809101891ade2e68e5c8d2b2a9c5578acb0d1a)) (q (ReplayFast.packedGroup 6 0x2a413a82d1019e02bc06d885910761f741ba807a81b7036c19f87f081b701e403b83d30dc63e4c03d833f109102be03c8827100e02bc1b483d70dc5033e03c807704ea1a0436882a706ae17142b385af0efa077c0f180af00f61f641e9883a815f1f5418e8812815301e403b881d0fd2218c42183d306e201ea029c00f015202bc281868900a6034c06d8e988153003c05480af815e16cc2d8889e815f22dc2dc889a8153003c000850307f202a405780d30b0a113c30b861d08d2066406787db01f9033e22786170c3a11a40cc800f04ea20742e382cc815f09d403c80770f360a5c15d8219041e191406780fd015e16cc42e40af8b661f9445380af107d03f62d98816819f22fc40e87e910c6210c057c1f902160da46fc40a98a06000434080a901a61ccc155874f059902a600083f9052e19141024001815e0004054850906b6193c00783e70c46197c34480cf01220004054850906b6193c311865f0d1208ac1f3800f11be033c300800a819f01e403b8883103a1fa4431836f062502be000835b0a12193c46f800f015e1e240e3881c815f000405487110a120a1c27a8777062102a60ae81f281470e7c07e8ec1080d000616c8000812316c4433400b8b622082000c0cf00161d9400080bd109d00060058287019e1d9441988730c4202a4007807900ee04141f684190002375c6ef85f91bb9002e05480cf001e17c400087770392101c0488f908003028c0058001015e01e403b8409083210546ea8dd71bb6374c224873d1eee3e743918215075612242478dd91b9a060409a820d1b92373c2a1810910250606051800100f201dc0ac81811fea36a20e4c0cf0e220a1c3bb80c4838f0cfc45d40a9819e13ec05487651dca0416143883310e60722054c0cf0152196408280251155041606781b08153033c1a7835b0c9e003c03c807707ce1ddc2908205080e0e6421182a901520c5c4478883117e1fa443188bb0216109a067c28906b6193c007807900ee0fec28181f3035a0414311865f019e0ab420b8097014a00a412a87b10f6e1ecc3d787b50216071c3b0cee70b91033e06781f2820b07cc0d6850307f20fec144835b0c9e003c3b080290f06025c3fb842300a20ae407381050cbe033e06787fc820b01dc3108105111e1f843a347618f7216cc3dd43ed8c9e0fb23aec64b0c3d1c3e0fc81f5128d0bf617e828305ba14341dd870e8ea707e472b470f88460aa4303428385fa0a0c28687110d760d6c14480990dea1a8436a46f59d1e020c06b83990d7b046401446a1873211ec01481a703b51a561a1896285070ffc14145618ac23b421ffc50d078e108c15680aa85070a0c14482fd0e221aec74786f50ea61e22141c28905fa0a0c26687110d763a3c286808301ae092c1cc8407005202f435e42838e1e0a0c1ff82fd0a1a1894327835b0cbe0f9c35087530d16135434a86f3067e21c234acaaf12f623f40fb86948ea70a2417e87110d763a3c36546a185120bf438886bb1d1e1a82387c28905fa1c4435d8e8f0de910e6014813108711bd617e870e8d7714341e48097084518364e28c051882306c0fc86f50a3215243b487670ea23a4435d860d0cd11c3e28683bb08460aa404b8177004a101c348c43d0c0d1a360fc88d08bf71524769863e87ff0a2417e871107fe3a3c17e83ff055d021604180d70732021227dc1b1017a009420344a1867e309a1ffc01703610d4628683c907fd0abe28682ae85fb051c161c3bb0da9051e286845b01a6051c15d82af82ee03d427d414787f20fec22d81ab035a051c00a817684f71cec15785b30ed905de28683bb02ed082e43b851b117905de350807d09aa04c20a3c1ad051214343c1802901220f24211400f801e082c28883630132051c16185f7036e076c0ec81f10bf6080c0c181770942035413d84830f1909ee13a83e715222cc45d88bab174a3a24346875d1796078c44c827b06d22f3206ac0990a220d8c2fb81b703b607642fd81770306128410182fd06a2035404c851106c617dc0db81db0202120c3b085b10b661e8c3488b5706d216322fdc5fb026e0ae400c8fcc8bef008c0128295068f030c20340d5867e035424183470eb5035613a82dd0bee120c1f380d50f3d17de5a08c03180e0da413d81e30f5a17dc2dc8bfd0e4e2fda349c7ab10b50d4619f889906a2120c23943519132120c3ad43478a221a1c1a342fd89061d1a161c00f028e0b0c17e833f090622b44778bca85fb120c3c242c3801e082c0a382fd067e120c1f3836301320d4416182cb0d2616cc4568c13119230ba349c483115a22c217ec36301320d4416182cb07ce1a4c17e870f0dfe16cc2418aaa8e1f16cc2418abe85fb120c17e469386c602641a882c30b66120c4568abc86a3144418384f50186080c14a8019004606dc09b81da85870b0c19f82cb06a209d41f38693115a2d9460d83690f2a3b8c13d4693915a31021a8c8ad18090b0e165809906c614441f388ad09ee2b2c183884101860b0a0a3c20b001e13b4349833f028d0c363c58147828e0c343c6870f11222f3a186c14709da0a24388830d0ea61c3c1a885b1067a25923bdc33d12cd0c360a3864f06c614441f3896f061a114c3b085b112ba237c3d085b30a321e543ab81b30ea21d143d5876910ae162425284b5094e2c244aa877b0d2125be419847292bb) (ReplayFast.packedGroup 6 0xaf220cc07507c50af615e80ae850f0a1c15ec00f00020bd435c415d812e057415e834b080a101c0dc889d0cb2150a1bac73f15990af615e809702ba193c20c85f70596101c1cf863b07ce0dd427985c10216289c518887510aa28721bac2cb06ea100a2fbc33f0a272934236c5c1184d091e51384271461071e2e089da82bb06e404b8711001e10140138025038e025c0dc835b001e101401284030186015c15e801b027206c41cc8027017a193c1f3824708da1a2417a815c88db144c10785210c1a11b460d4247857a06e400782468bd716fc55c4581869622aa1bac5090bd613d215ec1b906ea003c04b85f7057a0d2c20380bd087a0b2c44e87270d12083c2fe85b7148e28d42c08a2a8bfb16dc52942bd8bee06e41ba800f057a025c32785fd0a1213d42fc85eb8a120b2c29084070bd60c1a2fec10b0bfa16cc1f384ef0b6e288c5168875001228622fec6850bf316cc27745f7867e0af21bac097080610140618027004a17dc147843d03720dd22fbc097080a00940138403087a0af4388833f0c061a140e3822a812316bc04845eb8036029a2e3c5090aa90dd62188056857b06e404b82bd001e06e42db837313c2274c1a58407017a10f444e87270d120dd44ea820f03f2146472e42bd83720f9c2018405087a00942da80af061a2a1c53c872706b629fc15e827500ad161628d866489db0be430543118b66284a04bc0970622161427645af9fc2182a16dcfe90c15023e1ae850301b60fe40d5831701a618740f08353014a0b6c1e5828f011e007c2f545858a060ef42a180ab06ba06ac0f04543877a108c7c681ec89f7188c1de84231da202ac30e8049043913e63278c27136a0d7429042018b6e25a2047c08f03b208040ed44ed812e10dc276833f09e617042c38a4c89e7161c61344ed812e13b42d984f30b6e3b9451f44f38d0a13be2db8a3e89db025c241c33f086f0dcc20cc9db0b822ae220aca9f0e7223f21ebc2f905e203121e9c21f06510eae0fc81f511ed0dd64ec89e086e716cc2db89d686df16cc54642c5858a0b421abc34b113a100218bc35d09f10c4604b8311055a0c5c1a58401087a0b7419f82cc862f025c1688311812e0c4418b834b080210f416e833f063b16d42db8a08862f025c1624313895212cc5ea4311812e0c362db85b513990b76342860285771a74301429385761abc10f829306ba06ac30981d90186076c1a986e50db10b4616885c10b7e2812168ca3b0b862e1a166ca4d0b862e62165c68511390b162da85b30b6e280215dc023004a1b1a156c9db0b862a02155c5a10d990a9e19f8180852f02bc143c33f045509ee17a823b056506060c08c26848f0cfc082422b8b6a16cc5c542198b6a2a1a10ac5c50c05081619c85b314bd07ce19f813a83d716d44cf41e386622bba0e4c5b50672295a067c025038d02a62da8a76812f025c05480ce838f1ad476880ab0742091c01440a98152068e1ad823b05ea09cc0c9c2cf057105b62b681531da2091c1cc8ec10801057621e860881b711a40d680d2819f025c1ad80cf0d0204240b680db02ba16cc405415d82ba036a0b6c6810c9e188429080e509de1b72084c37901c5035653e85b51571033e06784610212025c06a88550325035606784610212025c42a815c819f025c06780d50b6616fc5b740d596da16d45dd40cf8212025c054835b0c9e05b429084ff019e129477e40cf819e16cc06a85bf133903562d985bf16ea2e0406a8b9a819f033c5ed8c29181e26d406ac45103f2146c06a867a819f033c08585b516fe2dcc5c681f90333146c781416d8212025c0b681938b660cfc0c0c5bf173105b6084809702bb128419f85b51715042604b8108828721e45664109815e041655c80fd8b7e2a0206dc0af02850356181847108de042c06789b5074e2672067c5b30b6a2662057c5b50b6629f2054c35b0a0a06ac06983550c2e11a41cf828907da100434480bd1d82024c0ed866b03b1025e1ad800109f2003a048c43d0bdd01e617a82b480ef0d6c02bc1b106a9003e1ad800106aa003c0d880250eee101a007c001001e0d6c1fd83f906aa06b402b805d03d9015e1f7805304660aca007c00106b6140c327852107f2003c048807900ee1dbc302805680ef00041fc850306b60d54007809109e6193c2908077002a017c10c837309460b14758805f00ba07ac2fe405786b6015a048c35b0d12018c048805f00c202fc36c409187de002c03dc2e30c1101e61ad800106aa06b41fd8077003e005402f8eb102d901de000835b07f2015e03183ef00160b8c303405387de00a404b82b4801f193c1ad85030a420fe4000820506f609ec005c3ef086e0312000c00f0002002c029805700ee035443385b110c501de000800b00a60c3402bc48305121d62029c00b0002003c029805701aa21742d9886280af014c005830d0001014e00580010132003c03c807700a60b742fb82cb115a28e40db8dd11bbe376c3318827067e231a029c00b000202641b18511001e13b43af88b3110622bc431400b8002026428883fb07f2015a000c00100a6120c03d800f0002002c054407b80a6003c00080a9034603f2029c0530a061934007800101520f9c03d800b0c461a240c9407b815202bc005c00b019e01ec04840cf8b621fb203dc07900ee0f4c37185b11f2601ec42240af8c46))) (q (q (ReplayFast.packedGroup 6 0x10f40058077067e0b740c0407780ee015c029861280ef015c029840500160d2c168405380ae002c000850d00a602bc55c85c113b60d6c35d8283020a01dc03c41058002002c16189da815f000402b850d015e0d6c35d810500ee0bf403c4105815e026400080570d760d6c28687110daa051c144822d056d02be029800b0002015c10c85f6810b3a442c1405380ae000428683c700a60d6c35d86d500ee02bc1a340778e2201dc1448e8e80a70f1c029844d03d5015e000850100ae1a24172815c80af00043128501010a1a141f6805700160d5c1684057810a015c0004085810a002c1538acb155e0414005800105ca25ec280845b01a6064406d83570d022b34156821b03be1dc40fd81f9067215241a18a630a361052153c00b0002021415383c10696100421e864507c1086638886850c4a143427182cb080e009c012801b073e0e6421c84d70105002e000800b02db1a1478b405788b61b2a028c51b17b1002e005805700a210141a5822a80af000402b82c300ae0004028800b02da16cc10c436f87a6018a10cc00108be000400580510a1a1c4432784fb09dd05b62fc835d0a1a0f1c0b6807d0846073c1aa40578b66002c0008057050601dc1ad850d00f102be1ff800080af0004028800b00a613ba028c00b067e015c0288681021210142d9834b0a7d0146005805708060004312864f00a216cc19f800b00ae10141cc83a1073e0004057850f00fa04847688704815f002c19f8057080610f405e820f043216d40578a7912e629ec39381f90a321adc53f41a3868623ea02bc0010016068c011836f06b60a24161805686df002c0d18001067e0dcc011850d0e22193c27d41a38002002c286871103461aec1b78099028e108a1b7c0010016068c141850d0e221aec747835b00f301e41a3c07d00ae03d41aa41a380020cfc00581a303d60dca157c50d06a200a41cc8423039e01f213ac3551d960d4a0f5c35d0a1a0f1c1a5816d0846101c1aa8095034e3b020d1c001067e002c029837280a3141c344805106ba197a0d0c07507c101de22f807682db0d2c1a380a6828f0d7435086f480a3141c028407986b6105c03c40538a1a16041e3834b0cb6108c20380c3017a029c04d801700ad002e000845b0a02034c0c880db05ca002c0d1814700a60c740f582970c4a0fb4340816d06b60f9c10d86e90dc6068474885b5173e2e4c2e687e30c8609d430042978b6a2e0a0a3c00105ca068c005829706b6051c13d42978a020f1c22d807d07f6036c312864f0b6e2004211804700520a1e2b8861e846715c41188152810b021400041a38002068c042c45b0a020b9404280d283470cfc00082e50346002a0b6c213046605b210dc08b020201f438183cd07323b04102c5710466054a0d1c1a3061907ee2528392801716cc0054097866227aa005c00b012e13ba0aec4f50aaa134410480e70c15025e19f800b06e502161dd82af00fa011c211405380a210040138021003610e4268808480a31a2405e84f50a961552005c00b052e0fe41fd80010a02036c17e85b306b6228c1f78053045a0aca005c29700020bf419f83f9040a0d6c03183770e76002a007c50108b60144026807c8003025c0ae800f00022f2c000800f067e2a42000c001012e05761658407073e0e8436d40a78ac20a3a000c097001e029c143815d067e00042db8a1482bb0d2c20240a985ea0ae2053c00f014e02a400085b7139d029e1b7800f801e1a0404b871101c60a741bd84ed0189003e0fd80970c0a025c05381fb0d0a18840ae800f043613de4b685c11369086e2718542801f025c0fd86850c42003a0fdc15d014e07ec344821b1596271449486c484371a2419f897b0bae1b120fdc0a702ba025c27b821b0696101c21e860304360d2c2028407087a1c9c06183e70cb60dd427c8f7108a6198c0fd8c1b18661e5428c86310eae06cc3a287ab0b1219a458b836510a6018c237828f074615862b8884a83f71f1c314845307ce1e5421386ff0eae0c2420b856103f5198e3b183a303da1916055851384ce181a10dc3e704360dd432285130cc6303c2e08a308cc718a43ca851903661eac10ac2150cc9191651385c117ed086e10d81c70b82185e19f8a4c8c2710141d083990476029227bc0970c26025c1f380a702ba13e427b88970e19184e3bb840289f31dd44bd421b8cb213e4067c33f1571029e053815d012e086c067860586960b2c20340cf8d0a188406784e3040316cc10044e38c9e1bba10dc0a70d0a188404b800f87da033c288800e819f1a142a140a789c6033c34480970c0a142427a80a7087a1de2053c711080e0c1c00d80df014e1bb404d835504360d4a306c343120518160678689012e150a2fec2f50e69138e0678689012e17f400784e30c0517f63448543913a100a067c097050e033c1a58407087a1c9c2a183e70bfa181430685b7146918363ca851903661eac27985b7148d18162db8a2a8bfb0f9c19f85fc8c030d9403145fd8bfa18143ca85190c0206cc56287ab09e518162db89d48c0312cc3ca851903661d443d583878ed20e1c78545fd8b6e274a2a1c543067e17f22a1c5b713c1033e067828689e717343188664819f025c38880cf0003000400740cf880a009c067400186b6025c3ac8001013208cc15b42bd84ba0ca2143c28706e60cfc2fc4287850e) (ReplayFast.packedGroup 6 0x3c2c0c8836505010c563a2831486970d7418ac31508e10d1e0f08036844308841ae8355034e00dc197c23509321bf401480df017e0e14059424982520924035431582023be2182c30506290856319851b04290c8e28d885a862b00040ab8314863b06ac18bc35d02150c5618a814706ba025418b83bd08963b44110808f00c602fc1c24317812a0ef476886fd011d0c562c380008417082c00242fd86aa14f41a942e58d0a0022166c43b0801000600082cd05590b462ef8602859b000419f821a82fb05f438f83ac859715b405242c38ea20952157c2af0b8616d450942af96de16dc4fc42ad861a0ab2149c14b065d0a0e2298e948217042c0f0815283bf077c2da85b713f909562298698843b08742da85b713fd08765c085c31461029e12080aa811f15c42b7829280030ef422580af0002023c04a80a71da20d742b88063052619c412a40958a22025440141c3834e06ac2b8856f1d82070c1494001811e02bc34583bd0001042e2b8827481a308442a0400186ba05dc2888031000213c420d4001834e1444311864f0002108404a8ed10156187412a821c811f02bc018835d021606ac0478283021600c404785110a720ef41fc841a811f023c06842a7887614e2085c3bd0215088611080de8517075c2e8818881bf037c149428780be01740c5410b8a2200c4225810b0e22106a085c51108460a1c04a810b0525029e05380bf05160a4a143c35d0c3a11ac05281a703c100c61e0803080ef204414940318a1e00c403b845b05ca06ac29880cd050e1004010825106f6031403983e080ef193c1ae850f0062091c03b8146852f240419b8a6680ef155c03b40318a1e00c422d82e50356020c066843b097614e212dc5990b2a096c2f6428f825a3be2018c0310a1e134c2ae41eb83d62aa428b8aa083d7146c28c8a968063143c0f58030838714dc12a40df817e0a3a051c34311ed014e02988f709622a62029c4b9095a23d2018c03100a6051a03cc35d01bd00c601880538a6a01e428786c100a63b4430e85710ade01f42028119025604b40148ec1017e203c41288091036204440c85ef0a3217341f58e8280a7143c1ae81c300a6002c24b8235049204b40f080a300f90a4e1ae8029034e09d203cc3c100f109461ae835280f301e40ab850f0aae01f4090807904a2084619f8331067a245a03bc50f00fa0d7403b40df83ae076c06f8210850f06ac1ae80af050719c41a9425186ba073e1bc836e80ef01dc0e78420848f188c31a40798a1e01e422d82e50356033421d853904a20f1c1cc84008217188c327828680f301e40858219078e070a10cc2190b6a16dc5054219949e170c5cd41eb88b209420a3c2190b6a16dc2d88a0682170f040858079067e091c0fd814703d6300c2db8a2883d716c40f541478a1e0c8c0958519028d07ee0fd85b70b622942123c50f06ba193c29081c304370c741664147800a051c76841f78a1e048426a80a083bf289c2e18b78839f073c0bb415d89a6191a0a3c50f0c3a15c42b786bd00f9042e0a3815d0215070e287842106ba05dc0e7832282ef07840554147828e057603c815d06ba143c0bb864f0a420cfc14b415d8c9e0d742878521060a20540ae41778c9e0d7428785210f8d0576287835d0c46193c1e38421012a3b44055861d03c2069c10e407980f210ec29b4079860a01e2057c62309c500c61ae86230c9e14440184079815e002c172815d00f216c42da8a0682bb16dc057407986ba0f1c03c40538c3a014a085c5b70b6228ca084c331067a2432057c00b015e015a082c157162d036e26f8646815f002c10c83bd001602bc0bb815d0016041406d872b0212070c2de86c10bce290c2e5896d021607e4198819913d2287439c8135041a38020e1c9c3107a07e41988b1503322f9439c833d12bd066625381988367108c7c683e082ef002c0a3415d8016041406d83e7028e1cac084815d02ee16f451385190f2a1b040d98693148505de41e8c3d180621d45f2855710a90576395815d0b7a25b4085824682bb20f42138c02820b002c08280af815e05742de861682bb02bc1a6410581b604142828317011e0a4a082c00b01b6051c3958105021330fc2de8a4e820b1b041f381050b7a289c3aa8a42820b1b041ae83e7180630c428c87950c6206cc3d586690b120d941b78b1481b7002c02b815d038604241e0800b05ca140422d80d30322189403e80830202129406d81050eea0cfc61e8b9908860e32082c64f0dba041206dc50108b601f417280db0846011c0bb4109867e04220e1c00b00ae0f04005821902ba116c19f81c30d9631020e1c15d08b6140403e81010106002c17280d3067e086c0c881c30b7a1b2c52641c3894a30f44e181c3097a135c0ef8be512be1dc428d8ee8838730f44e184d7038607dc4af421b88b6306c365821b18310576005833f02ba015a084cc1b0cfe0424337415d82ba0f1c1cc840482bb057410cc219043716ec2de8a0484332e5c2e18a4a83f730f42de8a4c815f1b0405741eb8b7a289a0aec50d0aae020c0ae85bd09a629320aec4d31879051e60c85bd1461041633f80e4815f19fc07180e506f60c5203cc55700ef014c768405780ae16f42dc8a3a80af30942e08a4a80a714341e3807d0e2215c413a80f5055e06c2005c00b00a6015c54080770bd5015e02b80530806)) (q (ReplayFast.packedGroup 6 0x177c1ec410f8a122bb42a7810f053a17e22a9c237006d043e2a7850915da043c3418835018a081c48985530c0918361a18b168c0b0d0c300cead162d043e341810f05aa0b8c30485f8821f1a0c08785e10bf316ec58a445388a6041c2388ee71e210a8e16b82a28bef07e42a442db85b6180a2f9caf509522be22f7c075029613240c5430d861a30f42dd8b98861b16c418645eb8c361b0a2eec14d02d5175e0a4832c897b0bc42ee860687970f2c05340dd81ba027a1dcc56f07723b421c7c4bd1cd60e3c723421181a208422e9c369120916a62ee82948b13013c09b41a78052069c1a94583834e0116088804488c71ca42314581856e0ae417782948aeb14dc303416f8c9a05ba2b0c36b06d2278a0b7c4610c3d057e37c816f02be36d22a5c0f9018d150e7c08006893302b419642cd823e062a0d4c361093103365b58367163d032e28284690352032c16680cc8197141406580d3080206a476044998a82126207dc32d01f6187a2a0c1171df114fe0a9856f0ae201ac29ec117005114de05d80bd0bdd14c62f786068a433c7c00341cd839a03e40c24517912a221c28b887c89f721ac253887c89f3143c74780290232035a277c1b703b5137604c86a489b3047c035442d885a0cfc30644d78406092a25ec389071638fa25dc367123d05de0bb89410a3a24da24bc9450a2e24fa240c36b06d22b8a235c0f70c3d032e28280ca88c718ac5f1435b86ba0d6c033444d867e2742225c44b095212dc49d4307883e0c1c1fb8ebe88972e94258893081670d1405940d18c760d0c068443981760e12216c77b15a5109e101855e83930cfc0e44421867e273215dc6290f4a0aea20bc34311b110562d981f288070cfc53143e9867227921b9c39900cd0c4626d84ce849f130426741cf8be6208a0e1c633052e1992067c4dd1d5901de341850b07d1002626c824e800301dc000800903860c4460940098002070c03b8373184e033c0478001038601dc1b98c27039e30a45dd835d00122fdc1a680ce80130dcc03b80010386309c00480ce87a70cfc55f437387a601dc00085b70686238c19f8f0706e50ffe1a1895887d70c4c1f3c4ad17450f4e03b81c3000213ba1abc1210d3d0b0e30f81c78ae615d203bc2c3067e071c2d98aaf05860d0c03b42978d92124a0e3c29706ae16cc0e3439f868623521c9c07504dd0a5e19f82c28423084414b4357811e0b0c1ab8393048d0e66117823d00510e4e004835d069a16cc2e08a2686eb09742b9859886b707840e58ef886af0b0c0e781c306ae16cc1ba43579e0e16cc34a434b867e2a52161c00103860b0c182434788c6174a188c311063b0cfc555431180023c1c10ec343128d073e188821d063a00041ae81cf0672279a18ec311043a0c72197c339067e297a18ec00106ba16dc19c81cf160d0c5e19f8a8c8623087400081c3060b28fc2db8c2685071a0414141e383c62a12161c1c3054f17042d98a4c851f0cfc545421d843a070c2e085b30c2e276a141c5d90c05095617c8606848f17041884221896e12a449b421d8c4e000410e868109c60b1210ec00100ad082e28a81df8b5219a20e1c00103860b120e8c959067a2afa0e1c5110002193c1ae852100af015c2d885b70b6628f20bbc5190a3624d2085c64f0d1e09d206fc50503561204057c2a70199025619e8954811f0d74147400986ba002203cc3bb03ed00c60d580788043182c13383e0803f137c1274001863a0002004c1ab068d000600f800100120084057867f03bd007e0008009011e1c2419c88348003007c0048021015e19fc0008031015e19fc04a886906ad02561ab8709067220a200fc009004202bc33f8001003e02bc33f8357110a1c2419c882c803f007c0048021015e19fc04788930e120ce4417408f80120084057867f06ae000200fc35d00120084057867f0002193c2888247012a07ec2d885b70ffe023c00f81e100d60d0c08f88e8803f193c1ae8511048e1ffc25986230322037c00f8a1e81bf114c0bb8fd280430024010864f06ba00240a3824703a2042a010c1570001007e74f875c8013002431d80010042007c10e40779e0e252a00fc0090c76000400f80218a220ef40e1401f801218ec000803106ba007c18b886111020d3445e401f80620d74004863b0002092418b810b003e00840c880df01660d941ad807710a221ac22984b3050605de18a875680ef14641a68f0b109a1e941f5875108590026182835d00ee00241cb8aae801301dc1828009077a02540bb81df800222e41ab400980ee002400088b9062d00260ef8031060a0d740a386850012082c18b8acd15222a7c08581910586085203bc30506ba01dc11083971545088603b830504420ef404a8177000222141ab422180ee077a10ac7a5042901de1828255065e02541de8ed10ae215bc1108076865f087412ac30504aa14441de809502ee00040e1c41b0e220c5a0bbc35d02ee3b4405581a70ade070c047832f03d6001212ac21904aa086a186c5b5173909561828031061a0954157431786ba0924047810b1da20d2c0a942559df6095425284b51dfa16c418b434b834e3f7218bc5b51249095618b819104aa1d5c3a2845306950e36231861e83a3074477c435b86863c1c3e5435786ba042c0d38249011e3b440a983b709310d3628c845309660c543ab87a704aa) (q (ReplayFast.packedGroup 6 0x102e5d784b9125d0fa625984b712910f5632b84ec85e30bc412c827085470a8c301439d896e24e20bbc177092e253a040c8e101022482046c08d05710a8e21f82a2852f18cc14b86688363114431982270a36129c14b40dd89fe142c0d8403f807e03721bdc45908890cee287807c866b234c19c88ca8667143405042ff85fe0d2218fc8f711ea146c48142a985620aa4111431b81f202b2163cc0d177212cc610420786720cfc52b41cf8296063209bc1cf141204dc21041cf9dca1a140a34137826e27940e78a0902ae282c103868713fe0dac32384df098e129446c89fb03fa16b2103c1cf1dca28220f7c23f00ce074e32d8ee4839f04dc1f441cb86b201aa0cfc075019d04de09b8a091dca196c0338ef9009a161c50387f5072e28042cf8a0306ea09741cc8253065904de0cf8a030b4604da0cfc1631402169409bca07026e105a0b1c23f0425057e22884a90e0e11c209bc58714121fd40968a010b42280c12e837500ea0cb41378149073104b611f82331d42054c0a8839d009e044c01440ef825a173a060c0c111c212cc46d40d3942a28d425a88ea818312e425b8a0c805f1714353402d8c86067c3d4401f806a09aa00ac011005a018402f833f06620cb441b4011802a007c008402d8dfa201400a80110672007c41140158022005401686fd100900b600880150f820cec0ab8822802b1bf419a80150666055c3e7401582ae20da008c01100c2017c19f8339065a2012008c02d005e21ec008801d002a134c26f8136802300bc43d802d0022137c3e4402f827e00bc41188250a360012017c02f066600bc060813f000a1bf411440c190461bf41998836805f00bc060806100be032619681ce8183137c016402f81de04fa016c0c10a7204fc02f805d005a062c01780c901a603be3e782490009034e257815e8193017c02e818b00221f22017c05f00ba062c01787c90972057a017c05f00ba062c03084ad02be1f44124848d1cfe399c7178df3063600ba016c0c9005a2094069800503dd034e09f84890172017c02e83d4819300b443e8825020204fc030805f00ba007400a84fb10d604dc2e483030ed206340f8854906620cb4114402d818214e409f801d002a034c09c813702c6146c2468005040e017c71780611cce056402e818d063e072c0e98e391bda032401680ee82c72034030805f065a0cc441540d381a60b1c002845701a60b1c00280c10a7204fc05c805f00ba12340b1837b0f9e0f5609084e486f712bc0b38e2e82c70cfc2468005027e017c41184ad1c5e058c3e9812106f5058e09f81b907a9034e09f80c10a72116c28080d30916001426c848d0816208c25681630fa60f56758875282c7017c71783d50396058c3e0440b891a001422d850101a6017c19f848f0fde102c1ea81cb1c5e1f3c0b1c1631cad123e00e8015091d1396107818c89b3001422bc45710f5122e09f801d002a146c406848b091f06e4098805f00ba3ac40c6448b88b6146c3ef83d509130cf41244457867e2032205c4a5027e081c25783d50f9d03ae0758457092500c6282803087ab143c1ea43578a1e0d5a078c0f101d611c219ac33506821f12201c45109210dee0b387c0863716443ce430787460f7a163c13f0a2e146c28c886c84931f4428d87c8845320ac28d883883ab017c230852f094504fe09f8893017e02e4030805d04e209bc11482fb046e0752114c06100ba09bc13882f50ff208a42e08888845304fc11f889303ab0cfc408413f827e018402f81d5000a1454183886f1c3e122471084df058e1f3209fc6fd105e001428a830710de0754030848f091604fc1248e6283ab08a418f81d4860f131c30a41d5800a145405f805f058e1f3437e8157105e225418384df03aa21bc1c2848906d6389a183c6fd105e055c05f805f06360e1471142c78dfa0cdc417429b8d2e18fa076c68101d9092e18187208493137c3e642298dfa20ba103c4870d5a21a42538892838b0d7c77c41bb86c213620cac3610491060e1ac8ef8821f1404291404380863bda082c5470b4e19a2067c4c907c501be17a823704e5002603780090c1901fe1af823700cd01c676882330d6901be489807f0d060654489868300de298c19f80ce80df01bc1148af909fe2bfc22a850b1306141c57a865d020a01fc41a82c709b6145429680b700e2031408781890202044c23881b10e823b7c0e284e6821f05e477c410580de08a403f8683094a157c28385f30c0101be341806f019f033c58b406f820a0a6c57c807f0d06136c2af824b09fe141c28585090a2a14b457f8af50be6260c576845500de0c0c3a8863908e2139c27281bb0816394a037c62d106a1d343c88493027a043c58a8667161e17941f1806f0189043e41a8f0d07b1041603f8673058d01fe082807f0e621a0c07282e306fe043c1ac8402821f01fc341810f0686244c2aa81831df2100a03fc605162a154458b852b15f2149c57f84550a5a043c0f8883506860cfc4898a630406081c4c180c500fe06440e2c19715be0dec140407f95fe14540e2807f0b760c1c57645518aa21a0c75646058d0620d431085510c3603b41ec82070c0a244a30dc6210a5a20d4339861a8c431a0c41a80e50e620a7417180c5040e244c1a181048c371cdc30346178686244a309c5b9160d17e6341864b0cbd153e174839087b3) (ReplayFast.packedGroup 6 0x2b3401880850a3614641bd8a9e810b0b8456580e30c7a2b3407e861b155e021454f854905c22b2c31487671d220ce43348a6306860aaa042cacd01fa186c5578549027602143b3413b890e0b845658acd0c52038c07e861b155e15243b5876706721d0c0f48e9114c618542c282bd043e2b04553858b08a9038e1708acb0c362abc09d8a9f095a038c566851b08fd038e1e38ac90d020b84565813b153e18b430d8aaf095a03f42fd851501c60b84565861b155e04ec54f84ad0c5a18fc3cc81e5078e2b24340836501fa0f1c564860b05ce0e4209dc3c7159204ec5668047882e011a09dc61b155e0b845658661027600c423f851906f72a9c19c8a6308c20d0c22388fc82770b8456580310c362abc25984b9152223f41bd813a88ff0b8456580fd0c362abc3618797036a152207ec4cb08fe2b3407e82e11596186c5578a9f0a36037a265c61b155e07f447e82e1159611fc01888c3027511fe1e38ac90d0211fc55c85c10f7a276a07ec61b155e07f447e81f912f611fc55c807901f91096287812109aa109223fc2e115960ce4531861b155e07e44bd81fd11fa07c440d807500e204440a48184878f17c4321435185c218821a4c10101150b8677286850c850aae2ab88fc820b146c082427d86d216b2113c3c707723b4430e857106760d4435e417d8ac615ac0be40df95222a7c30d8aaf09660d0c47e80df0a921da40cec3030e42050e1d181a081bf190c30d8aaf07160ce454f8a91103617c40a180bd01be2b3434083d90c05050e2f88a9f1522186c55780df008e2b3206fc62d09663c2c0ce81050f4a104412540af8716139a023c68110360f5c30540318a2a2b34314861b155e0b8424385350062011c25284ad1dfa2b2a023c2e10c36121c29a8031008e298c19c8337159623f4342827c808f186c55782e1159a121c29a8031028619a43d381e90f5606d40238ef3021e17dc4bd80af0c360b842438535159a00c40a186690f5606d40238a731de61e9c0f487a50e1606441a4861101bd02be30d85350a0a02ba087c44f01bf15f419540478c362abc2fb897b0a0a206c08780df00020d740d581f108ce11a40238355051200a20a1cacd06ca0e2c1b4814314e6043c3b587430b0e087e40d8acb06860af447e8ac105562ae40388149035a087c193410f8c3615245574031959a186c5578ac9021e00c4565863506722a04531847f0f1e3a44113832306ca164a018cacd0c8e137c26980311521043e30d8aaf094a129c0878a9088ff199c31f8639158100c630d8aaf11fa07f42d6819906d204040838a73006225ea087c10f07821d1a170c4e911fa2a7c17084cb159604ec27488fd153e0b842658acb08fe129430d8aaf09663c54548447f89d223f454f85cb13b617041568ab9077a11fa2e5ca9f05c213a447e861b155e2b3417a833914c6052c2ab8f0b0bd61e943d58303036a181c30585f7087e196c4bd83711dde2ae4548857b1e0a11ba2abc365092913a617083430b0e2b2a265c68509950b8654f865715723bc45658ac9159a186c557881b05c22b042ab85cb0d46129425984b9152223f427485958782045409283f51da10b862b686fb05c2165225ac1fd096a1522170c2e10bd9195e2dc8ac88c8b0ec40414643959216f42dd874713b60b6454045ed887e17b231cc5a5111a2ae231ac5bb1591186e30d84db11fa01a4310c3431595186e0348acb0686106447e4593857a2b0202cc05906620cfc58d45678ace17342c943718476084c044827a85470a8c30542ff8a1a020a0ffc19703ea0d9c788837105fd067622884a70c66146c11381b10b5a163408287a7005607fc0f486d70922067421484488b5b129c2d64615953e29cc306c369044d182678587a50e161d447874503887640aa00cc019004604ca203c4230a06101c20e42df85be0dfa023c1d9008e075a302c2570ff518061de81468bf303dc45a45438c4e150c30f44e78a3219f427345f38b1612422f2c3f50149037606e85f887430e8420240a98d123a5a053c239015101c6038823307ea1ad4053412382460542205c25d0ff508863588221096e12e45d043e987d2102a110c6b117ae1ac425a8ba681d303a44a68933094e24f2074c0e9044224aa074c4b301d1155e56085a31591127625f849c86670eec19944818782155c043400f825e003c0e54243848604bc03543258476084a069c0d306d612020bfc17f0159003621e800c84f310a413c40f981f20c9410fc6f3043e0192006c2d70019039e07382988bab039c5b0400d80ba00321cdc39b0ba9174e34083d90c11167e1bc835906dd16460338ef9009a04ca2b0c34312a1154655b833d12a113ee27d833d06862a1229cc8e30a67170c491442b88562afa296c4b709722eb2245c2f5091514ae264869a8a4f0da45964523961a0d9c5ad451786d60da456d44bb8ac227b41b389f6890312ec069c5d31231033624080cc8183030406945078a22106a27dc927067e23c210bc395042d0a76296829c88ab115424843118a16080c18844e5878202aa26cc451095211c2263c50b0bf1125e056832a891f097413841bf9bc206fc718403b88c200ea246c65b0f790c2e11b81ba835f009423381af0615027615b80e10139122e1af8237056512261a1833f11f1115e32b860a888b1b7c38f4421867e2a6220bc5330539))))) (q (q (q (ReplayFast.packedGroup 6 0x10de54e807f0b82286a213c38309290d0627f865e83d707e40cc417782ee0d040f543e78c4a193422d861e8497033c30f421784c60f820a0c24b0f4903ae15584d908a21c84075849109260504763821687b30f9c5d643c986ee0312193c383065505fe2ad8555070605fc19340ad815a03cc77c42fb825e0f62050c50d08ba033c09283c90141008e01185ce81bf1a2406f82a305f50fe61fc88f309622a221fcc4a9096e23d2171c36b07220b8a1ccc5db0b350b8e1cc833f06860b8c01885b311f10e661ba833f06d609742eb8075091e09bc17a81b9086d0e462ec816106fa09541cc42e387220b8a1fac4bd07050e661cc80c48533097414c826e87df130420c437380ea0c1c09183730052044c35443d9823600a21ebc343119d0ed625884a912590eb61a1893887370cfc54d4391806e08f403f835904ba0cb409d81c70b310a661cc825d00e60ca4196837d05310dae1b583908733178c3bf437380ea048c1b94391867e1d1a171c25d06520e0c171877e86e70c1c0a4802886d701fc02b4367867e2aea183c257045e09ba091c23d02450c0619f8ab685ff03d409942fb8d1214242af424988b2092217bc0bb041d082605e820885df143c28f80d708be13ba05ac0b5031502de1b180b685d3143c268842685cf00640354005800a11fa166c00508d10b0e0028466844300141104087800a021a15bc005097104960028124854700141514227800a089a143c00507ad09fe00285e484e300142fc41c7800a071a124c005058508a6002839a83cb00142e941db800a0fd2096c0050259075600283d880e3001403841a7800a069a0e6c005039906a600281a8838b001427c41b9800a0e620dbc0050d6904fe0028736825300141f740dd800a09fa062c005018900a60028028819f001474740a98c4e02a2064c31b065502fe22884a9062901de00280768173047c0ee40b781320ada030c33f0061017e089805d800a0dca02ac3b505fd008e00281290a79002e0028099056e004417782f70a22076c06284dd08760fe401185810396002a011c023051206da00ec3010f0d00461b18010802b183c2bf401181320ae2002c011000a0ce419f86fd100a00543eb81bb061608fc3f985c11061005637e80050672004419f8805003a20a405f80b900c2017c02e81b9002a20e438e84a509b61324758882b075a0614228810108e206943cb863f04de09c411f823710620bec2d985a10e2a22a200ec4d5024e0a1a00ac00506721bf4414871d03721bf400283390022017c02e84db099204fc758882b03f206140808198800b0014030805f01920014008805d002a033c43d4015800a00544608011003a129426a84db10d204fc22880b700aa07142de8800816f018402e82e705d209a411b8800803b001400a88c10022018402f805d050e0634080812703e221a4228801d016e153c1c8880105ce08dc1344015800a037400a887a81bb0044264871c802b00442438015000a018402e806f01ba09ba02ac00500220074080811f08e201543a481e50721005602e801509b60f8a06ec801047e17044514011800a1bf400840b780ba1c64181830708e90076313806100be0d94193883706d60d9c462884703060d641408101023e064421787ef03aa21ec00e813f0ec2022a00ec01d01b90046008833906861f12008c837066e1f3a002c6fd02ae01a4778813f000a08a400883370491004677880110172017c02e84df059a02da008c0691de200420bec56902f91116254872081530d6405443ad8c5a18bc41543958782134c75686590ab909e679082b283d707ac28e8aa28073104c01c839504f211141d6447f88d210ba1c6c5b90b7e2e720cdc6cf03360eb2110c38d0f2503a611080e8810f049404344698c9a187c233c46908ce00a207bc0f70e5d0e2619f83c68643095c13441bf87160d941c481bf064105160a2847f1329147655a851d15310a4631282908a3328fc2dc8a508a2f1a24284841f8c16107c070841b883e40d420d45058a0a2e2c2e18a3e8a0b17042df8a088a030a9c18241378b8216fc09b433389aa0cca274c5b317950106264814b0082119477f44e7829614aa265c515088d065e28c819680f70e0c16a807a839f16c42da8a82827316c40184041829606240e780410271065e0cb8608828b11fc0a244b9845a08e401444a19e6a0caa24ec65b0abd1206104855e88ff0da41b3898688c72aac0fc897688c30cfc53e43518b7216c41a842c988c2197429787330592128a22acb090b662c5221ac43512aa16cc4af44358b7216c44a941e3840e078a1fdc4bf093a1aac0924085810a26b40fa894a87e3196c30543c7868623fa1bdc4351575025604a8aba86bb145c2914351894200c2170c48912ae0cf455e4125822a049401442d18c62159a155c6330b0906be1fd81ae8197008c065424386be090a129c4bf1e2903f631d80fc843f14041f8404380ba010a0e6c3610a7d069e1ae81a68197005c065415581ea073209dc01704a503f6314846281cb1a0416840e38bb61c9a019c5090065037e34485c6816f055405b408583fa1a32023c127093900c61e38ac90062011c1708acb010a145406f835111fa00c407183c715920b84565881b05062b042d084d5157216542404085878e2b2401886811036039427683d880630b84565861b155e) (ReplayFast.packedGroup 6 0x37c0238071004a18ec0218065019614d420280bf09c203a40bb84fb1d023a142078ded007e0f8a06fc065008e0004038814d1e6d02fe31d8047008604b40d6406583ce18ec023804300ca217c17a848d0476038415c4065808e01c4032823f02a200dc05ec0f31e6d019631d8065008e010c31d84fb067e170c1cf4065808e01d403282f5047609ca032c0bf008e01c40a4807503ce18ec02180bd030a06342528064817b02f406f406585e20d1408080f503d601940f083650cb60f841d1812683d70bc419340bf808e01d41788071029218ec0218233015609cc1d1832b017a0d9405f8185094a040407a838304ea196c093c127057608620f3c047036f097437d41b1836e076c76841ad867e0ab2093c30308ee0aba043c3c109aa021a070cf5901c215d206fc1270c0d010e1de83dd077a223444583cb10be097c2b781910262141c113807102b6187431184e100861c5c27880de832310742038423087a1faa0adc07503d904c604d82b10ae9010e270825f0ade186430e8623029a010c0f6410b81e604c4026810a824f14dc107408787723b4430e8571010d042e0558153079a076a03dc07b0651037e19584a1065a0e0c13083f1021502fe139818d017b0be41074077817a083a023c36b05c6011c093829d01be043c14383f10c0e075403983e3017e056c03b8673032212220adc4cd08ae192c0ad84888323150424b415b8b223be409ecedb08d5049e093836b008e17f4162412786d6011c0ad8127062202fc34487790c16122416b850b0d12189c1b08541057e016c27182610279056e05f836b008e17f4171810f0122056a0bfc3b5073a2e8a0adc3430a71037e1a1804706d617f405f83ef0982037c29c413d9f4e05fa093c50b0d12130412782a30aa902fe1b580470bfa0b8c08780be8153193c054410f89b61062048c6890ef2024428b404786d6011c075c68101ab0a8430585df050d02fe2d08386815f3b6c3c040518b8216cc5214047821e011c10e810f008e01441b9831c808f043c02383ff021e011c028837307a5011e023810f024d011e0238051021e056c19f84d508ce0352045c5b50061011e02880470c56043c0cf80af0c7a0484783808b0a360cfc53784d500ea0da40c781f103bd02be31e819f00a2011c315810f0116146c19f837308c629bc1b481de81170cfc1b98a9a80a3043c028833f155601fc51685b7181d0146087808b07fe022c08781eb021e011c02883eb011602bc1d681b1091102be1d6851b08a202bc1eb848906c20c543b587a7096a183448e40af83f20d0c2d683691239022e0878051035a02bc5e0808b1e0e0f4a045c10f00ea2f844dd833f157e060c1ac807f060e02fc08086e70116064413a40af835a043c02883eb008e18ac0578ba301d63c1c18b40eb8a3626840fc85f703be1da419f836503ce2a34140818303220d22057c0470c56043c0758f07067e2a6c03a8451027a0d941288485032202bc55240eb82b2011c315810f06320cfc110851b036225dc23185f70b5a1da43b5876706da0c0c0f48e9101d508860878a9b00fe09f20d8c4510a3618ac0c18359020202fc2e487a70e820aac3a585f2835b043c02883eb035a0cfc55f807f148216dc61441ad821e011c028833f0c5606b42938a8d17463c1c28d8445134106b6023862b021e06b47838a6f15360da403a813d8a36114414b858d027a077a0d6c10f035a01fc087822106d201d413e858d036216b409ec101027a1c9213eca190b6e2f6a110c07f021e27cc2db8b54835b29bc54d846304f901460878051033e0872028c19f021e0ffc0cf8051021e0cfc0d68489041701fc00041ad835a07ae1a1892c835b0d0c327836b11f2189c01b835900fe0d3411e822f0b22250c11081ad029a0d541968ed904c2181a0cbc947096624b2028c10f00a2049e19f834311f201fc47185b712a501461b5807505e2109a023c051021e0b8c0238b530ac2056c1804051821e0b8c0238b53184618a4606863b17720b1c19f8ab7006e060c1ac823d045e04041a68bf5058615847838051136607ac5ec40519e0e12544d9836503f2082c2234047821e0b8c6118629181a0d0c1b48951032e18f41808f07024e26cc77c81f90cba077c0238050832f043c1718c23181a0d0c4a883690c5218ec5dc82c7067e2adc78389b303f2065c0ef85ad17ea145439c8bd888b70cfc0d1410f821e1684171833f034601fc1c3c3430b822392087c5a105c6043c0cf838717c6305c22d8bc702b611a222dc4ad0b420b8c228833f158e00dc0c1835900fe3c1c18a810113821b9c045819103c10e1e31e82e30b420e1c22d4467877611f222dc33f08b50e1e087819f070e056c21bc33f0b6600c21c3c5a105c610dc1c385c1067e28442a98a8e870f146c233874106063a441c344378b420b8c19f8436887714dc12a410f821e10ea234c33f158d10ee2d082e3067e2b1c03f85c11491043e31e833f0c520dac03a82f1084e1684171843b1e0e2ab45388a9d0c1a146c3d287a7060607a42338a8f06ae0e0c08744678af61c8221dc5a105c610ec22dcaad00fe1704517443b8c521684171843b06e629c454e897906d2146c222c1f903bd0dce26a812706e60ec4378443b8b420b8c21b843b12f201fc2e0896a8877146c31485a103f217dc0ef87690af60da41818445165d)) (q (ReplayFast.packedGroup 6 0x2c0c256862d006a18fc3c883030e420e8c57685bf160e02ac030833900922bb42df8b07048a170c4f440a99dde0462024c0a7009204b419c822900fe012619c863b015216dc2d880590092085a054c5b3065d027e16280a900ad012619281f8803f0bd400f8184807f1314101850b023e0d842ac82eb03ae00fc0c381291e5e072c024809f017610e40594129898a149426b408d8252023406240b9840602e2070c32501c102260448a89095a2a2a08cc1190cb60ba2095c50b0406136c0c485d1093a075a08cc50b04060484268828a81a304ac08c81da814f0ce430b8339014e03440e681c90462029e06885e9014e03440028248827b04f409941eb8d02192c02d41cd8b6e16d44f241c9847e222a0e3c2d3029d06461d58190819f033c14486f680170d8c00540cb804a032a0bbc56f02ed06a60d482be80fb11542dc807c810b02142d981938e1e233c0fe89a8832315344ba41798d120fb2091c04f050902de0c68066800b01fc00240a7814e16e42d887e6802302dc00882ed05290356176826a815b192c0bc400582c608c412e8057015a048c2eb80050bb20352056c25d06520cb47dc8391015a0fd20bcc1c70495001612e8329065a001401b81511e7e05e41344005824609742eb8329038e00141ac8190800b3be4117825d0652175c0918f070c4e071c002827503233c6c2ce40ad86b200dc056818d84ba0cb4313814d068e06e2092c503094502d617d81b900d5010e1fb825a806b00d405a85a300860ce405a80330b4a01f62d88b068087010c44682130476051a021c07d05b2010a05ac03500660ce422a8035006618ec02c812d0169035e0e383e6816b00d401981ea80bf0d6402f8182814f0ce422a408f867e04e2044c4b309522a62037c18f01e6063201ac06f006a03bc019808f00de02240c8803506be192c340829103250226019819100de023c01a82f50916064c13b86070d22022201ac191011e00cc24680350439023e0c8807f011e01bc019820909aa0342047c19105ea01bc2468607011e07240538237039a03bc16740a78322123417a808f0c1619640378033014e0902047c06f01ae023c019806f016a035e0c8848d05ea01bc10382370916090c35f82b9051200a416783b107c1029e11c822d019e034426a80d709aa1914092406f8322029c037823585ea08dc2458f2104d5029e0c8855300df06440378363006608d401ac2f5064a08ec13580350565024e1b18093014d081e0c881a3040d092617a848b046e007a0c9c2f506be064c245406f832201bc0d1c32505b20382037c19105ea01bc30387bd0cb6068c245823705ce00dc828424184f209aa0d1c06f0345064e01a8237032508d60198234840f00cc19785bf040d01be03a8191006601bc11ac415065d073613c826c83930bd415c82b5045a16a20c8c0eb032106c644583bd04be182c158856f080d065618983d8832309040c881c9032a073411a81b1004a06a20e4c249006607240f9424984820644019888b04be15bc0d483bd034203420cbc3e90b42065a123c03306720d0c369421d806608720d9c50d077606ca10ec32f0b420ce419f8a608323064410e8339006606b41a1812d120e170c46b421d858a064610e824100e2222c1de8025026306440248130832f14b40cb40b581a201d4777812109aa0d5c22f80b480470afc1178022843b08740b18241806608c619c82298452279c2d989e8845316dc2e08b0684430d742e084ba80c70e141ac8037068a018a100c20109ed0876241888d035908661238a0f0b6e2eea10bc33f139508261dd83dc81c30bd4246885f04761ef415c868101c107e624682f50476007c13d41eb86721b820ddc23f0375079e3128248839f12fc22c850d00aa0fea0d1c03301a1042e19c810a824f187c232822882170d0c48740d5838e165a023c021015500ce019810b008e08fc1cb865b01aa01fc44581468217049c0f3810b01d600ca0c9c19304d90616246827a824f00cc02381270476090411881850c0206820c2c6810362175c130860a824f011c4458033024e037e19f80de82ef0edc76841278542177c045868109da0312089c03101db16c474640df839e00c2021c0df008501f603e8c310b6a2e42045c37d0bc203b2032c07500c900ce1a1803280f7170c541403383ce00cc2d1807b0b62256a03dc047025a0cfc09c803380660cfc03d895f11fe01fc045407b822600cc023833f078a0ef403d823f024d044e023885f02260cfc01880330b6e2772089c23f02460544089827e824f05440a9811303b5042e19f83c70b46068a06fc5b10b7a290a05fc95f011716dc474407d8b6216ec5c7407b81162a0a032c4d507c9010e61885b7148900ce02185fd008e010c34485af0ef21cd41198071004a01940878033047e008c03382db0cba10fc104855a8067011c02187350d1216bc03287790d120b6c21e80330359019617c80e30189010e023823300e2005c02183c1019e019408c833a80cb011c02183c11d42217c0558071002e08cc06780650292042c0a6831b00fa196432e8275042e01ea032c04700860f0405582170659010e0238071004a08cc31d804300ca008c05f80cb004a101406f863b05ea08ec35980e909c214d427d81771d02103474240df891a0bd43038371087e1c5a05fc047046601c401280650046) (ReplayFast.packedGroup 6 0x108c1d7805b003209c4099802301e6049202dc6271df2054432a80af03710146313864b0d02105c05785910cba0b24432841e809300ec00587fb04b2109c005803b092a015c20b868109ce04fc305403b858a00e431d804900a2043c01d4051894a1064074404980ae0b1402486890e6a1de417c81d501220b6c02d843d0a4101261628049001600cc31d84e100a208340428e5880a3173c1b0811700ba0ebc1ee4049801600cc03a8003060e0b1431381a107460ebc2bb861f089e086423781a50f2e18fc366862d00a22f62003cfb9000d010e329865d027a3be201dc44b0b6605fa01cc0ef0365006e15f832902a200dc79f801a804706bc2bb816e80370cb43898268802b0cdc4754011885e09d2006c3b105f500260068075001208fc109823300d5003600684eb001300ec2c3800906be0122006c067007600241ac838106be0d8432e865b061e00e402781d309da026c00684e502a608cc17f81330016008c03580f3019a018c0b58010801b00241b08039009e0d7c32d803b061e13b4033865d002a006c00c83cf00d6182c20d800d0861005600483610072013c1af865b007613b404d81d300ce0d641c0865d08f60eec00a820d016a04ac7248deb1cea39c40b985450102233201cc009061e0d7c055803900d2012201cc00906c2027c00c830f00760404033835906be01ac389806b1f1a196c10680ab0702197405982e50b5e108c0a7828d04420304021820d02ca04dc10681931c82378c71d8e430b1e00e2059cf8d070202d4106865d0cb616bc211828d0256030204fc009061e00ec055835f02da0122033c0090cb63b941af81630091005639a84cd0029018e03983db090100ee004835f007607bc02b403b80120d7c0dd402387b601aa008c20d01d2056c0de81288013189c01d80670a160044004803702f20784031835b0356030c12780b28023004401b823f00ce01fc04f40118076004401140678012082c01d4043828a031a004c03b0046004411a801100ce010c16e800880cf0ecc750400980760024033401181a600ec013801102ee015a008c2370021034e06981ef0e59030608f8e6901820a7c46c40d38076002418640c19bd639c42098e6e808700ec011803b0182010c1d78506808703040218587007603040118009004e4144021848b0392019e1538066808700ec01180430bcd030606081ef00fe0b12060c07f0076002410d40bb857e02e611f82c4816b072c069403b80fe00ea04ec09d0565019e0058304807700ec06d8066816308f433b40438ae6010a035c273038e09ba033c067047e01260058500807702d4060803a807f02ec47485b911c500ee01d806900fe0e5c01f800b021500fe05a803f047e02d401d81bb007e0e0431380490162002c066806b00161a2425282a7040205a40fa80b8809302d401d81bb007e0e04260804900160334035c16704ce1cd201fc03f00d601b603683e0816304ec05841458b8214ca063c0c711d900ee033823f046e00ec091c58700ad042e47585c112ad031e46d88e10b1a237201dc03b016a0306033823d031100ee0338237030e048c0338237070208fc05a820d0396051413380c7023e00ec1c780c1032e16dc236403b8702042c10680b500ce08dc11f8123039608bc11e814504ce031c7c684e107b6181c0b28ef9020204cc00d827101ea002c76d8543087e10f401d841d02e204a20a2c0c702bd048e0338237030e019c085817500e6098c1cc84bd0189042e033823d016a06240338237030e019c11b823f016a05d41338381041a05140e5811f0382064c0858123185507061a185c10a3106fe19b8b1a828b3e341c0820d0a961c4c0a24175841a02d41c0804902ea057a0a2c145038204a20a2c20d037e05120e5c343019902d603381cb045e3be408d80b507620f720e5cef900ce08dc11f847b08f2072c7c684230589072e23d83e08377002c0fd418983060bfc17e40c78276031a0bac00b019905a6326834082cf05a471381671b8505a60b481751b65061e00588eb0b6e25820b8c1870cea05c20c3cb2715de07fc5bd41718cf237920b2ce2502ca39120afc15f02e205946d9415f9c2a059c6dd415b837a0cd2095c2470a0904a61a183371309048e71e85ff1c89047e71581651c91046608c85bd0b7616e45004119823228f42e18b88823316fc2e08a06817716f42e08954817326e45fd8b5908a62efa059c53b09e902a64af85bd11cd006e012801b026501ae142806a814f072c13a804f05fd013631382cc8093019c77c804d1d6900fe091806a802b0b04267400b801600540e48128802b0ce4114807f0251002e053800b025a04a2005c04906720462004c049014e005419c80090016029c09480b9045100260538009001604a4185803e8013012419c800b00122c64053803515f202a457a815f020204aa005c049014e002c00ac1bb03e5002e19c80490016184c58a400b80920ce40c38aed014e056c0248339030e2bb458180a701663bbc57a84b3006a2c1c094811f03d62c6436187910ee602ec04c86d500160fcc1d182250029061e19c8049014e16fc58381bb025301240f940b380920ce457c83390092029c0598af5084a01e408ccb070b7e2bb2059c62d0672012401a8b03095a18fc3c88303014e1c841d180b30daa02ee4f485c102b62c1a059c3390092))) (q (q (ReplayFast.packedGroup 6 0x3c31d8085005e0024244800300221a240034011805e023c1c4400f867e0e7a003c88b077a0082001c009005e00cc003800f0022009c18e8075081618140a584e70992017c3118003065a01dc03680830baa382421d82550cda182a008c00f000e00bc013807505e200e4017800700120c740138087051e0154210803300ae06743c84007800e03ac007c02f002200bc00483670b7a3c22003c02f0066003c044808d0466001c0db807108760534195832d06ca020c126842d08b6018416885cd0059001e044802f0066003c0458007154210b42568075010e015c1a5879108a20c0c23783a307c1001e0178089011a022c03880070066006c02a80570f1e1e5c74881b509fa01fa00dc34301fa021c1e0843300a60c7c00d81910bf5001e012862301c6223412e856d0802001c07d408d805e0224008c08b0022222c076806081170cfc0174089805e0024244819f00120f4c3148033067e2a6c024c4ad0a360122041c4e700be083a01cc68109da0394062402f801e020c017807503da086a017c02f0b6e00e2042c5c309f5020e0078500810308cc1e58177005101fe03085b70899003e06d800e80f7040c08683090e4205f43c3403f8a8e169c42d400f8b0e00fc0a3800f11160cf4089403f8012161c01f407995360cf449c407392460cf453e406d9da2049c0a9406b95560cf44a3406781920d4a01fc03f067a275c2de8aba80cb31045e58be7183601062c6838b033100260208587000200242bc833d0e8d00260208587001215e421a405d807201462da84fa80830024000805d0b6600e648d8030805f23ac19e89de8013043c01c802f000201d417880090296181420585ef09ce132402f80770082175435980f709360cac15186710a61002601c80eb0072161c017805d00a213a400485b3183500260a182f50b66181c00485c518822f9c031c1410555014602e80390b0e0a9a021c7690f4a13f201cc0db00ba15e400a402f805e134420c402f808600e408a84d5005e0bd435982b7076211f2017c051008600bc02e84d50c8e0e3201cc04300a2135403a818b031e052417b807701ce0f7c1d883c3056e00e2021c03b00ba15e4021405180a215e402e80790085017e0a585ef09920474138849e80bb000421b403584ba175c1ba82b70069016e12c80d480a301e40284057867e16aa020c001008201d402b8293027e09a202bc0010bde175c3974055867e0222028c36300ea07dc26a835707860ec430e845f038a0adc12b822304d2033c3248050805f14341dd807509aa0ccc041802f022a187405082b704ae09a4154842280a70cfc029405189aa0484177404f81320d8c28881dd03b203d42c4404d8d021ef2024c5fb071617aa01dc3bb00c900e61908028806b09741c9402f88ba0152011c6330209006600c80390046006c0524027867e028a011c3c1003302ac005800100321294024807102a617740134019804600e400580010092037c000863b078a00d401d82f5030a10b41358f2100320d940178606809300e4011800b06c601d40a982050c3a01247e7807102aa0112024c61d0b0601c201dc3630116039404640398002037c0708022804f0cfc1fc4023800206b200dc61d01a20cea00cc289034e00642b780a480330f141d981a68023004403d89dc802316ec2de89cc801f02fc2d880a8801b08ac0c0400997ce306c2538bca800b1a0407281b08003008c0068359000209741968ef901e60dd402e40018012055c0008023001a0d642a9805f1e0e02c40c180270ae6013400840018012001403f800d00760002002c07f003600e40078019001a0d64002823d05fe09d2002c005003600e400780190a0200341ac8023014e0b2a007c00d0046003c08d80d68073006c00683590092006401c40498c4e008c00683590012006c097811b015a009c02e401b830600360118049001a3b94328865b0cfe02dc004400d801a013c024802304ba0ca41968fb9029a063402882990035014609781e6809f008c024800d04ba0ca47dc818d02a1003600680088093008c0248ee50c8e196c33f800904ba0cb477c80f302f61262006c07f00460034027816105be0dfc16a8ef4809f00140fd400d80460a0c002800c8093008c0b1807f000a1402011c02303de01fc091401588e61d6a006c00d0b7a0052011c07f004600140e48500804701fc05d8022808704642c3850480770d8431384c6807301fc00840238c4e00e401181ef00763b9406d86510cb604f400b859080770574011403980fe02e40a8403797be2efc2e48c128047001403f821a802b00544f5400d837e2592002c07f000a07240028ea1000a04b4002823f00160544027800d057e00dc01180bd0265008e1e08004801b00147508005025a002c002823f02a2013c15f83c1026603cc196800d04ca01cc0f28146801b09cc0a380e5050d0016002803b0016008c0c1803706b2078407a823d045e00a402b804300220dbc2cf800d0071010e1ac836f06ee167c1ad80010d121b1429482870a6100e6005802306b200ec0c1803703c208f4117827105fe1324789400d845e10ec00683c907fa087c1f080dd0a25008e16280390076015c16286270046173c1b08117057e01741d785070042194437540238076015c162804900a210ec02d80230c4e010a02dc3bf00d9008e20d86270136) (ReplayFast.packedGroup 5 0x2a003c00b000e134c00180071dfa24542dc8395121d001e001801b121a2424010891702ae3bc448c890b000e243c2d98912800f146c22884a7000e151c3b4876706063a4423783a30d8224442798912800f15e4253802300c60e8c20886c1000e2442011c5c50bea0b7448a40218c76002a00dc0690017000400540198c76005600180588023000c197400f8a361c6c155400d8956129c47b400b80060842004c0030015001e22886310a36129c155806303861e943d387ab060607a40da85c90922152401e802b07a2066a001c001000600342fe8003001a0bd4003800f0126002411d887f10be076c13983db0bb900260068587000e00240cf82e0801f000c00681a30006003417a8587000e0024170814b081613242f780750d66094c397832b005e3ee41ea80ae801b000c0068011000e003c261800907de0b82007c003001a00440068009001e00b41b3400f800e003c302800d006618ec0018009039e00d42f784e706020c74013810103e218ac259829b0bf6113c265400f801a0024244400d800e0034778830c801b000c16c80151de2001e00180070bfa0034001800f002308ec008400f801a00240038587003600cc0078003003218b4024400d800e000c2fe800d000e000c43f857110be0bd4246823b0572012c2b7802904d6061479080f90c3a0cac1a780ff0202161c1bc82d901c21394022805100c9003600480070b0e000c0068019809a10aa006c0070b0e002400182e1006a001c2c3800918262f7c1708c210032009402180230812003200cc0090b0e00ec5c585b5184d00464458018800f000c010823b000e0042017c06f03160444107402d8b761182013c317177d00960ca84a7177d001e06d800680470c0c31b8abd114a22845df8037094e114403d4021800e036c004835106f5006e1cd8bde801f0c7460940078006001c034800f0476004616c80190619003e003806900120b82003c003000e08ec007801100320172008c00305b2001a007c003000e0c9411d801b1dca217c16c867f10fe191c02d85e700e20f6c06582730a6a0e8417984410189001e00482e10036000c0048ee502ba191c03580950cfe1294007800703e2110c039804f0da9001e004863b00d601e4008809503a2146c011803f06ca001a00dc0030042006c11d801910be01c41e08135061a21fc30c861d0476016c42f83c50c463b94323865b07b60274152870100ce03e41a780fe8043000c16c801b80121224035807903260044007815705c1004625284af0c8e255a007c00900f20744319806b0a3602540ef854906ca1d9c7488323000f0af42a84003800e043c0014007805e)) (q (ReplayFast.packedGroup 4 0x5600489de8027000c04b401180020042005c01500150016002888b111a0ef40bb8130800f0cdc0ac8006802300440098abc801f04e400740158662001a009c003103d003e00c8ace801b000400a400b801600840ab8900801700b4005800d003e23fa005c02d1206002c778802c801b0034481802d0046002e034800a801b00b42698024801723cc47b866111ea0c7c00684510052002c342802f11f2003c23783030429003e34285f108a218cc3e187bf074a0ea41d382dd042a171418182ab001e070c2e487a70f5603c40f481b50806152421480d908921cf47ad80130056159400e402f91ea085418187210746011a016c021120100a609c88fe804b008477e8900804700841728900803f0e542dc88f88037000c0f1401784760c94001801e800f006c00180070212000452e40078016001c001802d0016005c00384af0046146c0fe85490ece3a4415585c505b9005e00b800300f9008e005800702ae00ba00bc0030046001c0058157005e00a40bb81a9044e07f419e8a59010208cc00b80310b5a0092018c36506d2069c52a402f80060cf40008a688053001c0148003067a000452b402d867a3bc40008a5a8053001c19e85b5004f000401840238016055c003800300460cf40008a5912e229a40838041004b3bc452d4023872a) (q (ReplayFast.packedGroup 2 0x1a001c0db0026000c00e800d002e00442df800a8007001400885b30005001600280170029001600a80050012000400740098c8200242db8002802b0034009c5b10005002e000801a800f001c005400f8006003c2db85b3002a005c008400380060064198802680130024009401d8012086a00cc009162d) (ReplayFast.packedGroup 0 0x30002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32673 : (runProg 6 (evenMask 217) (s32673,get4 s32673 0) p32673).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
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
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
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
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3951 := (m.poolC true [49] [2, 4] 1 0 (by decide))
  have Z3959 := (m.poolC true [52] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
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
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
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
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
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
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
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
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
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
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h28 h32 h54 h64 h69 h79 h84 h89 h96 h99 h100 h104 h116 h117 h123
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u46 := (R u62 (R u54 Z3191 54) 62)
  have u30 := (R u62 (R u54 Z3192 54) 62)
  have good : Claims4 f s32673 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4246,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z795,Z5262,Z795,Z795⟩,⟨(R (R Z1920 u69 69) u117 117),Z5831,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨Z2913,Z7081,Z2913,Z2913⟩⟩,⟨⟨Z267,(R Z4634 u117 117),Z267,Z267⟩,⟨Z1046,(R Z5369 u117 117),Z1046,Z1046⟩,⟨Z2186,Z6048,Z2186,Z2186⟩,⟨(R u126 Z3292 126),Z7837,(R u126 Z3292 126),(R u126 Z3292 126)⟩⟩,⟨⟨Z440,Z4797,Z440,Z440⟩,⟨(R u57 Z1250 57),Z5487,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u126 Z2380 126),Z6296,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3546⟩,⟨⟨Z581,Z4959,Z581,Z581⟩,⟨(R (R Z1602 u79 79) u96 96),(R Z5734 u117 117),(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨(R (R Z2607 u116 116) u118 118),Z6628,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4303,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z856 65),Z5284,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1975 u118 118),Z5855,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7223,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z297 u69 69),Z4685,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1088,Z5389,Z1088,Z1088⟩,⟨(R (R Z2240 u99 99) u123 123),Z6102,(R (R Z2240 u99 99) u123 123),(R (R Z2240 u99 99) u123 123)⟩,Z3331⟩,⟨⟨Z479,Z4852,Z479,Z479⟩,⟨Z1358,Z5534,Z1358,Z1358⟩,⟨Z2425,(R Z6376 u99 99),Z2425,Z2425⟩,Z3633⟩,⟨⟨Z623,Z5015,Z623,Z623⟩,⟨(R u65 Z1704 65),Z5754,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2668,Z6700,Z2668,Z2668⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4405 u117 117),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z906 84),Z5302,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R (R Z2024 u99 99) u104 104),(R Z5871 u117 117),(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,⟨(R (R Z3118 u116 116) u123 123),Z7453,(R (R Z3118 u116 116) u123 123),(R (R Z3118 u116 116) u123 123)⟩⟩,⟨⟨(R u71 Z329 71),Z4722,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1137 7),(R Z5408 u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u100 Z2273 100),(R Z6152 u104 104),(R u100 Z2273 100),(R u100 Z2273 100)⟩,Z3385⟩,⟨⟨Z514,Z4876,Z514,Z514⟩,⟨(R u28 Z1410 28),(R Z5562 u117 117),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨Z2461,Z6448,Z2461,Z2461⟩,Z3707⟩,⟨⟨Z663,Z5050,Z663,Z663⟩,⟨(R u100 Z1752 100),Z5778,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u62 (R u54 Z2790 54) 62),(R Z6791 u116 116),(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩,Z3986⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4574 u117 117),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z997 84),Z5322,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u121 Z2121 121),Z5996,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3211,Z7602,Z3211,Z3211⟩⟩,⟨⟨(R u71 Z363 71),Z4777,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1174 71),Z5428,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2291,Z6224,Z2291,Z2291⟩,Z3449⟩,⟨⟨Z550,(R Z4899 u117 117),Z550,Z550⟩,⟨(R u126 Z1545 126),Z5580,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2507,Z6520,Z2507,Z2507⟩,Z3752⟩,⟨⟨(R u7 Z710 7),Z5207,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R (R u100 (R Z1867 u99 99) 100) u104 104) u116 116),Z5806,(R (R (R u100 (R Z1867 u99 99) 100) u104 104) u116 116),(R (R (R u100 (R Z1867 u99 99) 100) u104 104) u116 116)⟩,⟨Z2860,Z6935,Z2860,Z2860⟩,Z4093⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4270,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z805 u79 79) u96 96),Z5266,(R (R Z805 u79 79) u96 96),(R (R Z805 u79 79) u96 96)⟩,⟨Z1924,Z5835,Z1924,Z1924⟩,⟨(R (R Z2928 u104 104) u118 118),(R Z7155 u99 99),(R (R Z2928 u104 104) u118 118),(R (R Z2928 u104 104) u118 118)⟩⟩,⟨⟨Z271,Z4650,Z271,Z271⟩,⟨Z1054,Z5373,Z1054,Z1054⟩,⟨Z2194,Z6058,Z2194,Z2194⟩,(R u126 Z3304 126)⟩,⟨⟨Z456,Z4803,Z456,Z456⟩,⟨(R u28 Z1291 28),Z5496,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R u126 Z2388 126),Z6316,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3589⟩,⟨⟨(R Z595 u92 92),Z4968,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R u32 (R u28 Z1611 28) 32),Z5740,(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,⟨Z2613,(R (R Z6648 u99 99) u116 116),Z2613,Z2613⟩,Z3837⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4330,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z885 u20 20),Z5289,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u7 Z1984 7),(R Z5859 u117 117),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3019 57),Z7262,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4694 u117 117),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1105,Z5396,Z1105,Z1105⟩,⟨Z2245,Z6112,Z2245,Z2245⟩,Z3351⟩,⟨⟨Z483,Z4859,Z483,Z483⟩,⟨(R (R (R Z1389 u89 89) u92 92) u123 123),Z5541,(R (R (R Z1389 u89 89) u92 92) u123 123),(R (R (R Z1389 u89 89) u92 92) u123 123)⟩,⟨Z2432,Z6400,Z2432,Z2432⟩,Z3645⟩,⟨⟨Z632,Z5036,Z632,Z632⟩,⟨Z1732,Z5762,Z1732,Z1732⟩,⟨(R u54 Z2723 54),Z6715,(R u54 Z2723 54),(R u54 Z2723 54)⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4415,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z910,Z5306,Z910,Z910⟩,⟨(R Z2053 u36 36),Z5958,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R (R Z3123 u92 92) u116 116),(R Z7459 u116 116),(R (R Z3123 u92 92) u116 116),(R (R Z3123 u92 92) u116 116)⟩⟩,⟨⟨(R u7 Z335 7),Z4735,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1145 7),(R Z5412 u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u100 Z2277 100),Z6168,(R u100 Z2277 100),(R u100 Z2277 100)⟩,Z3412⟩,⟨⟨Z522,Z4884,Z522,Z522⟩,⟨(R (R Z1470 u30 30) u61 61),Z5566,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6468 u99 99),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3715⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z5055,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1756,(R Z5783 u117 117),Z1756,Z1756⟩,⟨Z2827,Z6885,Z2827,Z2827⟩,Z4014⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4582,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R (R u84 Z1017 84) u92 92),Z5326,(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨(R u121 Z2128 121),(R Z6012 u104 104),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7658 u116 116),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z387,Z4781,Z387,Z387⟩,⟨(R u32 Z1197 32),Z5456,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6240,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3455⟩,⟨⟨(R u28 Z556 28),Z4931,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u32 Z1557 32),Z5585,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u57 Z2521 57),Z6572,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3759⟩,⟨⟨(R u7 Z720 7),(R Z5218 u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1876,(R Z5813 u117 117),Z1876,Z1876⟩,⟨(R Z2873 u117 117),Z7005,(R Z2873 u117 117),(R Z2873 u117 117)⟩,(R Z4107 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4286,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z809 u79 79) u96 96),Z5272,(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨(R u54 Z1936 54),Z5840,(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨(R u57 Z2947 57),Z7171,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z289,Z4662,Z289,Z289⟩,⟨(R (R Z1073 u69 69) u117 117),(R Z5378 u117 117),(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,⟨Z2210,(R Z6074 u99 99),Z2210,Z2210⟩,Z3319⟩,⟨⟨Z467,Z4808,Z467,Z467⟩,⟨(R (R Z1336 u89 89) u92 92),Z5500,(R (R Z1336 u89 89) u92 92),(R (R Z1336 u89 89) u92 92)⟩,⟨(R u126 Z2394 126),Z6334,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3595⟩,⟨⟨Z599,(R Z4975 u117 117),Z599,Z599⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),Z5744,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨Z2632,(R Z6668 u116 116),Z2632,Z2632⟩,Z3859⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4346,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z894 84),(R Z5294 u117 117),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u7 Z1992 7),(R Z5863 u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3029 57),Z7296,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z311 7),Z4702,(R u7 Z311 7),(R u7 Z311 7)⟩,⟨Z1114,Z5400,Z1114,Z1114⟩,⟨Z2252,Z6126,Z2252,Z2252⟩,Z3357⟩,⟨⟨Z487,(R Z4864 u117 117),Z487,Z487⟩,⟨(R u32 (R u28 Z1395 28) 32),(R Z5547 u117 117),(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,⟨Z2441,Z6420,Z2441,Z2441⟩,Z3661⟩,⟨⟨(R (R Z647 u69 69) u79 79),Z5041,(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨(R u100 Z1740 100),(R Z5770 u117 117),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R u62 (R u54 Z2774 54) 62),Z6749,(R u62 (R u54 Z2774 54) 62),(R u62 (R u54 Z2774 54) 62)⟩,Z3911⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4550,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z940 u20 20),Z5310,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u57 Z2086 57),Z5968,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3195 126),Z7465,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4747 u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1158 71),Z5416,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2281,Z6184,Z2281,Z2281⟩,Z3425⟩,⟨⟨(R Z541 u79 79),Z4889,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R Z1495 u89 89),Z5571,(R Z1495 u89 89),(R Z1495 u89 89)⟩,⟨Z2487,Z6484,Z2487,Z2487⟩,Z3722⟩,⟨⟨Z685,Z5199,Z685,Z685⟩,⟨Z1779,Z5791,Z1779,Z1779⟩,⟨Z2842,Z6923,Z2842,Z2842⟩,Z4046⟩⟩,⟨⟨⟨(R u100 Z185 100),Z4595,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R (R (R u84 Z1021 84) u92 92) u116 116),Z5335,(R (R (R u84 Z1021 84) u92 92) u116 116),(R (R (R u84 Z1021 84) u92 92) u116 116)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6028,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3247,(R (R Z7789 u104 104) u116 116),Z3247,Z3247⟩⟩,⟨⟨(R u1 Z402 1),Z4788,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u84 Z1215 84),Z5463,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2336,Z6260,Z2336,Z2336⟩,Z3498⟩,⟨⟨(R u28 Z563 28),Z4937,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨Z1568,Z5717,Z1568,Z1568⟩,⟨(R u121 Z2542 121),(R Z6584 u104 104),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3764⟩,⟨⟨Z758,Z5227,Z758,Z758⟩,⟨Z1893,(R Z5819 u117 117),Z1893,Z1893⟩,⟨Z2878,Z7049,Z2878,Z2878⟩,Z4115⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4294,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z840 65),Z5279,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1959,(R Z5847 u117 117),Z1959,Z1959⟩,⟨(R u121 Z2958 121),Z7199,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z293,(R Z4678 u117 117),Z293,Z293⟩,⟨Z1077,Z5383,Z1077,Z1077⟩,⟨Z2228,(R Z6084 u104 104),Z2228,Z2228⟩,Z3324⟩,⟨⟨Z473,Z4812,Z473,Z473⟩,⟨Z1341,(R Z5505 u117 117),Z1341,Z1341⟩,⟨Z2404,Z6352,Z2404,Z2404⟩,Z3615⟩,⟨⟨Z615,Z5006,Z615,Z615⟩,⟨(R u65 Z1692 65),(R Z5748 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R Z2663 u99 99) u116 116) u123 123),(R (R Z6684 u104 104) u116 116),(R (R (R Z2663 u99 99) u116 116) u123 123),(R (R (R Z2663 u99 99) u116 116) u123 123)⟩,Z3864⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4366,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z902 84),Z5298,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u7 Z1997 7),Z5867,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3034 57),Z7392,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4714 u117 117),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1128 u118 118),(R Z5404 u117 117),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2261,(R Z6142 u99 99),Z2261,Z2261⟩,Z3378⟩,⟨⟨Z491,Z4870,Z491,Z491⟩,⟨(R u32 (R u28 Z1401 28) 32),(R Z5555 u117 117),(R u32 (R u28 Z1401 28) 32),(R u32 (R u28 Z1401 28) 32)⟩,⟨(R Z2452 u79 79),(R Z6432 u104 104),(R Z2452 u79 79),(R Z2452 u79 79)⟩,Z3689⟩,⟨⟨Z652,Z5045,Z652,Z652⟩,⟨Z1746,Z5774,Z1746,Z1746⟩,⟨(R u62 (R u54 Z2783 54) 62),Z6780,(R u62 (R u54 Z2783 54) 62),(R u62 (R u54 Z2783 54) 62)⟩,Z3951⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4563,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z948 84),Z5317,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u121 Z2112 121),Z5980,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u126 Z3202 126),(R Z7484 u116 116),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u7 Z343 7),Z4773,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1167 71),Z5423,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u100 Z2285 100),(R Z6208 u99 99),(R u100 Z2285 100),(R u100 Z2285 100)⟩,Z3441⟩,⟨⟨Z546,Z4893,Z546,Z546⟩,⟨(R u126 Z1533 126),Z5575,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2503,Z6504,Z2503,Z2503⟩,Z3738⟩,⟨⟨Z702,Z5203,Z702,Z702⟩,⟨Z1791,Z5802,Z1791,Z1791⟩,⟨Z2856,Z6928,Z2856,Z2856⟩,Z4067⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4610,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1032,Z5365,Z1032,Z1032⟩,⟨Z2175,Z6036,Z2175,Z2175⟩,⟨(R Z3260 u123 123),(R Z7809 u104 104),(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩,⟨⟨(R u65 Z424 65),Z4793,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u84 Z1227 84),(R Z5477 u117 117),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2345,(R Z6276 u104 104),Z2345,Z2345⟩,Z3505⟩,⟨⟨Z574,Z4947,Z574,Z574⟩,⟨Z1592,(R Z5728 u117 117),Z1592,Z1592⟩,⟨Z2560,Z6600,Z2560,Z2560⟩,Z3806⟩,⟨⟨(R u32 Z774 32),Z5258,(R u32 Z774 32),(R u32 Z774 32)⟩,⟨Z1899,Z5825,Z1899,Z1899⟩,⟨Z2884,Z7073,Z2884,Z2884⟩,Z4226⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4250,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z797,Z5263,Z797,Z797⟩,⟨(R (R Z1921 u69 69) u117 117),(R Z5832 u117 117),(R (R Z1921 u69 69) u117 117),(R (R Z1921 u69 69) u117 117)⟩,⟨(R (R (R Z2925 u104 104) u116 116) u118 118),Z7119,(R (R (R Z2925 u104 104) u116 116) u118 118),(R (R (R Z2925 u104 104) u116 116) u118 118)⟩⟩,⟨⟨Z268,(R Z4635 u117 117),Z268,Z268⟩,⟨Z1047,Z5370,Z1047,Z1047⟩,⟨Z2187,Z6050,Z2187,Z2187⟩,⟨(R u126 Z3293 126),Z7841,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z450,Z4798,Z450,Z450⟩,⟨(R u57 Z1254 57),(R Z5490 u117 117),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u126 Z2382 126),Z6300,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3550⟩,⟨⟨Z585,(R Z4962 u117 117),Z585,Z585⟩,⟨(R (R Z1603 u79 79) u96 96),Z5736,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨(R (R Z2608 u116 116) u118 118),(R Z6632 u99 99),(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4306,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z859 u89 89),Z5286,(R Z859 u89 89),(R Z859 u89 89)⟩,⟨(R (R Z1976 u104 104) u118 118),Z5856,(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7258 u99 99),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z302 7),Z4686,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u54 Z1089 54),Z5390,(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R (R Z2241 u99 99) u123 123),Z6104,(R (R Z2241 u99 99) u123 123),(R (R Z2241 u99 99) u123 123)⟩,Z3333⟩,⟨⟨Z480,Z4853,Z480,Z480⟩,⟨Z1361,Z5537,Z1361,Z1361⟩,⟨Z2427,Z6380,Z2427,Z2427⟩,Z3635⟩,⟨⟨Z624,(R Z5017 u117 117),Z624,Z624⟩,⟨Z1712,Z5755,Z1712,Z1712⟩,⟨Z2671,(R Z6704 u116 116),Z2671,Z2671⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4407 u117 117),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z907,(R Z5303 u117 117),Z907,Z907⟩,⟨Z2044,Z5872,Z2044,Z2044⟩,⟨(R (R (R Z3119 u92 92) u116 116) u123 123),(R Z7454 u99 99),(R (R (R Z3119 u92 92) u116 116) u123 123),(R (R (R Z3119 u92 92) u116 116) u123 123)⟩⟩,⟨⟨(R u71 Z332 71),Z4726,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1139 7),Z5409,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2274,Z6158,Z2274,Z2274⟩,Z3386⟩,⟨⟨Z515,Z4877,Z515,Z515⟩,⟨(R u32 (R u28 Z1413 28) 32),Z5563,(R u32 (R u28 Z1413 28) 32),(R u32 (R u28 Z1413 28) 32)⟩,⟨Z2463,Z6452,Z2463,Z2463⟩,Z3708⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5051 u117 117),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u100 Z1753 100),(R Z5779 u117 117),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u62 (R u54 Z2792 54) 62),Z6852,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩,Z3987⟩⟩,⟨⟨⟨Z141,(R Z4575 u117 117),Z141,Z141⟩,⟨(R u84 Z999 84),(R Z5323 u117 117),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u121 Z2123 121),(R Z6002 u99 99),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3231,(R Z7614 u99 99),Z3231,Z3231⟩⟩,⟨⟨(R u71 Z365 71),Z4778,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1175 71),Z5429,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2310,(R Z6228 u116 116),Z2310,Z2310⟩,Z3451⟩,⟨⟨Z551,(R Z4900 u117 117),Z551,Z551⟩,⟨(R u126 Z1546 126),(R Z5581 u117 117),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u57 Z2509 57),Z6524,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3754⟩,⟨⟨(R u7 Z713 7),Z5208,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R (R u100 (R Z1869 u99 99) 100) u104 104) u116 116),Z5810,(R (R (R u100 (R Z1869 u99 99) 100) u104 104) u116 116),(R (R (R u100 (R Z1869 u99 99) 100) u104 104) u116 116)⟩,⟨Z2868,Z6937,Z2868,Z2868⟩,Z4098⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4274,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z806 u79 79),Z5267,(R Z806 u79 79),(R Z806 u79 79)⟩,⟨Z1925,Z5836,Z1925,Z1925⟩,⟨(R (R (R Z2930 u104 104) u116 116) u118 118),(R Z7163 u104 104),(R (R (R Z2930 u104 104) u116 116) u118 118),(R (R (R Z2930 u104 104) u116 116) u118 118)⟩⟩,⟨⟨Z272,Z4654,Z272,Z272⟩,⟨Z1060,Z5375,Z1060,Z1060⟩,⟨Z2196,Z6060,Z2196,Z2196⟩,(R Z3315 u96 96)⟩,⟨⟨Z459,Z4804,Z459,Z459⟩,⟨(R u28 Z1302 28),Z5497,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R u126 Z2390 126),(R Z6324 u99 99),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3591⟩,⟨⟨(R Z596 u92 92),Z4971,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u32 (R u28 Z1612 28) 32),Z5741,(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,⟨Z2619,(R Z6652 u99 99),Z2619,Z2619⟩,Z3841⟩⟩,⟨⟨⟨Z35,Z4334,Z35,Z35⟩,⟨(R Z887 u20 20),Z5290,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u7 Z1986 7),Z5860,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3020 57),(R Z7263 u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4695 u117 117),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1107,Z5397,Z1107,Z1107⟩,⟨Z2246,Z6118,Z2246,Z2246⟩,Z3352⟩,⟨⟨Z484,Z4861,Z484,Z484⟩,⟨(R (R (R Z1390 u89 89) u92 92) u123 123),Z5544,(R (R (R Z1390 u89 89) u92 92) u123 123),(R (R (R Z1390 u89 89) u92 92) u123 123)⟩,⟨Z2433,Z6404,Z2433,Z2433⟩,Z3647⟩,⟨⟨Z635,Z5037,Z635,Z635⟩,⟨(R Z1734 u36 36),(R Z5764 u117 117),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u54 Z2729 54),Z6731,(R u54 Z2729 54),(R u54 Z2729 54)⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4418,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z915,(R Z5307 u117 117),Z915,Z915⟩,⟨Z2054,Z5960,Z2054,Z2054⟩,⟨(R u126 (R u121 Z3151 121) 126),Z7460,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u7 Z336 7),Z4736,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1146 7),(R Z5413 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2278,Z6172,Z2278,Z2278⟩,Z3413⟩,⟨⟨Z529,(R Z4885 u117 117),Z529,Z529⟩,⟨(R (R Z1471 u30 30) u61 61),Z5567,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R Z2479 u64 64),Z6472,(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3716⟩,⟨⟨Z679,Z5193,Z679,Z679⟩,⟨Z1757,(R Z5784 u117 117),Z1757,Z1757⟩,⟨Z2830,Z6892,Z2830,Z2830⟩,Z4018⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z4586,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R (R (R u84 Z1018 84) u92 92) u116 116),Z5332,(R (R (R u84 Z1018 84) u92 92) u116 116),(R (R (R u84 Z1018 84) u92 92) u116 116)⟩,⟨Z2131,Z6018,Z2131,Z2131⟩,⟨(R (R Z3235 u61 61) u64 64),Z7701,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u1 Z389 1),Z4782,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1205 u20 20),Z5459,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6244,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3456⟩,⟨⟨Z557,Z4932,Z557,Z557⟩,⟨(R u32 Z1560 32),Z5586,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u57 Z2522 57),(R Z6576 u99 99),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3760⟩,⟨⟨(R u7 Z722 7),Z5220,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1879,Z5814,Z1879,Z1879⟩,⟨(R Z2874 u117 117),(R Z7007 u116 116),(R Z2874 u117 117),(R Z2874 u117 117)⟩,Z4110⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4287,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z811,(R Z5273 u117 117),Z811,Z811⟩,⟨Z1937,Z5841,Z1937,Z1937⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7189,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z290,Z4666,Z290,Z290⟩,⟨(R (R Z1074 u69 69) u117 117),Z5379,(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨Z2212,(R Z6076 u99 99),Z2212,Z2212⟩,Z3320⟩,⟨⟨Z469,(R Z4809 u117 117),Z469,Z469⟩,⟨(R (R Z1337 u89 89) u92 92),Z5502,(R (R Z1337 u89 89) u92 92),(R (R Z1337 u89 89) u92 92)⟩,⟨Z2396,Z6338,Z2396,Z2396⟩,Z3596⟩,⟨⟨Z602,Z4976,Z602,Z602⟩,⟨Z1659,Z5745,Z1659,Z1659⟩,⟨Z2635,Z6672,Z2635,Z2635⟩,Z3860⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4350,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z897,Z5295,Z897,Z897⟩,⟨(R u7 Z1993 7),(R Z5864 u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3030 57),Z7298,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u7 Z314 7),Z4707,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1124 u118 118),Z5401,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2254,Z6128,Z2254,Z2254⟩,Z3372⟩,⟨⟨Z488,Z4866,Z488,Z488⟩,⟨(R u28 Z1397 28),Z5548,(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2444,(R Z6424 u99 99),Z2444,Z2444⟩,Z3663⟩,⟨⟨(R (R Z649 u69 69) u79 79),Z5042,(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨(R u100 Z1741 100),Z5771,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R u62 (R u54 Z2777 54) 62),Z6755,(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩,Z3935⟩⟩,⟨⟨⟨Z88,Z4554,Z88,Z88⟩,⟨(R Z942 u20 20),Z5312,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u57 Z2089 57),Z5972,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3198 126),(R Z7479 u104 104),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u7 Z340 7),Z4749,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1161 71),Z5417,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u100 Z2282 100),Z6188,(R u100 Z2282 100),(R u100 Z2282 100)⟩,Z3427⟩,⟨⟨Z543,(R Z4890 u117 117),Z543,Z543⟩,⟨(R Z1496 u89 89),Z5572,(R Z1496 u89 89),(R Z1496 u89 89)⟩,⟨Z2493,(R Z6488 u116 116),Z2493,Z2493⟩,Z3733⟩,⟨⟨Z689,Z5200,Z689,Z689⟩,⟨(R Z1787 u36 36),Z5795,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2849,Z6924,Z2849,Z2849⟩,Z4058⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),Z4602,(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨(R (R (R u84 Z1022 84) u92 92) u116 116),(R Z5336 u117 117),(R (R (R u84 Z1022 84) u92 92) u116 116),(R (R (R u84 Z1022 84) u92 92) u116 116)⟩,⟨(R Z2160 u58 58),Z6030,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3257,(R Z7790 u104 104),Z3257,Z3257⟩⟩,⟨⟨(R u65 Z415 65),Z4789,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u84 Z1220 84),Z5466,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2339,Z6264,Z2339,Z2339⟩,Z3500⟩,⟨⟨(R u28 Z565 28),Z4941,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨Z1569,Z5719,Z1569,Z1569⟩,⟨(R u121 Z2547 121),Z6588,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3776⟩,⟨⟨(R u32 Z761 32),Z5229,(R u32 Z761 32),(R u32 Z761 32)⟩,⟨Z1894,Z5822,Z1894,Z1894⟩,⟨(R u54 Z2879 54),Z7050,(R u54 Z2879 54),(R u54 Z2879 54)⟩,Z4194⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4298 u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z843 65),Z5280,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1971 u104 104) u118 118),(R Z5848 u117 117),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u121 Z2959 121),(R Z7200 u116 116),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R Z294 u69 69),(R Z4679 u117 117),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1079,Z5384,Z1079,Z1079⟩,⟨(R (R Z2236 u99 99) u123 123),Z6090,(R (R Z2236 u99 99) u123 123),(R (R Z2236 u99 99) u123 123)⟩,Z3325⟩,⟨⟨Z476,Z4818,Z476,Z476⟩,⟨(R u28 Z1346 28),Z5506,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2407,Z6356,Z2407,Z2407⟩,Z3619⟩,⟨⟨Z618,Z5007,Z618,Z618⟩,⟨(R u65 Z1694 65),(R Z5749 u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R Z2664 u99 99) u116 116) u123 123),(R Z6688 u104 104),(R (R (R Z2664 u99 99) u116 116) u123 123),(R (R (R Z2664 u99 99) u116 116) u123 123)⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4383,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z903 84),(R Z5299 u117 117),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u71 Z2018 71),Z5868,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3071,Z7414,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z321 71),(R Z4715 u117 117),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1129,Z5405,Z1129,Z1129⟩,⟨(R u100 Z2270 100),(R Z6144 u99 99),(R u100 Z2270 100),(R u100 Z2270 100)⟩,Z3380⟩,⟨⟨Z492,(R Z4872 u117 117),Z492,Z492⟩,⟨(R u28 Z1404 28),Z5558,(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨(R Z2453 u79 79),Z6436,(R Z2453 u79 79),(R Z2453 u79 79)⟩,Z3690⟩,⟨⟨Z653,Z5046,Z653,Z653⟩,⟨(R u100 Z1749 100),(R Z5775 u117 117),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u62 (R u54 Z2786 54) 62),Z6784,(R u62 (R u54 Z2786 54) 62),(R u62 (R u54 Z2786 54) 62)⟩,(R Z3959 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4566,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z950 84),Z5318,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u121 Z2115 121),Z5984,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3203 126),(R Z7486 u116 116),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u7 Z344 7),Z4774,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1169 71),Z5425,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u100 Z2286 100),Z6212,(R u100 Z2286 100),(R u100 Z2286 100)⟩,Z3443⟩,⟨⟨Z547,(R Z4894 u117 117),Z547,Z547⟩,⟨(R u126 Z1535 126),Z5576,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2504 u104 104),(R Z6508 u99 99),(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3739⟩,⟨⟨Z703,(R Z5204 u117 117),Z703,Z703⟩,⟨(R u100 Z1859 100),(R Z5803 u117 117),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2857,Z6929,Z2857,Z2857⟩,Z4082⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4614,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1038,Z5366,Z1038,Z1038⟩,⟨Z2177,Z6040,Z2177,Z2177⟩,⟨Z3261,Z7812,Z3261,Z3261⟩⟩,⟨⟨(R u65 Z428 65),Z4794,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1232 u96 96),Z5480,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2346,Z6284,Z2346,Z2346⟩,Z3517⟩,⟨⟨Z576,(R Z4948 u117 117),Z576,Z576⟩,⟨Z1594,Z5730,Z1594,Z1594⟩,⟨(R u54 Z2572 54),(R Z6604 u99 99),(R u54 Z2572 54),(R u54 Z2572 54)⟩,Z3808⟩,⟨⟨Z776,Z5259,Z776,Z776⟩,⟨Z1902,Z5826,Z1902,Z1902⟩,⟨Z2885,(R Z7077 u104 104),Z2885,Z2885⟩,Z4230⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4254,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z799,(R Z5264 u117 117),Z799,Z799⟩,⟨(R (R Z1922 u69 69) u117 117),(R Z5833 u117 117),(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R (R Z2926 u116 116) u118 118),(R Z7143 u116 116),(R (R Z2926 u116 116) u118 118),(R (R Z2926 u116 116) u118 118)⟩⟩,⟨⟨Z269,Z4642,Z269,Z269⟩,⟨Z1049,Z5371,Z1049,Z1049⟩,⟨Z2188,Z6052,Z2188,Z2188⟩,⟨(R u126 Z3301 126),(R Z7843 u104 104),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z452,Z4799,Z452,Z452⟩,⟨Z1288,Z5492,Z1288,Z1288⟩,⟨(R u126 Z2384 126),Z6304,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3563⟩,⟨⟨(R Z593 u92 92),Z4964,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R (R Z1604 u79 79) u96 96),Z5738,(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨(R Z2611 u118 118),(R (R Z6636 u99 99) u104 104),(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4310,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z864,Z5287,Z864,Z864⟩,⟨Z1977,(R Z5857 u117 117),Z1977,Z1977⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7260 u104 104),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z303 7),Z4687,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1103,Z5391,Z1103,Z1103⟩,⟨Z2242,Z6108,Z2242,Z2242⟩,Z3337⟩,⟨⟨Z481,Z4856,Z481,Z481⟩,⟨Z1384,(R Z5538 u117 117),Z1384,Z1384⟩,⟨Z2428,(R Z6384 u104 104),Z2428,Z2428⟩,Z3642⟩,⟨⟨Z625,(R Z5025 u117 117),Z625,Z625⟩,⟨Z1720,(R Z5757 u117 117),Z1720,Z1720⟩,⟨Z2677,Z6708,Z2677,Z2677⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4411,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z908,Z5304,Z908,Z908⟩,⟨(R Z2051 u36 36),Z5954,(R Z2051 u36 36),(R Z2051 u36 36)⟩,⟨(R (R Z3120 u92 92) u123 123),(R Z7456 u104 104),(R (R Z3120 u92 92) u123 123),(R (R Z3120 u92 92) u123 123)⟩⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u79 79),Z4730,(R (R u71 (R Z333 u69 69) 71) u79 79),(R (R u71 (R Z333 u69 69) 71) u79 79)⟩,⟨(R u7 Z1141 7),Z5410,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2275,Z6160,Z2275,Z2275⟩,Z3388⟩,⟨⟨Z517,Z4882,Z517,Z517⟩,⟨Z1461,Z5564,Z1461,Z1461⟩,⟨Z2472,Z6460,Z2472,Z2472⟩,Z3710⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5052 u117 117),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u100 Z1754 100),Z5780,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2825,(R Z6866 u99 99),Z2825,Z2825⟩,Z3990⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4578,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z1002 84),Z5324,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u121 Z2125 121),(R Z6004 u99 99),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7624 u104 104),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z366 71),Z4779,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1177,Z5430,Z1177,Z1177⟩,⟨(R (R Z2316 u46 46) u61 61),Z6232,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3452⟩,⟨⟨(R u28 Z552 28),Z4901,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨Z1553,(R Z5582 u117 117),Z1553,Z1553⟩,⟨(R u57 Z2516 57),(R Z6528 u116 116),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3756⟩,⟨⟨(R u7 Z716 7),Z5211,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R (R u100 Z1870 100) u104 104) u116 116),(R Z5811 u117 117),(R (R (R u100 Z1870 100) u104 104) u116 116),(R (R (R u100 Z1870 100) u104 104) u116 116)⟩,⟨Z2869,Z7001,Z2869,Z2869⟩,Z4099⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4278,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z807 u79 79) u96 96),Z5270,(R (R Z807 u79 79) u96 96),(R (R Z807 u79 79) u96 96)⟩,⟨(R u54 Z1927 54),Z5838,(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R u57 Z2940 57),(R Z7164 u104 104),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z287,(R Z4658 u117 117),Z287,Z287⟩,⟨(R Z1070 u69 69),Z5376,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z2198,Z6066,Z2198,Z2198⟩,Z3317⟩,⟨⟨Z460,Z4806,Z460,Z460⟩,⟨(R (R Z1313 u30 30) u58 58),Z5498,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u126 Z2391 126),Z6328,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3593⟩,⟨⟨(R Z597 u92 92),Z4972,(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R u32 Z1614 32),Z5742,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2620,(R Z6656 u104 104),Z2620,Z2620⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4338,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z891 84),Z5292,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u7 Z1987 7),Z5861,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3021 57),Z7264,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z308 7),Z4698,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1108,Z5398,Z1108,Z1108⟩,⟨Z2248,Z6120,Z2248,Z2248⟩,Z3353⟩,⟨⟨Z485,Z4862,Z485,Z485⟩,⟨(R (R (R Z1391 u89 89) u92 92) u123 123),Z5545,(R (R (R Z1391 u89 89) u92 92) u123 123),(R (R (R Z1391 u89 89) u92 92) u123 123)⟩,⟨Z2435,Z6408,Z2435,Z2435⟩,Z3649⟩,⟨⟨Z644,(R Z5038 u117 117),Z644,Z644⟩,⟨(R Z1735 u36 36),Z5768,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2735,Z6733,Z2735,Z2735⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4514,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z917,(R Z5308 u117 117),Z917,Z917⟩,⟨(R Z2055 u36 36),Z5962,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7463 u104 104),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u7 Z337 7),Z4744,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1148 7),(R Z5414 u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u100 Z2279 100),Z6176,(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3422⟩,⟨⟨Z535,Z4887,Z535,Z535⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5568 u117 117),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z6476 u104 104),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3718⟩,⟨⟨Z680,Z5197,Z680,Z680⟩,⟨Z1758,(R Z5785 u117 117),Z1758,Z1758⟩,⟨Z2836,Z6901,Z2836,Z2836⟩,Z4022⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z4590,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5333,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z2151,Z6020,Z2151,Z2151⟩,⟨Z3245,Z7704,Z3245,Z3245⟩⟩,⟨⟨(R u1 Z392 1),Z4783,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u84 Z1209 84),(R Z5460 u117 117),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R Z2321 u61 61),Z6248,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3458⟩,⟨⟨(R u28 Z558 28),(R Z4933 u117 117),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u32 Z1563 32),Z5711,(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨(R u121 Z2535 121),Z6580,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3762⟩,⟨⟨(R u7 Z723 7),Z5221,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1885,Z5815,Z1885,Z1885⟩,⟨(R Z2875 u117 117),Z7031,(R Z2875 u117 117),(R Z2875 u117 117)⟩,Z4111⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4290,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u1 Z814 1),Z5275,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1955,(R Z5843 u117 117),Z1955,Z1955⟩,⟨(R u121 Z2950 121),Z7193,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z291,Z4670,Z291,Z291⟩,⟨(R (R Z1075 u69 69) u117 117),Z5381,(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,⟨Z2216,Z6080,Z2216,Z2216⟩,Z3321⟩,⟨⟨Z470,Z4810,Z470,Z470⟩,⟨(R (R Z1338 u89 89) u92 92),(R Z5503 u117 117),(R (R Z1338 u89 89) u92 92),(R (R Z1338 u89 89) u92 92)⟩,⟨Z2401,Z6340,Z2401,Z2401⟩,Z3610⟩,⟨⟨Z606,Z4978,Z606,Z606⟩,⟨(R u1 Z1663 1),Z5746,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R (R Z2660 u99 99) u116 116) u123 123),(R Z6676 u104 104),(R (R (R Z2660 u99 99) u116 116) u123 123),(R (R (R Z2660 u99 99) u116 116) u123 123)⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4354 u117 117),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z899,Z5296,Z899,Z899⟩,⟨(R u7 Z1995 7),(R Z5865 u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3031 57),Z7362,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4710 u117 117),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1126 u118 118),Z5402,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2255,Z6134,Z2255,Z2255⟩,Z3373⟩,⟨⟨Z489,Z4868,Z489,Z489⟩,⟨(R u28 Z1398 28),Z5551,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R Z2450 u79 79),Z6428,(R Z2450 u79 79),(R Z2450 u79 79)⟩,Z3665⟩,⟨⟨(R Z650 u69 69),(R Z5043 u117 117),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1743,Z5772,Z1743,Z1743⟩,⟨(R u62 (R u54 Z2780 54) 62),Z6760,(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩,Z3939⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4561,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z943,Z5313,Z943,Z943⟩,⟨(R u57 Z2095 57),Z5976,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3199 126),(R Z7480 u104 104),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u7 Z341 7),Z4768,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1163 71),Z5420,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u100 Z2283 100),Z6192,(R u100 Z2283 100),(R u100 Z2283 100)⟩,Z3428⟩,⟨⟨(R Z544 u79 79),Z4891,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R Z1498 u89 89),(R Z5573 u117 117),(R Z1498 u89 89),(R Z1498 u89 89)⟩,⟨(R Z2501 u104 104),Z6492,(R Z2501 u104 104),(R Z2501 u104 104)⟩,Z3735⟩,⟨⟨Z692,Z5201,Z692,Z692⟩,⟨(R Z1788 u36 36),Z5796,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2850,(R Z6925 u99 99),Z2850,Z2850⟩,Z4059⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),Z4603,(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨Z1023,Z5337,Z1023,Z1023⟩,⟨(R (R Z2161 u46 46) u58 58),Z6032,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R Z3258 u123 123),(R Z7792 u116 116),(R Z3258 u123 123),(R Z3258 u123 123)⟩⟩,⟨⟨(R u65 Z418 65),Z4790,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u84 Z1221 84),(R Z5469 u117 117),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2342,(R Z6268 u99 99),Z2342,Z2342⟩,Z3501⟩,⟨⟨(R u28 Z566 28),Z4945,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨Z1579,(R Z5721 u117 117),Z1579,Z1579⟩,⟨(R u121 Z2548 121),Z6592,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3789⟩,⟨⟨(R u32 Z770 32),(R Z5231 u117 117),(R u32 Z770 32),(R u32 Z770 32)⟩,⟨Z1897,Z5823,Z1897,Z1897⟩,⟨(R u54 Z2881 54),Z7059,(R u54 Z2881 54),(R u54 Z2881 54)⟩,Z4210⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4299 u117 117),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z847 65),(R Z5281 u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1973 u104 104) u118 118),(R Z5849 u117 117),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u121 Z2961 121),Z7201,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z295 u69 69),Z4682,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u54 Z1080 54),Z5385,(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨(R Z2238 u123 123),Z6092,(R Z2238 u123 123),(R Z2238 u123 123)⟩,Z3326⟩,⟨⟨Z477,Z4820,Z477,Z477⟩,⟨(R u28 Z1347 28),Z5507,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2413,Z6360,Z2413,Z2413⟩,Z3620⟩,⟨⟨Z620,(R Z5008 u117 117),Z620,Z620⟩,⟨(R u65 Z1695 65),Z5750,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2665 u99 99) u123 123),Z6690,(R (R Z2665 u99 99) u123 123),(R (R Z2665 u99 99) u123 123)⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4393,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z904 84),Z5300,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u71 Z2019 71),(R Z5869 u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u28 Z3091 28),Z7435,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4718 u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1132 7),Z5406,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2271,Z6148,Z2271,Z2271⟩,Z3382⟩,⟨⟨Z493,Z4874,Z493,Z493⟩,⟨(R u32 (R u28 Z1406 28) 32),Z5559,(R u32 (R u28 Z1406 28) 32),(R u32 (R u28 Z1406 28) 32)⟩,⟨Z2454,Z6440,Z2454,Z2454⟩,Z3691⟩,⟨⟨Z654,(R Z5047 u117 117),Z654,Z654⟩,⟨(R u100 Z1750 100),Z5776,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u62 (R u54 Z2787 54) 62),(R Z6786 u99 99),(R u62 (R u54 Z2787 54) 62),(R u62 (R u54 Z2787 54) 62)⟩,Z3974⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4567,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z952 84),Z5320,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u121 Z2117 121),Z5988,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3209 126),Z7487,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u71 Z361 71),Z4775,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1171 71),Z5426,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2287,(R Z6214 u104 104),Z2287,Z2287⟩,Z3445⟩,⟨⟨Z548,Z4895,Z548,Z548⟩,⟨(R u126 Z1536 126),(R Z5577 u117 117),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R Z2505 u104 104),Z6512,(R Z2505 u104 104),(R Z2505 u104 104)⟩,Z3741⟩,⟨⟨Z704,Z5205,Z704,Z704⟩,⟨(R (R (R u100 (R Z1865 u99 99) 100) u104 104) u116 116),Z5804,(R (R (R u100 (R Z1865 u99 99) 100) u104 104) u116 116),(R (R (R u100 (R Z1865 u99 99) 100) u104 104) u116 116)⟩,⟨Z2858,(R Z6930 u116 116),Z2858,Z2858⟩,Z4083⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4618,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1041,Z5367,Z1041,Z1041⟩,⟨Z2183,Z6042,Z2183,Z2183⟩,⟨(R Z3263 u123 123),(R (R Z7824 u99 99) u104 104),(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4795 u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1242 57),Z5483,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2347,(R Z6288 u116 116),Z2347,Z2347⟩,Z3519⟩,⟨⟨Z577,Z4952,Z577,Z577⟩,⟨Z1597,Z5731,Z1597,Z1597⟩,⟨(R u54 Z2579 54),(R Z6612 u104 104),(R u54 Z2579 54),(R u54 Z2579 54)⟩,Z3809⟩,⟨⟨(R u32 Z777 32),Z5260,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨Z1908,(R Z5828 u117 117),Z1908,Z1908⟩,⟨Z2888,Z7078,Z2888,Z2888⟩,Z4235⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4259,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z802,Z5265,Z802,Z802⟩,⟨(R (R Z1923 u69 69) u117 117),(R Z5834 u117 117),(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨(R (R (R Z2927 u104 104) u116 116) u118 118),Z7144,(R (R (R Z2927 u104 104) u116 116) u118 118),(R (R (R Z2927 u104 104) u116 116) u118 118)⟩⟩,⟨⟨Z270,Z4646,Z270,Z270⟩,⟨Z1051,Z5372,Z1051,Z1051⟩,⟨Z2189,Z6056,Z2189,Z2189⟩,⟨(R u126 Z3302 126),(R (R Z7846 u104 104) u116 116),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z453,Z4802,Z453,Z453⟩,⟨(R u28 Z1290 28),(R Z5495 u117 117),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R u126 Z2386 126),Z6308,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3566⟩,⟨⟨Z594,Z4965,Z594,Z594⟩,⟨(R Z1605 u79 79),(R Z5739 u117 117),(R Z1605 u79 79),(R Z1605 u79 79)⟩,⟨(R (R Z2612 u116 116) u118 118),(R Z6644 u99 99),(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,Z3835⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4311,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z882,(R Z5288 u117 117),Z882,Z882⟩,⟨(R u7 Z1981 7),(R Z5858 u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7261,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u7 Z304 7),Z4691,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1104,(R Z5393 u117 117),Z1104,Z1104⟩,⟨Z2243,Z6110,Z2243,Z2243⟩,Z3341⟩,⟨⟨Z482,Z4857,Z482,Z482⟩,⟨(R (R Z1388 u89 89) u92 92),Z5540,(R (R Z1388 u89 89) u92 92),(R (R Z1388 u89 89) u92 92)⟩,⟨Z2430,Z6392,Z2430,Z2430⟩,Z3644⟩,⟨⟨Z631,(R Z5032 u117 117),Z631,Z631⟩,⟨Z1729,Z5759,Z1729,Z1729⟩,⟨(R u54 Z2722 54),(R Z6712 u116 116),(R u54 Z2722 54),(R u54 Z2722 54)⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4414,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z909,Z5305,Z909,Z909⟩,⟨(R Z2052 u36 36),Z5956,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R (R (R Z3121 u92 92) u116 116) u123 123),Z7457,(R (R (R Z3121 u92 92) u116 116) u123 123),(R (R (R Z3121 u92 92) u116 116) u123 123)⟩⟩,⟨⟨Z334,Z4731,Z334,Z334⟩,⟨(R u7 Z1143 7),Z5411,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u100 Z2276 100),Z6166,(R u100 Z2276 100),(R u100 Z2276 100)⟩,Z3390⟩,⟨⟨Z519,Z4883,Z519,Z519⟩,⟨(R (R Z1469 u30 30) u61 61),Z5565,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6464,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3713⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5053 u117 117),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1755,Z5782,Z1755,Z1755⟩,⟨Z2826,Z6878,Z2826,Z2826⟩,Z4010⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4579,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u84 Z1008 84),Z5325,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u121 Z2126 121),Z6008,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7627,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4780 u117 117),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1182,Z5455,Z1182,Z1182⟩,⟨(R (R Z2318 u46 46) u61 61),Z6236,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3454⟩,⟨⟨(R u28 Z554 28),Z4903,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u32 Z1554 32),(R Z5583 u117 117),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u57 Z2518 57),Z6532,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3758⟩,⟨⟨(R u7 Z719 7),Z5216,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1871,(R Z5812 u117 117),Z1871,Z1871⟩,⟨(R Z2872 u117 117),Z7003,(R Z2872 u117 117),(R Z2872 u117 117)⟩,(R Z4106 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4282,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z808 u79 79) u96 96),Z5271,(R (R Z808 u79 79) u96 96),(R (R Z808 u79 79) u96 96)⟩,⟨Z1928,(R Z5839 u117 117),Z1928,Z1928⟩,⟨(R u57 Z2945 57),Z7167,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z288,(R Z4659 u117 117),Z288,Z288⟩,⟨(R (R Z1072 u69 69) u117 117),Z5377,(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨Z2207,Z6068,Z2207,Z2207⟩,Z3318⟩,⟨⟨Z461,Z4807,Z461,Z461⟩,⟨Z1331,(R Z5499 u117 117),Z1331,Z1331⟩,⟨(R u126 Z2393 126),(R Z6332 u104 104),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3594⟩,⟨⟨(R Z598 u92 92),Z4973,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R u32 (R u28 Z1623 28) 32),(R Z5743 u117 117),(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,⟨Z2623,Z6664,Z2623,Z2623⟩,Z3858⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4342,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z892 84),Z5293,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u7 Z1990 7),Z5862,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3022 57),Z7287,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z310 7),Z4699,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1110,(R Z5399 u117 117),Z1110,Z1110⟩,⟨Z2249,Z6124,Z2249,Z2249⟩,Z3355⟩,⟨⟨Z486,Z4863,Z486,Z486⟩,⟨(R (R Z1393 u89 89) u123 123),Z5546,(R (R Z1393 u89 89) u123 123),(R (R Z1393 u89 89) u123 123)⟩,⟨Z2439,Z6416,Z2439,Z2439⟩,Z3651⟩,⟨⟨(R (R Z646 u69 69) u79 79),Z5039,(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨(R u100 Z1739 100),Z5769,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R Z2745 u61 61),Z6744,(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z3899⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4535,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z938 u20 20),(R Z5309 u117 117),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2083,Z5964,Z2083,Z2083⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7464,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u7 Z338 7),Z4745,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1149 7),Z5415,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2280,Z6180,Z2280,Z2280⟩,Z3424⟩,⟨⟨(R Z540 u79 79),Z4888,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1487,Z5569,Z1487,Z1487⟩,⟨Z2484,Z6480,Z2484,Z2484⟩,Z3719⟩,⟨⟨Z683,Z5198,Z683,Z683⟩,⟨Z1763,Z5786,Z1763,Z1763⟩,⟨Z2839,Z6917,Z2839,Z2839⟩,Z4042⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4594,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R (R (R u84 Z1020 84) u92 92) u116 116),Z5334,(R (R (R u84 Z1020 84) u92 92) u116 116),(R (R (R u84 Z1020 84) u92 92) u116 116)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z6024 u116 116),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3246,(R Z7774 u116 116),Z3246,Z3246⟩⟩,⟨⟨(R u1 Z398 1),Z4784,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1212,Z5462,Z1212,Z1212⟩,⟨Z2326,Z6252,Z2326,Z2326⟩,Z3488⟩,⟨⟨(R u28 Z560 28),Z4936,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨Z1566,(R Z5713 u117 117),Z1566,Z1566⟩,⟨(R u121 Z2541 121),(R Z6582 u104 104),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3763⟩,⟨⟨(R u7 Z725 7),Z5224,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1888,Z5818,Z1888,Z1888⟩,⟨(R Z2877 u117 117),Z7038,(R Z2877 u117 117),(R Z2877 u117 117)⟩,Z4114⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4291,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z823 1),Z5277,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1957,Z5846,Z1957,Z1957⟩,⟨(R u121 Z2952 121),(R Z7195 u99 99),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z292,Z4675,Z292,Z292⟩,⟨Z1076,Z5382,Z1076,Z1076⟩,⟨Z2222,(R Z6082 u104 104),Z2222,Z2222⟩,Z3322⟩,⟨⟨Z472,Z4811,Z472,Z472⟩,⟨(R Z1340 u92 92),(R Z5504 u117 117),(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨Z2402,Z6348,Z2402,Z2402⟩,Z3613⟩,⟨⟨Z609,Z5005,Z609,Z609⟩,⟨(R u1 Z1672 1),(R Z5747 u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2661 u116 116) u123 123),(R Z6680 u104 104),(R (R Z2661 u116 116) u123 123),(R (R Z2661 u116 116) u123 123)⟩,Z3863⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4362,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z901 84),Z5297,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u7 Z1996 7),Z5866,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3032 57),Z7366,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4711 u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1127 u118 118),Z5403,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2258,Z6136,Z2258,Z2258⟩,Z3375⟩,⟨⟨Z490,Z4869,Z490,Z490⟩,⟨(R u32 (R u28 Z1400 28) 32),Z5553,(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,⟨(R Z2451 u79 79),(R Z6430 u104 104),(R Z2451 u79 79),(R Z2451 u79 79)⟩,Z3666⟩,⟨⟨(R (R Z651 u69 69) u79 79),Z5044,(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨Z1744,Z5773,Z1744,Z1744⟩,⟨(R u62 (R u54 Z2781 54) 62),Z6761,(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩,Z3947⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4562,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z945 84),Z5316,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u57 Z2099 57),Z5978,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u126 Z3200 126),Z7483,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u7 Z342 7),Z4769,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1165 71),Z5422,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2284,Z6200,Z2284,Z2284⟩,Z3430⟩,⟨⟨(R Z545 u79 79),Z4892,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R Z1499 u89 89),Z5574,(R Z1499 u89 89),(R Z1499 u89 89)⟩,⟨(R Z2502 u104 104),Z6500,(R Z2502 u104 104),(R Z2502 u104 104)⟩,Z3737⟩,⟨⟨Z701,Z5202,Z701,Z701⟩,⟨(R Z1790 u36 36),Z5800,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2851,(R Z6927 u104 104),Z2851,Z2851⟩,Z4062⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4606 u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1025,Z5363,Z1025,Z1025⟩,⟨(R (R Z2162 u46 46) u58 58),Z6034,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R Z3259 u123 123),Z7795,(R Z3259 u123 123),(R Z3259 u123 123)⟩⟩,⟨⟨(R u65 Z422 65),Z4792,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1224,Z5473,Z1224,Z1224⟩,⟨Z2344,Z6272,Z2344,Z2344⟩,Z3503⟩,⟨⟨Z573,Z4946,Z573,Z573⟩,⟨Z1590,Z5725,Z1590,Z1590⟩,⟨(R Z2556 u117 117),(R Z6596 u116 116),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3805⟩,⟨⟨Z771,Z5234,Z771,Z771⟩,⟨Z1898,(R Z5824 u117 117),Z1898,Z1898⟩,⟨(R u54 Z2882 54),Z7071,(R u54 Z2882 54),(R u54 Z2882 54)⟩,Z4221⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4302,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z849 65),Z5282,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1974 u104 104) u118 118),Z5851,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R (R u121 (R Z2964 u89 89) 121) u123 123),(R Z7220 u99 99),(R (R u121 (R Z2964 u89 89) 121) u123 123),(R (R u121 (R Z2964 u89 89) 121) u123 123)⟩⟩,⟨⟨(R Z296 u69 69),Z4683,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1082,(R Z5386 u117 117),Z1082,Z1082⟩,⟨(R (R Z2239 u99 99) u123 123),Z6100,(R (R Z2239 u99 99) u123 123),(R (R Z2239 u99 99) u123 123)⟩,Z3328⟩,⟨⟨Z478,Z4825,Z478,Z478⟩,⟨(R u28 Z1349 28),Z5508,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2423,Z6368,Z2423,Z2423⟩,Z3632⟩,⟨⟨Z621,Z5010,Z621,Z621⟩,⟨(R u65 Z1703 65),Z5752,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2667,Z6692,Z2667,Z2667⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4399,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z905 84),Z5301,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u71 Z2023 71),(R Z5870 u117 117),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z3092 u58 58) u64 64),Z7440,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4719 u117 117),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1135 7),Z5407,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2272,(R Z6150 u104 104),Z2272,Z2272⟩,Z3384⟩,⟨⟨Z503,Z4875,Z503,Z503⟩,⟨(R u32 (R u28 Z1407 28) 32),Z5561,(R u32 (R u28 Z1407 28) 32),(R u32 (R u28 Z1407 28) 32)⟩,⟨Z2459,(R Z6444 u116 116),Z2459,Z2459⟩,Z3696⟩,⟨⟨Z657,Z5048,Z657,Z657⟩,⟨(R u100 Z1751 100),Z5777,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u62 (R u54 Z2789 54) 62),Z6790,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩,Z3985⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4570,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z969,Z5321,Z969,Z969⟩,⟨(R u121 Z2119 121),Z5994,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 (R Z3210 u118 118) 126),(R Z7537 u116 116),(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩⟩,⟨⟨(R u71 Z362 71),Z4776,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1172 71),(R Z5427 u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u100 Z2288 100),(R Z6216 u104 104),(R u100 Z2288 100),(R u100 Z2288 100)⟩,Z3446⟩,⟨⟨(R u28 Z549 28),(R Z4898 u117 117),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u126 Z1544 126),Z5578,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R Z2506 u104 104),(R Z6516 u104 104),(R Z2506 u104 104),(R Z2506 u104 104)⟩,Z3750⟩,⟨⟨(R u7 Z707 7),Z5206,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R u100 (R Z1866 u99 99) 100) u104 104),Z5805,(R (R u100 (R Z1866 u99 99) 100) u104 104),(R (R u100 (R Z1866 u99 99) 100) u104 104)⟩,⟨Z2859,Z6931,Z2859,Z2859⟩,Z4086⟩⟩,⟨⟨⟨Z247,Z4630,Z247,Z247⟩,⟨Z1044,Z5368,Z1044,Z1044⟩,⟨Z2185,Z6044,Z2185,Z2185⟩,⟨(R u126 Z3291 126),(R Z7827 u99 99),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R Z436 u89 89),Z4796,(R Z436 u89 89),(R Z436 u89 89)⟩,⟨(R u57 Z1248 57),(R Z5484 u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u126 Z2377 126),Z6292,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3545⟩,⟨⟨Z579,Z4955,Z579,Z579⟩,⟨(R (R Z1600 u79 79) u96 96),Z5732,(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨(R Z2584 u58 58),Z6620,(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3823⟩,⟨⟨(R u32 Z778 32),Z5261,(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R Z1918 u117 117),Z5829,(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨Z2897,Z7079,Z2897,Z2897⟩,Z4242⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32673 ok32673)
