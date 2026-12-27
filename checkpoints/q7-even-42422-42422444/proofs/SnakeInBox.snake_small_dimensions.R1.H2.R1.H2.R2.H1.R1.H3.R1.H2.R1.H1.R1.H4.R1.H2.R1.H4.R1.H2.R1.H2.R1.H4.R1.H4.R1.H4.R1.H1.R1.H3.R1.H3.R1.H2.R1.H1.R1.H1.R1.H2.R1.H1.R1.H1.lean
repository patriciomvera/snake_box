import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s42000 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3342663) (lf 882780298453483528) (lf 90117)) (node (lf 55528894341157) (lf 1117024658043895920) (lf 55528894341157) (lf 55528894341157)) (node (lf 1646665) (lf 8265096207105371308084) (lf 1646665) (lf 1646665)) (node (lf 131407143526567) (lf 1103475376321282056) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 614411) (lf 3391859) (lf 6789167508031340363788) (lf 614411)) (node (lf 8707709976289488486564) (lf 8043744272225569259548) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6375989319) (lf 1080963974583681078) (lf 6375989319) (lf 6375989319)) (node (lf 7584161841) (lf 137998642249748) (lf 7584161841) (lf 7584161841))) (node (node (lf 14161191059) (lf 16107044875) (lf 747682203089240090) (lf 14161191059)) (node (lf 105015777091751) (lf 126456320278586) (lf 105015777091751) (lf 105015777091751)) (node (lf 135804653068439) (lf 1117002667207360584) (lf 135804653068439) (lf 135804653068439)) (node (lf 2056411) (lf 134701181108260) (lf 2056411) (lf 2056411))) (node (node (lf 50029725442067) (lf 1080973869248479243) (lf 7231952430489609371686) (lf 50029725442067)) (node (lf 1432213954964701238) (lf 8264961094718503436332) (lf 1432213954964701238) (lf 1432213954964701238)) (node (lf 12913288357932668993614) (lf 1117010363385987158) (lf 12913288357932668993614) (lf 12913288357932668993614)) (node (lf 3375389) (lf 138004682096710) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1138823) (lf 3391829) (lf 666609712812425228) (lf 1138823)) (node (lf 30239724199971) (lf 117658213859356) (lf 30239724199971) (lf 30239724199971)) (node (lf 7047159881) (lf 9150593965840568942644) (lf 7047159881) (lf 7047159881)) (node (lf 66527500738633) (lf 137997836943368) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 112710479126669) (lf 3441023) (lf 1071933684510949388) (lf 112710479126669)) (node (lf 1369121227842879504) (lf 1035913683316555804) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 12396716473472877428752) (lf 8855419042361449857082) (lf 12396716473472877428752) (lf 12396716473472877428752)) (node (lf 2056437) (lf 1130534358420930582) (lf 2056437) (lf 2056437))) (node (node (lf 12147925139) (lf 94565113888779) (lf 6494019610548032061466) (lf 12147925139)) (node (lf 9076653868811560468630) (lf 125358016593996) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526426865737) (lf 8486529206778466173004) (lf 66526426865737) (lf 66526426865737)) (node (lf 991345) (lf 1130504672948715562) (lf 991345) (lf 991345))) (node (node (lf 8043618171440365453450) (lf 1080980466318344203) (lf 999890383721447462) (lf 8043618171440365453450)) (node (lf 12617973936) (lf 8265096202707324796972) (lf 12617973936) (lf 12617973936)) (node (lf 6510338137) (lf 119855224012890) (lf 6510338137) (lf 6510338137)) (node (lf 3309867) (lf 5460866824533992112136) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1409392645) (lf 3473755) (lf 6051207673089068548108) (lf 1409392645)) (node (lf 58827831894059) (lf 7822230220953321111580) (lf 58827831894059) (lf 58827831894059)) (node (lf 99740291233317385788735498) (lf 9150422830154240180278) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15906676909) (lf 1130504670935449612) (lf 15906676909) (lf 15906676909))) (node (node (lf 1187979) (lf 963856087935844363) (lf 81368558338068) (lf 1187979)) (node (lf 12282405043) (lf 11543593004) (lf 12282405043) (lf 12282405043)) (node (lf 14698569875) (lf 7896161336625625464904) (lf 14698569875) (lf 14698569875)) (node (lf 2007269) (lf 1130534358689366042) (lf 2007269) (lf 2007269))) (node (node (lf 47832446984211) (lf 98965107228724) (lf 972862188887408666) (lf 47832446984211)) (node (lf 2039993) (lf 14630600794) (lf 2039993) (lf 2039993)) (node (lf 15101272277) (lf 8855419056655101018196) (lf 15101272277) (lf 15101272277)) (node (lf 3178761) (lf 1103500667773452336) (lf 3178761) (lf 3178761))) (node (node (lf 103364630364300) (lf 1035947770123173978) (lf 8191210153817619808312) (lf 103364630364300)) (node (lf 55531042086981) (lf 1008900882987483180) (lf 55531042086981) (lf 55531042086981)) (node (lf 6778806339) (lf 9150666047623862812768) (lf 6778806339) (lf 6778806339)) (node (lf 3506485) (lf 675614713043927048) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1122439) (lf 3408231) (lf 855760899175350284) (lf 1122439)) (node (lf 1351106279510458404) (lf 8486403079600620503068) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 112713566560397) (lf 963870384271835190) (lf 112713566560397) (lf 112713566560397)) (node (lf 110621361578709332567834702) (lf 1103472078591655956) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 3288473609) (lf 13422911560) (lf 82470351667222) (lf 3288473609)) (node (lf 101716973625493) (lf 102266795671606) (lf 101716973625493) (lf 101716973625493)) (node (lf 1098997070629994644) (lf 1008916274808094792) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 16577781975) (lf 138003608223776) (lf 16577781975) (lf 16577781975))) (node (node (lf 14563860629) (lf 1008908577555300363) (lf 765702103586127908) (lf 14563860629)) (node (lf 9224227823600260169882) (lf 15436071014) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 122610245001371) (lf 9150666041026793046100) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293455) (lf 1130525565012131902) (lf 3293455) (lf 3293455))) (node (node (lf 1335331) (lf 1117015861950873696) (lf 999906875724578884) (lf 1335331)) (node (lf 125907840311429) (lf 8264979113515059462196) (lf 125907840311429) (lf 125907840311429)) (node (lf 125909316706469) (lf 131949851967594) (lf 125909316706469) (lf 125909316706469)) (node (lf 3162431) (lf 6789149491433807593480) (lf 3162431) (lf 3162431))))) (node (node (node (node (lf 155659) (lf 3375437) (lf 972852292208869384) (lf 155659)) (node (lf 125906229436579) (lf 131949851967499) (lf 125906229436579) (lf 125906229436579)) (node (lf 40136939708425) (lf 954862085505450036) (lf 40136939708425) (lf 40136939708425)) (node (lf 130857387704486) (lf 1130504670667014152) (lf 130857387704486) (lf 130857387704486))) (node (node (lf 1663115) (lf 3539315) (lf 792710507210866700) (lf 1663115)) (node (lf 8707709976289488437388) (lf 8486484144393913319452) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16040714443) (lf 918836585679126586) (lf 16040714443) (lf 16040714443)) (node (lf 132507124990128) (lf 1130493676490096662) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 12013756563) (lf 16644137080) (lf 882790193923620890) (lf 12013756563)) (node (lf 105015642841255) (lf 112163608428616) (lf 105015642841255) (lf 105015642841255)) (node (lf 1108004270019068054) (lf 8412679180088710447180) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 2007277) (lf 1103483074916057126) (lf 2007277) (lf 2007277))) (node (node (lf 10404368996933625331722) (lf 109960491941960) (lf 8191183122324250886182) (lf 10404368996933625331722)) (node (lf 12819325111) (lf 837764095804915756) (lf 12819325111) (lf 12819325111)) (node (lf 123710025195679) (lf 8412724223781565628506) (lf 123710025195679) (lf 123710025195679)) (node (lf 3211553) (lf 138002266128458) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1204363) (lf 3539285) (lf 6493920523659648335884) (lf 1204363)) (node (lf 1324114369164197927) (lf 126454307012636) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 14497161412) (lf 1026919679543509044) (lf 14497161412) (lf 14497161412)) (node (lf 13282196226605860044872) (lf 1103464381473275916) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 112711552835717) (lf 123154362793995) (lf 6272586620770541846548) (lf 112711552835717)) (node (lf 1369155862660481040) (lf 85770363551772) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 6107603027) (lf 1035930175990972474) (lf 6107603027) (lf 6107603027)) (node (lf 2056439) (lf 1130494776270176282) (lf 2056439) (lf 2056439))) (node (node (lf 117110136283283) (lf 94566456066059) (lf 765696603746287642) (lf 117110136283283)) (node (lf 1405189058262908980) (lf 123159530176596) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 123709622509781) (lf 9150621000632472748108) (lf 123709622509781) (lf 123709622509781)) (node (lf 3162371) (lf 134701583482922) (lf 3162371) (lf 3162371))) (node (node (lf 18143888236557) (lf 981902375571374166) (lf 828755796904312874) (lf 18143888236557)) (node (lf 5033746499) (lf 8265105209906579554348) (lf 5033746499) (lf 5033746499)) (node (lf 6510338081) (lf 8486529217773582450784) (lf 6510338081) (lf 6510338081)) (node (lf 3506477) (lf 6124949611188743929864) (lf 3506477) (lf 3506477)))) (node (node (node (lf 4630814725) (lf 3211615) (lf 6125012663782550487052) (lf 4630814725)) (node (lf 90068884532267570048622602) (lf 810733703289798684) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 8043708269824413548682) (lf 8265060179407863906358) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 62129856929895) (lf 137998105100300) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1302667) (lf 1116978478555529244) (lf 738671707447132180) (lf 1302667)) (node (lf 12550856883) (lf 100067638165556) (lf 12550856883) (lf 12550856883)) (node (lf 48933972254741) (lf 9150539933640156676168) (lf 48933972254741) (lf 48933972254741)) (node (lf 8121147495) (lf 137999849668640) (lf 8121147495) (lf 8121147495))) (node (node (lf 152837888065559) (lf 981884783653765174) (lf 999900278654697504) (lf 152837888065559)) (node (lf 1414164371814629418) (lf 125359358771296) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 136904298930377) (lf 1008922871877861460) (lf 136904298930377) (lf 136904298930377)) (node (lf 3293449) (lf 1130534360165761072) (lf 3293449) (lf 3293449))) (node (node (lf 12819095707) (lf 1080983764853276683) (lf 999900278654812216) (lf 12819095707)) (node (lf 112713432342723) (lf 9150620983040286703660) (lf 112713432342723) (lf 112713432342723)) (node (lf 15504023779) (lf 1080989262411546724) (lf 15504023779) (lf 15504023779)) (node (lf 3178809) (lf 693629111553441800) (lf 3178809) (lf 3178809)))) (node (node (node (lf 145136608681988) (lf 3342697) (lf 1071933684510359564) (lf 145136608681988)) (node (lf 97318390292645) (lf 7896125283639350624284) (lf 97318390292645) (lf 97318390292645)) (node (lf 112713499443340) (lf 8412724203990356328502) (lf 112713499443340) (lf 112713499443340)) (node (lf 131957436235982) (lf 1130496974890811412) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 401425) (lf 14228217940) (lf 792716004769005590) (lf 401425)) (node (lf 9002857884217955877012) (lf 119858981978166) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 48934106488855) (lf 1026930673317609544) (lf 48934106488855) (lf 48934106488855)) (node (lf 2039929) (lf 1130494776941264932) (lf 2039929) (lf 2039929))) (node (node (lf 12416360585) (lf 102263910383674) (lf 8191237164420267802660) (lf 12416360585)) (node (lf 12685107357) (lf 136355548954736) (lf 12685107357) (lf 12685107357)) (node (lf 1126021967331803290) (lf 8412697199984778100822) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3227925) (lf 138001863196740) (lf 3227925) (lf 3227925))) (node (node (lf 6644097059) (lf 123153758814219) (lf 111057654333510) (lf 6644097059)) (node (lf 8412634141899923931268) (lf 8265042163909842763828) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1099004218327990436) (lf 1130480481410842632) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3309887) (lf 765686708141637640) (lf 3309887) (lf 3309887))))) (node (node (node (node (lf 548883) (lf 3539277) (lf 909801898499457032) (lf 548883)) (node (lf 125906229436549) (lf 136348771008632) (lf 125906229436549) (lf 125906229436549)) (node (lf 57730333745223) (lf 8265123228703135580212) (lf 57730333745223) (lf 57730333745223)) (node (lf 62129454243941) (lf 1130511267736879112) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 42334217805837) (lf 3449251) (lf 7969876222341210996748) (lf 42334217805837)) (node (lf 7449485359) (lf 8486511165991677591580) (lf 7449485359) (lf 7449485359)) (node (lf 7583948873) (lf 954865384040333370) (lf 7583948873) (lf 7583948873)) (node (lf 974947) (lf 1130507970141470742) (lf 974947) (lf 974947))) (node (node (lf 46732801122323) (lf 819749699509993516) (lf 6272631660065350516762) (lf 46732801122323)) (node (lf 135802505322663) (lf 125357748158536) (lf 135802505322663) (lf 135802505322663)) (node (lf 53332287348821) (lf 9150566957436944203852) (lf 53332287348821) (lf 53332287348821)) (node (lf 8523735135) (lf 137999849930790) (lf 8523735135) (lf 8523735135))) (node (node (lf 120407194837147) (lf 1080976069815566412) (lf 855775195645329446) (lf 120407194837147)) (node (lf 105015844192414) (lf 8486403088396713525292) (lf 105015844192414) (lf 105015844192414)) (node (lf 1008928926708973774) (lf 9150593986731289870426) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3326241) (lf 134704670769240) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1597587) (lf 3490135) (lf 666609715362562060) (lf 1597587)) (node (lf 126455045701766) (lf 8043555121041219354652) (lf 126455045701766) (lf 126455045701766)) (node (lf 1663051) (lf 98964503085108) (lf 1663051) (lf 1663051)) (node (lf 1630363545429098538) (lf 134699569905676) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 7527046280383705464964) (lf 774704907143184412) (lf 693635711173345300) (lf 7527046280383705464964)) (node (lf 16174686353) (lf 98967589650476) (lf 16174686353) (lf 16174686353)) (node (lf 14430150867) (lf 102263037968442) (lf 14430150867) (lf 14430150867)) (node (lf 2056419) (lf 1130507970409906202) (lf 2056419) (lf 2056419))) (node (node (lf 12147925125) (lf 954862086109429812) (lf 765696606027989018) (lf 12147925125)) (node (lf 12416639157) (lf 136353669906516) (lf 12416639157) (lf 12416639157)) (node (lf 123709622509769) (lf 9150666036628746534988) (lf 123709622509769) (lf 123709622509769)) (node (lf 3227907) (lf 1130522265135022122) (lf 3227907) (lf 3227907))) (node (node (lf 1279038238836817932) (lf 117654858416139) (lf 909820590197129258) (lf 1279038238836817932)) (node (lf 14161633475) (lf 8265123224305089069100) (lf 14161633475) (lf 14161633475)) (node (lf 15101313240) (lf 1026943868799320160) (lf 15101313240) (lf 15101313240)) (node (lf 3244337) (lf 8190984947447971807240) (lf 3244337) (lf 3244337)))) (node (node (node (lf 13221568645) (lf 3342687) (lf 7010456379322219577356) (lf 13221568645)) (node (lf 102266125508746) (lf 819740902544556060) (lf 102266125508746) (lf 102266125508746)) (node (lf 981897982089117834) (lf 9150503894947532996662) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 62129856897103) (lf 1130525561656688652) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 1695903) (lf 11543085067) (lf 828743702276407316) (lf 1695903)) (node (lf 12550824083) (lf 119858847760436) (lf 12550824083) (lf 12550824083)) (node (lf 1531272257522401300) (lf 8855401035659521736776) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 8523800663) (lf 134702925594656) (lf 8523800663) (lf 8523800663))) (node (node (lf 12282224791) (lf 1116992772475125814) (lf 122052099489824) (lf 12282224791)) (node (lf 105015911276715) (lf 136354475212896) (lf 105015911276715) (lf 105015911276715)) (node (lf 9150593986187843240136) (lf 9150611997831264501844) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 3244301) (lf 1130525564609478712) (lf 3244301) (lf 3244301))) (node (node (lf 14966841503) (lf 119855223881739) (lf 972878681561825336) (lf 14966841503)) (node (lf 125908377182403) (lf 1080958477025542188) (lf 125908377182403) (lf 125908377182403)) (node (lf 15504007331) (lf 1080989263351119972) (lf 15504007331) (lf 15504007331)) (node (lf 3309881) (lf 693629116385280008) (lf 3309881) (lf 3309881)))) (node (node (node (lf 145140366835721) (lf 3457387) (lf 738667309400621068) (lf 145140366835721)) (node (lf 130303739125901) (lf 8486421093999130017820) (lf 130303739125901) (lf 130303739125901)) (node (lf 1695823) (lf 1026920779055136822) (lf 1695823) (lf 1695823)) (node (lf 1974385) (lf 1130507970007253012) (lf 1974385) (lf 1974385))) (node (node (lf 96766755176584) (lf 15033491552) (lf 855766399552307222) (lf 96766755176584)) (node (lf 34638441930775) (lf 12214681654) (lf 34638441930775) (lf 34638441930775)) (node (lf 52232641372183) (lf 8855473093253559795784) (lf 52232641372183) (lf 52232641372183)) (node (lf 8120901689) (lf 1130507971080994852) (lf 8120901689) (lf 8120901689))) (node (node (lf 101165137297544) (lf 102263910547514) (lf 8191264186018032074788) (lf 101165137297544)) (node (lf 12685058221) (lf 7527082324569524437036) (lf 12685058221) (lf 12685058221)) (node (lf 53332690034775) (lf 981902374967394390) (lf 53332690034775) (lf 53332690034775)) (node (lf 3227927) (lf 1103512763743715396) (lf 3227927) (lf 3227927))) (node (node (lf 15235063971) (lf 125352782102539) (lf 122052770775110) (lf 15235063971)) (node (lf 47833655337027) (lf 900818889976905780) (lf 47833655337027) (lf 47833655337027)) (node (lf 57731273482311) (lf 1130485978969063432) (lf 57731273482311) (lf 57731273482311)) (node (lf 3195205) (lf 7453277314084833198088) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1138821) (lf 3260753) (lf 999873891047030792) (lf 1138821)) (node (lf 1026919682161262724) (lf 102265050841116) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 7047028805) (lf 8412724202890844700724) (lf 7047028805) (lf 7047028805)) (node (lf 62129454243913) (lf 1130522262853320712) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 81000834017453136398098442) (lf 3187075) (lf 999876089399001100) (lf 81000834017453136398098442)) (node (lf 4228243495) (lf 1008892086894460956) (lf 4228243495) (lf 4228243495)) (node (lf 7584096329) (lf 963872583295090746) (lf 7584096329) (lf 7584096329)) (node (lf 811059) (lf 1130522263792844822) (lf 811059) (lf 811059))) (node (node (lf 10182836931262867980292) (lf 918828887084204043) (lf 6789149501329412243482) (lf 10182836931262867980292)) (node (lf 9076653869361651925158) (lf 136352864600136) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 66526963769431) (lf 1008918473831350348) (lf 66526963769431) (lf 66526963769431)) (node (lf 14093884494345342271550) (lf 1130525563401519142) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 120409073868947) (lf 112159515197516) (lf 91266445000742) (lf 120409073868947)) (node (lf 12685090993) (lf 8412634126500250615852) (lf 12685090993) (lf 12685090993)) (node (lf 1008928926440472734) (lf 8855473103149164445786) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3260711) (lf 134705073422430) (lf 3260711) (lf 3260711)))) (node (node (node (lf 872488965) (lf 3342681) (lf 666609717644263436) (lf 872488965)) (node (lf 1400875) (lf 774704906270769180) (lf 1400875) (lf 1400875)) (node (lf 58829979607107) (lf 7527109351664846848054) (lf 58829979607107) (lf 58829979607107)) (node (lf 16175177957) (lf 1103473177566429196) (lf 16175177957) (lf 16175177957))) (node (node (lf 647185) (lf 900805696709787676) (lf 765693303332274196) (lf 647185)) (node (lf 3959857203) (lf 117659287601196) (lf 3959857203) (lf 3959857203)) (node (lf 14698602707) (lf 8265060189303468556360) (lf 14698602707) (lf 14698602707)) (node (lf 1859763) (lf 1130522264061280282) (lf 1859763) (lf 1859763))) (node (node (lf 117108525670533) (lf 1026919680147488820) (lf 882790194058133530) (lf 117108525670533)) (node (lf 16711622839) (lf 125358687682646) (lf 16711622839) (lf 16711622839)) (node (lf 14564384969) (lf 963886875604074580) (lf 14564384969) (lf 14564384969)) (node (lf 3326211) (lf 1130507971886301232) (lf 3326211) (lf 3326211))) (node (node (lf 103914386186381) (lf 117656804900950) (lf 882802290967740464) (lf 103914386186381)) (node (lf 46734143692867) (lf 8412724198492798189612) (lf 46734143692867) (lf 46734143692867)) (node (lf 1843416) (lf 1035951068054077536) (lf 1843416) (lf 1843416)) (node (lf 3375413) (lf 6789068426640514777096) (lf 3375413) (lf 3375413)))) (node (node (node (lf 11074183301) (lf 3424613) (lf 738667307118886924) (lf 11074183301)) (node (lf 26941055131685) (lf 837755301054070812) (lf 26941055131685) (lf 26941055131685)) (node (lf 42336231399437) (lf 954863185017077814) (lf 42336231399437) (lf 42336231399437)) (node (lf 61030076833871) (lf 1103466581033435156) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 2214731789) (lf 12214255627) (lf 1071938082557460500) (lf 2214731789)) (node (lf 1387137825643986964) (lf 12080463924) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1098997070630109380) (lf 9150566955237920948296) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 7986667575) (lf 138002265882656) (lf 7986667575) (lf 7986667575))) (node (node (lf 118209782145171) (lf 900822189384204346) (lf 6789149506826970382372) (lf 118209782145171)) (node (lf 9224227824150620029098) (lf 136354743648356) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1558297154224275482) (lf 1035944470984310868) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3162383) (lf 138001460543550) (lf 3162383) (lf 3162383))) (node (node (lf 158336117121052) (lf 123152416636939) (lf 1071957873766760504) (lf 158336117121052)) (node (lf 125908377215173) (lf 8412535051706494795828) (lf 125908377215173) (lf 125908377215173)) (node (lf 1603338648727339076) (lf 9150666050922397696102) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3440955) (lf 74771488571400) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1138699) (lf 3285391) (lf 8781388846397831544844) (lf 1138699)) (node (lf 130304007577741) (lf 8265096193911231774748) (lf 130304007577741) (lf 130304007577741)) (node (lf 909391) (lf 1080963973644107830) (lf 909391) (lf 909391)) (node (lf 7584210993) (lf 1103500665894404116) (lf 7584210993) (lf 7584210993))) (node (node (lf 1812127763) (lf 15436144742) (lf 82470351978518) (lf 1812127763)) (node (lf 65424633159703) (lf 109963645616186) (lf 65424633159703) (lf 65424633159703)) (node (lf 122610110882003) (lf 1117002666804592712) (lf 122610110882003) (lf 122610110882003)) (node (lf 136905708437688) (lf 1130514568150859812) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 118759605059720) (lf 1008916276754251848) (lf 7969759143044550311974) (lf 118759605059720)) (node (lf 34638576148527) (lf 8486313016404165951532) (lf 34638576148527) (lf 34638576148527)) (node (lf 69825364451415) (lf 8855446079352376918102) (lf 69825364451415) (lf 69825364451415)) (node (lf 3162395) (lf 138003205521478) (lf 3162395) (lf 3162395))) (node (node (lf 12013887651) (lf 131950724382826) (lf 999910174930747466) (lf 12013887651)) (node (lf 12027736546106405347394) (lf 8486421107193269551156) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 56631493189671) (lf 1103472077786349576) (lf 56631493189671) (lf 56631493189671)) (node (lf 3211591) (lf 7453313342881852227592) (lf 3211591) (lf 3211591)))))) (node (node (node (node (node (lf 155653) (lf 3162443) (lf 7969876220142187741192) (lf 155653)) (node (lf 10773348927598900822020) (lf 1117024657037197323) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 4899528773) (lf 8412670159695316156468) (lf 4899528773) (lf 4899528773)) (node (lf 135805726941351) (lf 1130496974085505032) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1155211) (lf 3424627) (lf 7010528436916257636364) (lf 1155211)) (node (lf 8707655931444491223180) (lf 8265105201110486532124) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 7449731143) (lf 8043681238323460374586) (lf 7449731143) (lf 7449731143)) (node (lf 925745) (lf 1130534358286712852) (lf 925745) (lf 925745))) (node (node (lf 10403111059) (lf 16107266160) (lf 765696601867157530) (lf 10403111059)) (node (lf 105015777091735) (lf 12483117114) (lf 105015777091735) (lf 105015777091735)) (node (lf 1108007568621101266) (lf 8265096220299510841420) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 2056379) (lf 1130534359360454692) (lf 2056379) (lf 2056379))) (node (node (lf 50031738724379) (lf 1117002667811340360) (lf 828753595599355942) (lf 50031738724379)) (node (lf 1432213954964701230) (lf 9150404810258172526636) (lf 1432213954964701230) (lf 1432213954964701230)) (node (lf 12913288357382577635406) (lf 9150666042126304673878) (lf 12913288357382577635406) (lf 12913288357382577635406)) (node (lf 3490077) (lf 1130522267282505802) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1204359) (lf 3424597) (lf 6051198665889813790732) (lf 1204359)) (node (lf 1324087980348203042) (lf 119857237147676) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 5973286921) (lf 1008905281033994292) (lf 5973286921) (lf 5973286921)) (node (lf 66528037642313) (lf 1130534357481406472) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 112711552868493) (lf 3178881) (lf 675621312663830548) (lf 112711552868493)) (node (lf 11216124826914795126800) (lf 8855473069064303984668) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 12396716473472877395984) (lf 981886981804605498) (lf 12396716473472877395984) (lf 12396716473472877395984)) (node (lf 2007267) (lf 134700509429786) (lf 2007267) (lf 2007267))) (node (node (lf 14295408787) (lf 94567328989228) (lf 6789167515727921758234) (lf 14295408787)) (node (lf 1515577) (lf 136353133035596) (lf 1515577) (lf 1515577)) (node (lf 66526963769417) (lf 1026932872340865100) (lf 66526963769417) (lf 66526963769417)) (node (lf 991329) (lf 1130507971483648042) (lf 991329) (lf 991329))) (node (node (lf 8043618172539877081226) (lf 1117009264881107028) (lf 1071947978162110502) (lf 8043618172539877081226)) (node (lf 1597507) (lf 9150539918246993887276) (lf 1597507) (lf 1597507)) (node (lf 53332690018337) (lf 9150666044325327929434) (lf 53332690018337) (lf 53332690018337)) (node (lf 3375405) (lf 5534653800828964536328) (lf 3375405) (lf 3375405)))) (node (node (node (lf 2483134469) (lf 3490139) (lf 6272568601973985820684) (lf 2483134469)) (node (lf 58827831861283) (lf 8412526031313100505116) (lf 58827831861283) (lf 58827831861283)) (node (lf 113813212455107) (lf 7527172402059630149686) (lf 113813212455107) (lf 113813212455107)) (node (lf 15906480301) (lf 1103486371706159116) (lf 15906480301) (lf 15906480301))) (node (node (lf 1187975) (lf 981870490002604060) (lf 972858889278324756) (lf 1187975)) (node (lf 12550840499) (lf 131952938975276) (lf 12550840499) (lf 12550840499)) (node (lf 8043744303020015894674) (lf 8265096218100487585864) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2007253) (lf 134701180551200) (lf 2007253) (lf 2007253))) (node (node (lf 152835740327954) (lf 98964502642699) (lf 765702099425329184) (lf 152835740327954)) (node (lf 1531963) (lf 131956025983066) (lf 1531963) (lf 1531963)) (node (lf 136903762026697) (lf 9150566961834990714964) (lf 136903762026697) (lf 136903762026697)) (node (lf 3211529) (lf 1130522265537675312) (lf 3211529) (lf 3211529))) (node (node (lf 846763051944411276) (lf 1035947770391609434) (lf 8781505964177399201848) (lf 846763051944411276)) (node (lf 97926090784102505085681668) (lf 8486529189186280128556) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7181492323) (lf 1080987064327864416) (lf 7181492323) (lf 7181492323)) (node (lf 3522869) (lf 6789077433839769534472) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1237127) (lf 3457383) (lf 882782497342226444) (lf 1237127)) (node (lf 1351106279510458380) (lf 8855337961075482624028) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 130305886871693) (lf 8265123229802647207990) (lf 130305886871693) (lf 130305886871693)) (node (lf 110621361578709332299202606) (lf 1130493676355878932) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 139273) (lf 13690830859) (lf 6789149499130388987926) (lf 139273)) (node (lf 103915996881045) (lf 112162400469046) (lf 103915996881045) (lf 103915996881045)) (node (lf 1761367) (lf 8855446071655795523656) (lf 1761367) (lf 1761367)) (node (lf 16577781943) (lf 16442523680) (lf 16577781943) (lf 16577781943))) (node (node (lf 12416376969) (lf 1008908580441292858) (lf 792723701350400036) (lf 12416376969)) (node (lf 1548475) (lf 16107044970) (lf 1548475) (lf 1548475)) (node (lf 120410684874907) (lf 1080980467258097748) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326223) (lf 138001460822078) (lf 3326223) (lf 3326223))) (node (node (lf 2617548835) (lf 1117015860944044043) (lf 107759119417412) (lf 2617548835)) (node (lf 125908377182341) (lf 837768495193604148) (lf 125908377182341) (lf 125908377182341)) (node (lf 130307497435301) (lf 136347898544234) (lf 130307497435301) (lf 130307497435301)) (node (lf 3211583) (lf 747672309632122888) (lf 3211583) (lf 3211583))))) (node (node (node (node (lf 286731) (lf 3440973) (lf 999873890375745544) (lf 286731)) (node (lf 99517413499013) (lf 131950724497520) (lf 99517413499013) (lf 99517413499013)) (node (lf 5973286983) (lf 8265105214304626065460) (lf 5973286983) (lf 5973286983)) (node (lf 135255434215590) (lf 1103486371437723656) (lf 135255434215590) (lf 135255434215590))) (node (node (lf 1155085) (lf 3252619) (lf 8191183108030599725068) (lf 1155085)) (node (lf 3288719403) (lf 9150566931048665137180) (lf 3288719403) (lf 3288719403)) (node (lf 16040845519) (lf 918836587021303866) (lf 16040845519) (lf 16040845519)) (node (lf 132507124990128) (lf 1130494776001740822) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 14161240211) (lf 1106046) (lf 84667093221402) (lf 14161240211)) (node (lf 105015642841239) (lf 116561655005256) (lf 105015642841239) (lf 105015642841239)) (node (lf 1108007568621101206) (lf 9150548943038434689100) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 2007229) (lf 1130504672680280102) (lf 2007229) (lf 2007229))) (node (node (lf 10404369013426366930954) (lf 981896878281670732) (lf 828753597881057318) (lf 10404369013426366930954)) (node (lf 12819325087) (lf 837764097147093036) (lf 12819325087) (lf 12819325087)) (node (lf 123710025162911) (lf 8486511200076538052698) (lf 123710025162911) (lf 123710025162911)) (node (lf 3244321) (lf 1130534361910591562) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1335435) (lf 3359063) (lf 6789068428839538032652) (lf 1335435)) (node (lf 10847144912193109418018) (lf 131951865233436) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 13490487432) (lf 9150620987438333214772) (lf 13490487432) (lf 13490487432)) (node (lf 61030076604459) (lf 1130485979237498892) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 112711552966797) (lf 131950455947275) (lf 6789095454835348815892) (lf 112711552966797)) (node (lf 11879686289) (lf 9150666010240467468316) (lf 11879686289) (lf 11879686289)) (node (lf 6107619411) (lf 8855473085556978401338) (lf 6107619411) (lf 6107619411)) (node (lf 2023651) (lf 1130496975293464602) (lf 2023651) (lf 2023651))) (node (node (lf 10537312389) (lf 94567329153068) (lf 7453250302382673575962) (lf 10537312389)) (node (lf 171531867463734) (lf 125358553464916) (lf 171531867463734) (lf 171531867463734)) (node (lf 119311441764553) (lf 1035940072937799756) (lf 119311441764553) (lf 119311441764553)) (node (lf 3187075) (lf 138000118366250) (lf 3187075) (lf 3187075))) (node (node (lf 15944730714125) (lf 1008923973335646294) (lf 8781505956480817807402) (lf 15944730714125)) (node (lf 13624713411) (lf 8412679162496524402732) (lf 13624713411) (lf 13624713411)) (node (lf 6510288929) (lf 1026943867457142880) (lf 6510288929) (lf 6510288929)) (node (lf 3522861) (lf 6493884492663606050824) (lf 3522861) (lf 3522861)))) (node (node (node (lf 9463472261) (lf 3244383) (lf 6272586616372495335436) (lf 9463472261)) (node (lf 90068884532267569981440010) (lf 7527091322972686172188) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 927853687049044106) (lf 8412634131997808754742) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 69826572574827) (lf 1130514566540247052) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1695883) (lf 1116978478823964700) (lf 8191093040436098662420) (lf 1695883)) (node (lf 12282388643) (lf 109963242962996) (lf 12282388643) (lf 12282388643)) (node (lf 1531272257522516036) (lf 954873080621727816) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 8121147479) (lf 138000118136864) (lf 8121147479) (lf 8121147479))) (node (node (lf 1252047979033059346) (lf 1008906381149601846) (lf 101162049536032) (lf 1252047979033059346)) (node (lf 1414164371814629402) (lf 126458870415456) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 15101272265) (lf 8855446078252865290324) (lf 15101272265) (lf 15101272265)) (node (lf 3326217) (lf 1130507972423172152) (lf 3326217) (lf 3326217))) (node (node (lf 14966579355) (lf 1080983766665396314) (lf 101162049650744) (lf 14966579355)) (node (lf 125907571876035) (lf 1116987273641803820) (lf 125907571876035) (lf 125907571876035)) (node (lf 15369789635) (lf 1117018059967381604) (lf 15369789635) (lf 15369789635)) (node (lf 3211577) (lf 6789095448238279049224) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1188989885118226436) (lf 3359083) (lf 6125057699778824273932) (lf 1188989885118226436)) (node (lf 97318390292621) (lf 8043699236229295472668) (lf 97318390292621) (lf 97318390292621)) (node (lf 129756131049612) (lf 8855446061760190873654) (lf 129756131049612) (lf 129756131049612)) (node (lf 16108085454) (lf 1103478675661520916) (lf 16108085454) (lf 16108085454))) (node (node (lf 9731940489) (lf 14362402902) (lf 8191183113528157863958) (lf 9731940489)) (node (lf 9002857885867424645268) (lf 123157516910646) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 52232641470535) (lf 9150611991234194735176) (lf 52232641470535) (lf 52232641470535)) (node (lf 8121147481) (lf 1130496975964553252) (lf 8121147481) (lf 8121147481))) (node (node (lf 14563844233) (lf 1080966174479351866) (lf 882795693897973796) (lf 14563844233)) (node (lf 1548469) (lf 16107159664) (lf 1548469) (lf 1548469)) (node (lf 1126020317460381850) (lf 8486484176279750525014) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3326229) (lf 1130525565414785092) (lf 3326229) (lf 3326229))) (node (node (lf 11208532131) (lf 123154631475296) (lf 1071967769371164742) (lf 11208532131)) (node (lf 8412670170696942895236) (lf 8412616116499787612212) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9003074083391570215076) (lf 1103463281693196296) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3350935) (lf 765686710423339016) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 548899) (lf 3178833) (lf 8191327221019652587528) (lf 548899)) (node (lf 810742502000967812) (lf 94568469331996) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 48933166964745) (lf 8486484157588052852788) (lf 48933166964745) (lf 48933166964745)) (node (lf 66527500755045) (lf 134699301781512) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 80999653353768227677749252) (lf 3473785) (lf 8191237151226128269324) (lf 80999653353768227677749252)) (node (lf 3154468903) (lf 1008892085552283676) (lf 3154468903) (lf 3154468903)) (node (lf 6510190665) (lf 8043744288718243676218) (lf 6510190665) (lf 6510190665)) (node (lf 974931) (lf 1130511268676403222) (lf 974931) (lf 974931))) (node (node (lf 46731190509573) (lf 837764092583575563) (lf 6493992588950267789338) (lf 46731190509573)) (node (lf 135802505322647) (lf 126457259802696) (lf 135802505322647) (lf 135802505322647)) (node (lf 48934106603593) (lf 981896877409255500) (lf 48934106603593) (lf 48934106603593)) (node (lf 8523735103) (lf 1130514568285077542) (lf 8523735103) (lf 8523735103))) (node (node (lf 120407060603027) (lf 1080976068271767563) (lf 8781505954281794551846) (lf 120407060603027)) (node (lf 12819341497) (lf 9150485875051465343020) (lf 12819341497) (lf 12819341497)) (node (lf 8265145767599913156766) (lf 1008926171754922074) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3195173) (lf 138003205652568) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1597603) (lf 3178841) (lf 7453151215494289850380) (lf 1597603)) (node (lf 1035927981061849222) (lf 8412490002516081475612) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 50032947060803) (lf 9150666023434607001652) (lf 50032947060803) (lf 50032947060803)) (node (lf 1630363545428901930) (lf 137998104789004) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 7527046286980976582794) (lf 819740903148535836) (lf 7969687075554907602964) (lf 7527046286980976582794)) (node (lf 131953275011216) (lf 100067101294636) (lf 131953275011216) (lf 131953275011216)) (node (lf 14698586323) (lf 9150666026733141884986) (lf 14698586323) (lf 14698586323)) (node (lf 2056403) (lf 1130511268944838682) (lf 2056403) (lf 2056403))) (node (node (lf 14295408773) (lf 954862082686615563) (lf 792718203792261146) (lf 14295408773)) (node (lf 136901614297269) (lf 14228111444) (lf 136901614297269) (lf 136901614297269)) (node (lf 136904298930391) (lf 1080976069211586636) (lf 136904298930391) (lf 136904298930391)) (node (lf 3252619) (lf 1130525563669954602) (lf 3252619) (lf 3252619))) (node (node (lf 1279039888305586188) (lf 117657073172566) (lf 972870984980430890) (lf 1279039888305586188)) (node (lf 15235375299) (lf 981879283881033772) (lf 15235375299) (lf 15235375299)) (node (lf 15101313240) (lf 1035951066711900256) (lf 15101313240) (lf 15101313240)) (node (lf 3260721) (lf 630578721601978376) (lf 3260721) (lf 3260721)))) (node (node (node (lf 10000375941) (lf 3514795) (lf 7231817308207136849932) (lf 10000375941)) (node (lf 837764100167843978) (lf 8043618171436002656284) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1679437) (lf 918834387998048310) (lf 1679437) (lf 1679437)) (node (lf 62129856897071) (lf 134699570495500) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 927828394321723526) (lf 12080021515) (lf 882786895523250196) (lf 927828394321723526)) (node (lf 1482805) (lf 123157382692916) (lf 1482805) (lf 1482805)) (node (lf 119311307530437) (lf 9150548940839411433544) (lf 119311307530437) (lf 119311307530437)) (node (lf 8523800631) (lf 138001460477984) (lf 8523800631) (lf 8523800631))) (node (node (lf 14429708439) (lf 100064618856502) (lf 6979895328) (lf 14429708439)) (node (lf 105015911276699) (lf 15033417824) (lf 105015911276699) (lf 105015911276699)) (node (lf 1794139) (lf 1026937271729553492) (lf 1794139) (lf 1794139)) (node (lf 3260685) (lf 134702523285560) (lf 3260685) (lf 3260685))) (node (node (lf 999903581552459926) (lf 119856096591962) (lf 8781623057767711047736) (lf 999903581552459926)) (node (lf 117111747322053) (lf 1116987274044571692) (lf 117111747322053) (lf 117111747322053)) (node (lf 1876069) (lf 1117018060370149476) (lf 1876069) (lf 1876069)) (node (lf 3326265) (lf 747672307484590088) (lf 3326265) (lf 3326265)))) (node (node (node (lf 13490004101) (lf 3506539) (lf 7453223273088327909388) (lf 13490004101)) (node (lf 103915728511141) (lf 918820093004709916) (lf 103915728511141) (lf 103915728511141)) (node (lf 647243) (lf 1035927976967716918) (lf 647243) (lf 647243)) (node (lf 7584211049) (lf 134700107087892) (lf 7584211049) (lf 7584211049))) (node (node (lf 1204243) (lf 15033524320) (lf 8781505945485701529622) (lf 1204243)) (node (lf 31339772698647) (lf 131953610063926) (lf 31339772698647) (lf 31339772698647)) (node (lf 65426780905495) (lf 9150620998433449492552) (lf 65426780905495) (lf 65426780905495)) (node (lf 13872496543862660726840) (lf 1103489671851704356) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 118757323341960) (lf 918844284475113544) (lf 8781623046772594769956) (lf 118757323341960)) (node (lf 12685058205) (lf 7822230229749414133804) (lf 12685058205) (lf 12685058205)) (node (lf 69825498701915) (lf 8412724221582542372950) (lf 69825498701915) (lf 69825498701915)) (node (lf 3277079) (lf 1130534361507938372) (lf 3277079) (lf 3277079))) (node (node (lf 11476983971) (lf 126452897923174) (lf 1071978764487606342) (lf 11476983971)) (node (lf 47834058006599) (lf 7822338320538517733428) (lf 47834058006599) (lf 47834058006599)) (node (lf 61029942616135) (lf 1130488177992351752) (lf 61029942616135) (lf 61029942616135)) (node (lf 3227973) (lf 7010591485112017682440) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1204357) (lf 3293521) (lf 1071931485487693832) (lf 1204357)) (node (lf 8412526040113556504708) (lf 109961632350236) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4899512329) (lf 8486511179185817124916) (lf 4899512329) (lf 4899512329)) (node (lf 66527500755017) (lf 1103503963624030216) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 81000834017453136196747268) (lf 3219847) (lf 76972793839628) (lf 81000834017453136196747268)) (node (lf 7449468967) (lf 8855464061865049227292) (lf 7449468967) (lf 7449468967)) (node (lf 6510157841) (lf 8265123232001670463546) (lf 6510157841) (lf 6510157841)) (node (lf 679987) (lf 1130525562327777302) (lf 679987) (lf 679987))) (node (node (lf 10182981046450943836164) (lf 918828891312324652) (lf 747682205236772890) (lf 10182981046450943836164)) (node (lf 9076653869361651925142) (lf 13422805064) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 66526426882121) (lf 8855446073854818779212) (lf 66526426882121) (lf 66526426882121)) (node (lf 1040505) (lf 137999850209318) (lf 1040505) (lf 1040505))) (node (node (lf 6862900449933387776138) (lf 963886874261880843) (lf 909818391173873702) (lf 6862900449933387776138)) (node (lf 12752224440) (lf 8486421102795223040044) (lf 12752224440) (lf 12752224440)) (node (lf 1004422578034032798) (lf 1035947769519194202) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3309863) (lf 138003608305758) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1409359877) (lf 3359067) (lf 8781316788803793485836) (lf 1409359877)) (node (lf 32438747504683) (lf 6715425576528734748700) (lf 32438747504683) (lf 32438747504683)) (node (lf 99739700883462732043010058) (lf 8043618185729653817398) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16175177933) (lf 1130494775330652172) (lf 16175177933) (lf 16175177933))) (node (node (lf 385035) (lf 918820095219302428) (lf 828743699054985236) (lf 385035)) (node (lf 3557187619) (lf 119858310889516) (lf 3557187619) (lf 3557187619)) (node (lf 14430134467) (lf 8486421118188385828936) (lf 14430134467) (lf 14430134467)) (node (lf 1728691) (lf 1130525562596212762) (lf 1728691) (lf 1728691))) (node (node (lf 117110136348821) (lf 98965107064884) (lf 909811792090808346) (lf 117110136348821)) (node (lf 1515701) (lf 136353804124246) (lf 1515701) (lf 1515701)) (node (lf 16711885015) (lf 9150548947436481200212) (lf 16711885015) (lf 16711885015)) (node (lf 3350935) (lf 1103489672657010736) (lf 3350935) (lf 3350935))) (node (node (lf 103914386137229) (lf 117657073336406) (lf 96764003139632) (lf 103914386137229)) (node (lf 46734412161093) (lf 1008900881645305900) (lf 46734412161093) (lf 46734412161093)) (node (lf 1859683) (lf 1080987063388291168) (lf 1859683) (lf 1859683)) (node (lf 3391797) (lf 7231790284410349322248) (lf 3391797) (lf 3391797)))) (node (node (node (lf 13221666949) (lf 3457381) (lf 747674506507845644) (lf 13221666949)) (node (lf 26941055131661) (lf 7527172387765978988572) (lf 26941055131661) (lf 26941055131661)) (node (lf 5167947789) (lf 8043744286519220420662) (lf 5167947789) (lf 5167947789)) (node (lf 69826438324303) (lf 1130488178797658132) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 3288473613) (lf 12214951990) (lf 6272586621870053474326) (lf 3288473613)) (node (lf 1387139475112755220) (lf 131953475846196) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 1098997070630109332) (lf 981894678385999944) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 16712130791) (lf 134704670638112) (lf 16712130791) (lf 16712130791))) (node (node (lf 7896026205551422750854) (lf 954865381221548043) (lf 7231871364596804927524) (lf 7896026205551422750854)) (node (lf 9224227824150620029082) (lf 15301853284) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1558297154224209946) (lf 1080980466318524500) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3211535) (lf 1130514569895690302) (lf 3211535) (lf 3211535))) (node (node (lf 1297089471455658000) (lf 123154631311456) (lf 104460584534078) (lf 1297089471455658000)) (node (lf 125907571875973) (lf 8486322028001467220020) (lf 125907571875973) (lf 125907571875973)) (node (lf 1603338648727339044) (lf 1080990362862747750) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3473723) (lf 909801896485847048) (lf 3473723) (lf 3473723)))) (node (node (node (lf 106507) (lf 3309935) (lf 6789149493632830849036) (lf 106507)) (node (lf 103915460010125) (lf 8855392004271011168284) (lf 103915460010125) (lf 103915460010125)) (node (lf 5302214727) (lf 1116992771199942710) (lf 5302214727) (lf 5302214727)) (node (lf 7584210993) (lf 1103503964429336596) (lf 7584210993) (lf 7584210993))) (node (node (lf 10134659219) (lf 15435874315) (lf 909809595080851478) (lf 10134659219)) (node (lf 93696104730989123407855654) (lf 117660227125306) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804653084887) (lf 109959619362888) (lf 135804653084887) (lf 135804653084887)) (node (lf 1121531563521802424) (lf 1103500666968145956) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 118759605043336) (lf 1008916277022687304) (lf 765703203097755686) (lf 118759605043336)) (node (lf 69823216705591) (lf 9150395803058917769260) (lf 69823216705591) (lf 69823216705591)) (node (lf 105785658228184424664186958) (lf 9150593984532266614870) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 3195163) (lf 138003608223814) (lf 3195163) (lf 3195163))) (node (node (lf 15235113123) (lf 136347495776267) (lf 1071967769371410506) (lf 15235113123)) (node (lf 12027736550504451858498) (lf 918833287144243252) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 61029808136231) (lf 1130493675550572552) (lf 61029808136231) (lf 61029808136231)) (node (lf 3227975) (lf 828737105206640648) (lf 3227975) (lf 3227975)))))) (node (node (node (node (node (lf 286725) (lf 3195211) (lf 882780300735184904) (lf 286725)) (node (lf 99517413499043) (lf 1117024658312331376) (lf 99517413499043) (lf 99517413499043)) (node (lf 48933166964805) (lf 954862084163272756) (lf 48933166964805) (lf 48933166964805)) (node (lf 135255904018658) (lf 1130500272620437512) (lf 135255904018658) (lf 135255904018658))) (node (node (lf 1269899) (lf 3473779) (lf 7453250294686092181516) (lf 1269899)) (node (lf 8707709976289488486540) (lf 8855401011470265925660) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 7449862223) (lf 9150485882748046737466) (lf 7449862223) (lf 7449862223)) (node (lf 132507192107185) (lf 1130488178931875862) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 12013723795) (lf 16644104312) (lf 828746997589868570) (lf 12013723795)) (node (lf 101717107859607) (lf 136351925076026) (lf 101717107859607) (lf 101717107859607)) (node (lf 999917878962176150) (lf 9150539935839179931724) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 2056429) (lf 1130496976098770982) (lf 2056429) (lf 2056429))) (node (node (lf 50031738707987) (lf 109960223506504) (lf 7453313359374526644262) (lf 50031738707987)) (node (lf 1432213954964668462) (lf 819749698637578284) (lf 1432213954964668462) (lf 1432213954964668462)) (node (lf 123710025195735) (lf 1080981566769725526) (lf 123710025195735) (lf 123710025195735)) (node (lf 3522845) (lf 1130525565817438282) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1335431) (lf 3473749) (lf 6124985642184786214924) (lf 1335431)) (node (lf 1324114368627269666) (lf 123155772080156) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 7047028745) (lf 8486529193584326639668) (lf 7047028745) (lf 7047028745)) (node (lf 13282196226605860044900) (lf 1103463281961631756) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 95118293049477) (lf 1105931) (lf 675621314945531924) (lf 95118293049477)) (node (lf 11216124826914795126800) (lf 1035913684658733084) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1728595) (lf 8855446063959214129210) (lf 1728595) (lf 1728595)) (node (lf 2007251) (lf 137999044313114) (lf 2007251) (lf 2007251))) (node (node (lf 99516339626131) (lf 1080958476085461003) (lf 7010528444612839030810) (lf 99516339626131)) (node (lf 66524279136309) (lf 13691240524) (lf 66524279136309) (lf 66524279136309)) (node (lf 12691792317210438565960) (lf 9150611993433217990732) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 925793) (lf 1103489672254357546) (lf 925793) (lf 925793))) (node (node (lf 1286173) (lf 1117009265149542484) (lf 792726999885283370) (lf 1286173)) (node (lf 4765294659) (lf 954857687458938924) (lf 4765294659) (lf 4765294659)) (node (lf 794719) (lf 1080983765792981082) (lf 794719) (lf 794719)) (node (lf 3440941) (lf 5682227753418909384712) (lf 3440941) (lf 3440941)))) (node (node (node (lf 4630618117) (lf 3539291) (lf 675616916899020812) (lf 4630618117)) (node (lf 90067113590792198824411146) (lf 8486313007608072929308) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 120410416455883) (lf 9150485880549023481910) (lf 120410416455883) (lf 120410416455883)) (node (lf 1080994217999302828) (lf 1130507969470382092) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 1302673) (lf 1008892087766876188) (lf 1071938082556870676) (lf 1302673)) (node (lf 12148170915) (lf 136350985551916) (lf 12148170915) (lf 12148170915)) (node (lf 1744981) (lf 954873079279550536) (lf 1744981) (lf 1744981)) (node (lf 2007221) (lf 137999715434528) (lf 2007221) (lf 2007221))) (node (node (lf 152837887811602) (lf 918834388870463542) (lf 828753594659684384) (lf 152837887811602)) (node (lf 34638576115755) (lf 136354072559706) (lf 34638576115755) (lf 34638576115755)) (node (lf 14564368585) (lf 981901275455766612) (lf 14564368585) (lf 14564368585)) (node (lf 3227913) (lf 1130525564072607792) (lf 3227913) (lf 3227913))) (node (node (lf 103364630315148) (lf 119853881704459) (lf 882806686732550200) (lf 103364630315148)) (node (lf 97926681079912863791333380) (lf 9150611975841031946284) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6913024035) (lf 1117015861346893920) (lf 6913024035) (lf 6913024035)) (node (lf 3359031) (lf 675614715594063880) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1368199) (lf 3178857) (lf 76970511826956) (lf 1368199)) (node (lf 1351104630041640972) (lf 9150485866255372320796) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 130305886822541) (lf 8486484158687564480566) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507192058063) (lf 1103473178103300116) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 3288604689) (lf 13691347020) (lf 7010528442413815775254) (lf 3288604689)) (node (lf 9002857885867424759972) (lf 116560447045686) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 52232775721031) (lf 9150593976835685220424) (lf 52232775721031) (lf 52232775721031)) (node (lf 16577650871) (lf 16845176864) (lf 16577650871) (lf 16577650871))) (node (node (lf 14563860617) (lf 1026922976333217803) (lf 882795691616272420) (lf 14563860617)) (node (lf 12685107381) (lf 16643981418) (lf 12685107381) (lf 12685107381)) (node (lf 1126021967331868874) (lf 1117009264277127252) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3178773) (lf 1130534361105285182) (lf 3178773) (lf 3178773))) (node (node (lf 2885984291) (lf 1117015862219309152) (lf 7969903274725300846660) (lf 2885984291)) (node (lf 8412670172896167502018) (lf 7527172400960118521908) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1099008066820260036) (lf 1117024657439916144) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3244351) (lf 747672311913824264) (lf 3244351) (lf 3244351))))) (node (node (node (node (lf 548875) (lf 3457357) (lf 74773770584072) (lf 548875)) (node (lf 125906229502117) (lf 136348502573176) (lf 125906229502117) (lf 125906229502117)) (node (lf 7047028807) (lf 9150548929844295155764) (lf 7047028807) (lf 7047028807)) (node (lf 135255904018598) (lf 1130507969201946632) (lf 135255904018598) (lf 135255904018598))) (node (node (lf 42333143965709) (lf 3375481) (lf 8781478918390379118604) (lf 42333143965709)) (node (lf 3288719399) (lf 981870489130188828) (lf 3288719399) (lf 3288719399)) (node (lf 130856783569098) (lf 8855392020763685584954) (lf 130856783569098) (lf 130856783569098)) (node (lf 16175186096) (lf 1130496975025029142) (lf 16175186096) (lf 16175186096))) (node (node (lf 7748434236364146507923) (lf 1032203) (lf 972862187813208090) (lf 7748434236364146507923)) (node (lf 100617327796375) (lf 117661166649416) (lf 100617327796375) (lf 100617327796375)) (node (lf 1108007568553951382) (lf 963882478899740748) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1941693) (lf 1130507971215212582) (lf 1941693) (lf 1941693))) (node (node (lf 10404369013426299748362) (lf 1008918476045942860) (lf 8781478932684030279718) (lf 10404369013426299748362)) (node (lf 12819292319) (lf 7527172396562072010796) (lf 12819292319) (lf 12819292319)) (node (lf 122610245099727) (lf 1008926170412744794) (lf 122610245099727) (lf 122610245099727)) (node (lf 3277089) (lf 1103503968992739416) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1597579) (lf 3408215) (lf 7010429357724455305228) (lf 1597579)) (node (lf 127005875298467) (lf 136349911810076) (lf 127005875298467) (lf 127005875298467)) (node (lf 14497161352) (lf 1035926878798266420) (lf 14497161352) (lf 14497161352)) (node (lf 58830516477995) (lf 1103466580496564236) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 6346382602072256233604) (lf 136348502523915) (lf 7010456383720266088468) (lf 6346382602072256233604)) (node (lf 16174686381) (lf 1080949680932519964) (lf 16174686381) (lf 16174686381)) (node (lf 6107586627) (lf 1035930177333149754) (lf 6107586627) (lf 6107586627)) (node (lf 2023635) (lf 1130500273828397082) (lf 2023635) (lf 2023635))) (node (node (lf 12147990677) (lf 900818886352863243) (lf 7969759136447480545306) (lf 12147990677)) (node (lf 171531867463732) (lf 126458065109076) (lf 171531867463732) (lf 171531867463732)) (node (lf 136903762043093) (lf 1117004865827848268) (lf 136903762043093) (lf 136903762043093)) (node (lf 3195139) (lf 1130514568553513002) (lf 3195139) (lf 3195139))) (node (node (lf 18143888187405) (lf 1008923970718318603) (lf 8781532978078582079530) (lf 18143888187405)) (node (lf 14161584323) (lf 9150548925446248644652) (lf 14161584323) (lf 14161584323)) (node (lf 6510288929) (lf 8855464099248444571744) (lf 6510288929) (lf 6510288929)) (node (lf 3178801) (lf 6789032397843495747592) (lf 3178801) (lf 3178801)))) (node (node (node (lf 10000343173) (lf 3277151) (lf 6493947545257412608012) (lf 10000343173)) (node (lf 102815948431523) (lf 8486322014807327686684) (lf 102815948431523) (lf 102815948431523)) (node (lf 981897982156300426) (lf 8486421108292781178934) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 62129856929871) (lf 1130522263121756172) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1302663) (lf 85770362912779) (lf 6789149498030877360148) (lf 1302663)) (node (lf 12282388627) (lf 112162266251316) (lf 12282388627) (lf 12282388627)) (node (lf 1531272257522515988) (lf 8265105225299742343240) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 8121147447) (lf 138000520839200) (lf 8121147447) (lf 8121147447))) (node (node (lf 12282159251) (lf 1008906381418037302) (lf 1071957873766367264) (lf 12282159251)) (node (lf 1414162721943142426) (lf 15033253984) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 16711950553) (lf 9150593983432754987092) (lf 16711950553) (lf 16711950553)) (node (lf 3178765) (lf 1130511270958104632) (lf 3178765) (lf 3178765))) (node (node (lf 12819095703) (lf 1117012563684425818) (lf 1071957873766481976) (lf 12819095703)) (node (lf 117111747289283) (lf 94566456573996) (lf 117111747289283) (lf 117111747289283)) (node (lf 15369789603) (lf 125352782151780) (lf 15369789603) (lf 15369789603)) (node (lf 3227961) (lf 693629114103578632) (lf 3227961) (lf 3227961)))) (node (node (node (lf 1188989885118226436) (lf 3391851) (lf 6272631652368769122316) (lf 1188989885118226436)) (node (lf 95119232770189) (lf 8265060165114212745244) (lf 95119232770189) (lf 95119232770189)) (node (lf 1062962225558880396) (lf 9150593966940080570422) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 131957436235982) (lf 1130500273425743892) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 11879456909) (lf 14362435670) (lf 828744801788035094) (lf 11879456909)) (node (lf 1499191) (lf 125356540198966) (lf 1499191) (lf 1499191)) (node (lf 47834326425623) (lf 1026930674659786824) (lf 47834326425623) (lf 47834326425623)) (node (lf 8121032793) (lf 1130500274499485732) (lf 8121032793) (lf 8121032793))) (node (node (lf 14564139157) (lf 1116994971498381370) (lf 8781532974780047196196) (lf 14564139157)) (node (lf 1548461) (lf 16644030584) (lf 1548461) (lf 1548461)) (node (lf 9224371956382669815962) (lf 981902373625217110) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3162391) (lf 134703328591940) (lf 3162391) (lf 3162391))) (node (node (lf 11476967587) (lf 125351439925259) (lf 999917870841004102) (lf 11476967587)) (node (lf 8412670172895966150788) (lf 900818888634728500) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1099008066820014244) (lf 1130484879457419272) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3547567) (lf 6789194527430081380360) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 9518817198302440800260) (lf 3211601) (lf 972852293282758664) (lf 9518817198302440800260)) (node (lf 1026919682631049378) (lf 98966515908636) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 57729259986953) (lf 9150566944242804670516) (lf 57729259986953) (lf 57729259986953)) (node (lf 57731273498697) (lf 137997836664840) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 81000833945388945089052676) (lf 3506553) (lf 882782499758440460) (lf 81000833945388945089052676)) (node (lf 4228243499) (lf 8855446047466539712540) (lf 4228243499) (lf 4228243499)) (node (lf 7583932489) (lf 8265105217603160948794) (lf 7583932489) (lf 7583932489)) (node (lf 974899) (lf 137998776188950) (lf 974899) (lf 974899))) (node (node (lf 46732801187861) (lf 837764098019508268) (lf 738675005982015514) (lf 46732801187861)) (node (lf 135801968320663) (lf 13422641224) (lf 135801968320663) (lf 135801968320663)) (node (lf 66526426882133) (lf 8412724216084984234060) (lf 66526426882133) (lf 66526426882133)) (node (lf 8523604031) (lf 1103500667102363686) (lf 8523604031) (lf 8523604031))) (node (node (lf 120409073885339) (lf 1117004866834595916) (lf 909818389160575014) (lf 120409073885339)) (node (lf 12819341489) (lf 900814491930394668) (lf 12819341489) (lf 12819341489)) (node (lf 1008928926708973726) (lf 1026940570264436826) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3162407) (lf 1103512765085892696) (lf 3162407) (lf 3162407)))) (node (node (node (lf 7158066364012550996100) (lf 3227993) (lf 7969660049559096819724) (lf 7158066364012550996100)) (node (lf 126456052375686) (lf 8486276978811053899804) (lf 126456052375686) (lf 126456052375686)) (node (lf 58829979623499) (lf 1080962875072053300) (lf 58829979623499) (lf 58829979623499)) (node (lf 1630361895557480490) (lf 1103472078054785036) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 7527046286980775231620) (lf 819740903416971292) (lf 8781343814799604269076) (lf 7527046286980775231620)) (node (lf 1466419) (lf 109962706092076) (lf 1466419) (lf 1466419)) (node (lf 14295916739) (lf 1080966173606936634) (lf 14295916739) (lf 14295916739)) (node (lf 2056371) (lf 137999044624410) (lf 2056371) (lf 2056371))) (node (node (lf 14295670933) (lf 963869285364187188) (lf 8191183115727181119514) (lf 14295670933)) (node (lf 1515703) (lf 119861129461846) (lf 1515703) (lf 1515703)) (node (lf 15101272279) (lf 1117004866230616140) (lf 15101272279) (lf 15101272279)) (node (lf 3285391) (lf 138000118644778) (lf 3285391) (lf 3285391))) (node (node (lf 86322065875085) (lf 1080981567373705302) (lf 1071950177185366058) (lf 86322065875085)) (node (lf 1017928978064244931) (lf 9150566939844758159404) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 1843422) (lf 8855473106447699329120) (lf 1843422) (lf 1843422)) (node (lf 3309873) (lf 5682263782215928414216) (lf 3309873) (lf 3309873)))) (node (node (node (lf 11074117765) (lf 3375461) (lf 693631313126834188) (lf 11074117765)) (node (lf 102266058326154) (lf 8855274910680699322396) (lf 102266058326154) (lf 102266058326154)) (node (lf 5167996997) (lf 8265096208204882935862) (lf 5167996997) (lf 5167996997)) (node (lf 69826572574767) (lf 1130534357749841932) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1187857) (lf 12080734260) (lf 81370840350740) (lf 1187857)) (node (lf 1387139475112869924) (lf 125356405981236) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 117112149942421) (lf 963880279876485192) (lf 117112149942421) (lf 117112149942421)) (node (lf 7986798679) (lf 134703328296992) (lf 7986798679) (lf 7986798679))) (node (node (lf 14429905047) (lf 100064887291958) (lf 118754235842592) (lf 14429905047)) (node (lf 105015911211163) (lf 126459138850916) (lf 105015911211163) (lf 105015911211163)) (node (lf 52232909840411) (lf 1035944469642133588) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293453) (lf 1130534360702631992) (lf 3293453) (lf 3293453))) (node (node (lf 158331889221648) (lf 1026943867054456843) (lf 999900279326097464) (lf 158331889221648)) (node (lf 125907840344261) (lf 7527091336166825705524) (lf 125907840344261) (lf 125907840344261)) (node (lf 57731139264581) (lf 1117019159479009382) (lf 57731139264581) (lf 57731139264581)) (node (lf 3359035) (lf 792708304429383688) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13490069641) (lf 3539307) (lf 8191093036038052151308) (lf 13490069641)) (node (lf 97318390243469) (lf 9150503880653881835548) (lf 97318390243469) (lf 97318390243469)) (node (lf 647239) (lf 8855473083357955145782) (lf 647239) (lf 647239)) (node (lf 62129856913457) (lf 137998641971220) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1543675923) (lf 15301640203) (lf 882787995034877974) (lf 1543675923)) (node (lf 30239992635415) (lf 136351656640566) (lf 30239992635415) (lf 30239992635415)) (node (lf 103367511432038939215151174) (lf 1035937873914544200) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 136905775325369) (lf 134701180829732) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 118759605059732) (lf 963880280480464968) (lf 6789167522324991524902) (lf 118759605059732)) (node (lf 12684992669) (lf 8264952087519248678956) (lf 12684992669) (lf 12684992669)) (node (lf 69825498701911) (lf 8486511197877514797142) (lf 69825498701911) (lf 69825498701911)) (node (lf 3293463) (lf 138002265882694) (lf 3293463) (lf 3293463))) (node (node (lf 12013854883) (lf 126452293746699) (lf 130849266532422) (lf 12013854883)) (node (lf 56630687899719) (lf 8265060178308352278580) (lf 56630687899719) (lf 56630687899719)) (node (lf 61029942616103) (lf 134699301470216) (lf 61029942616103) (lf 61029942616103)) (node (lf 3342661) (lf 7231952413996934955016) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1335429) (lf 3342673) (lf 5534689831825006821388) (lf 1335429)) (node (lf 1026919682631049348) (lf 112160655638556) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 48933166948361) (lf 1008905279691817012) (lf 48933166948361) (lf 48933166948361)) (node (lf 66528037642341) (lf 1130525561388253192) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 86321394720901) (lf 3416479) (lf 1071933684510670860) (lf 86321394720901)) (node (lf 7449600047) (lf 9150611967044938924060) (lf 7449600047) (lf 7449600047)) (node (lf 12396644405983100600336) (lf 8486484160886587736122) (lf 12396644405983100600336) (lf 12396644405983100600336)) (node (lf 1666396739890462770) (lf 134700241584150) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 10182981059645083369476) (lf 981879286095626284) (lf 8191102050933888303130) (lf 10182981059645083369476)) (node (lf 9076626847213796245654) (lf 116561923440716) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332287332425) (lf 9150593979034708475980) (lf 53332287332425) (lf 53332287332425)) (node (lf 1040497) (lf 1130534359494672422) (lf 1040497) (lf 1040497))) (node (node (lf 8043492070650799079562) (lf 1008922871206674443) (lf 8781559997477323096102) (lf 8043492070650799079562)) (node (lf 12752224432) (lf 9150503889449974857772) (lf 12752224432) (lf 12752224432)) (node (lf 1843297) (lf 1080983764853407834) (lf 1843297) (lf 1843297)) (node (lf 3195179) (lf 1130534363252768862) (lf 3195179) (lf 3195179)))) (node (node (node (lf 2483101701) (lf 3391835) (lf 5682272791614206427148) (lf 2483101701)) (node (lf 58827026571307) (lf 6862999529118679597084) (lf 58827026571307) (lf 58827026571307)) (node (lf 99740291179273090748661770) (lf 8486340043499488362550) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16175177901) (lf 1130496974353940492) (lf 16175177901) (lf 16175177901))) (node (node (lf 647215) (lf 954848891969896476) (lf 855765297221861396) (lf 647215)) (node (lf 3959873587) (lf 123156845821996) (lf 3959873587) (lf 3959873587)) (node (lf 14430134419) (lf 9150503904843137646664) (lf 14430134419) (lf 14430134419)) (node (lf 9224480056518695862450) (lf 134700510019610) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 7822230220957683957892) (lf 1080962875944468532) (lf 999883785980395546) (lf 7822230220957683957892)) (node (lf 16711622837) (lf 14362329174) (lf 16711622837) (lf 16711622837)) (node (lf 123709622493385) (lf 963886876946251860) (lf 123709622493385) (lf 123709622493385)) (node (lf 3416479) (lf 138000521019440) (lf 3416479) (lf 3416479))) (node (node (lf 86321998758028) (lf 1008926169741606923) (lf 909823888732012592) (lf 86321998758028)) (node (lf 55530505183301) (lf 8855446056262632734764) (lf 55530505183301) (lf 55530505183301)) (node (lf 6913040483) (lf 1117015860944126048) (lf 6913040483) (lf 6913040483)) (node (lf 3424565) (lf 666607516339306504) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13221798021) (lf 3506533) (lf 765688905285763084) (lf 13221798021)) (node (lf 24741897609229) (lf 7896107269240841109532) (lf 24741897609229) (lf 24741897609229)) (node (lf 1495237412451287052) (lf 8265105215404137693238) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 69826438324271) (lf 134700106776596) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 139277) (lf 12483387450) (lf 8191048005539336503318) (lf 139277)) (node (lf 101716973740197) (lf 136351522422836) (lf 101716973740197) (lf 101716973740197)) (node (lf 9002984002601856041108) (lf 8412724213885960978504) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16712130775) (lf 138003205521440) (lf 16712130775) (lf 16712130775))) (node (node (lf 10134659209) (lf 963872580610506763) (lf 7453250307880231714852) (lf 10134659209)) (node (lf 9224227824150619963546) (lf 131956831289446) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1558295504352788506) (lf 1117009263874359380) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3244303) (lf 1130522266477199422) (lf 3244303) (lf 3244303))) (node (node (lf 158336117121040) (lf 1080987063388209163) (lf 8781650082664010203198) (lf 158336117121040)) (node (lf 125908377247941) (lf 9150404814656219037748) (lf 125908377247941) (lf 125908377247941)) (node (lf 1603336999258325028) (lf 1117019159881777254) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3506491) (lf 999873890375434248) (lf 3506491) (lf 3506491)))) (node (node (node (lf 221195) (lf 3482023) (lf 747674510937079820) (lf 221195)) (node (lf 130303739076749) (lf 9150539909450900865052) (lf 130303739076749) (lf 130303739076749)) (node (lf 6375989323) (lf 100064014712886) (lf 6375989323) (lf 6375989323)) (node (lf 925801) (lf 1130525562193559572) (lf 925801) (lf 925801))) (node (node (lf 10403094675) (lf 15436177510) (lf 972859989864153110) (lf 10403094675)) (node (lf 93696104730989123407855638) (lf 119859250413626) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 122610110881943) (lf 9150666034429723279432) (lf 122610110881943) (lf 122610110881943)) (node (lf 1121531563521802424) (lf 1103503965503078436) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1269787) (lf 109958276907019) (lf 6789194543922755797030) (lf 1269787)) (node (lf 69823216705583) (lf 810742499382820908) (lf 69823216705583) (lf 69823216705583)) (node (lf 12913153249393756520526) (lf 1008923972731666518) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 3244315) (lf 16442523718) (lf 3244315) (lf 3244315))) (node (node (lf 8338730055520019054755) (lf 136348770959466) (lf 999917871512141912) (lf 8338730055520019054755)) (node (lf 12027736550504854519879) (lf 9150503893848021368884) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 108203214782563847118798886) (lf 1103473177297993736) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3260743) (lf 8781478916191355863048) (lf 3260743) (lf 3260743)))))) (node (node (node (node (node (lf 548869) (lf 3342667) (lf 909801896486158344) (lf 548869)) (node (lf 125905692565667) (lf 131950456062064) (lf 125905692565667) (lf 125905692565667)) (node (lf 57729259987013) (lf 9150539922645040398388) (lf 57729259987013) (lf 57729259987013)) (node (lf 1108016365720846502) (lf 1103483072902791176) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1400971) (lf 3506547) (lf 765688909446594572) (lf 1400971)) (node (lf 8707709974640019669132) (lf 9150548916650155622428) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14966972619) (lf 8486421110491804434490) (lf 14966972619) (lf 14966972619)) (node (lf 16175186156) (lf 137998775877654) (lf 16175186156) (lf 16175186156))) (node (node (lf 14161207443) (lf 16643981323) (lf 855768595756744730) (lf 14161207443)) (node (lf 135802102669479) (lf 12483280954) (lf 135802102669479) (lf 135802102669479)) (node (lf 9076798002144061571222) (lf 954875279644983372) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2056381) (lf 1130500274633703462) (lf 2056381) (lf 2056381))) (node (node (lf 10404224881745549475850) (lf 109959619084299) (lf 7969822193439333613606) (lf 10404224881745549475850)) (node (lf 11732696719070832541742) (lf 8043618180232095678508) (lf 11732696719070832541742) (lf 11732696719070832541742)) (node (lf 123710025195727) (lf 1117010363788755030) (lf 123710025195727) (lf 123710025195727)) (node (lf 3178785) (lf 134703731245130) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1597575) (lf 3490133) (lf 6272559594774731063308) (lf 1597575)) (node (lf 1324114369164140578) (lf 125354795368476) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 119310502109321) (lf 9150611980239078457396) (lf 119310502109321) (lf 119310502109321)) (node (lf 13282160193960349040712) (lf 1130484879725854732) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 112710479093893) (lf 112159246352395) (lf 6125012668180596998164) (lf 112710479093893)) (node (lf 1369155862660497424) (lf 1116978477548781596) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 5839167571) (lf 1008908579568877626) (lf 5839167571) (lf 5839167571)) (node (lf 2007219) (lf 1130493676758532122) (lf 2007219) (lf 2007219))) (node (node (lf 117108525670547) (lf 1116987274916986924) (lf 7231889373497756303386) (lf 117108525670547)) (node (lf 171527639580724) (lf 117661971955796) (lf 171527639580724) (lf 171527639580724)) (node (lf 12691900407449987498056) (lf 1026932873683042380) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 1729451534196801632) (lf 1130511270018580522) (lf 1729451534196801632) (lf 1729451534196801632))) (node (node (lf 18143888236565) (lf 116556688949259) (lf 7010591503803715354666) (lf 18143888236565)) (node (lf 5033730115) (lf 8043744281021662281772) (lf 5033730115) (lf 5033730115)) (node (lf 6510338081) (lf 1117012562812010586) (lf 6510338081) (lf 6510338081)) (node (lf 3457325) (lf 630578716770140168) (lf 3457325) (lf 3457325)))) (node (node (node (lf 4630683653) (lf 3162463) (lf 6051225687487578062860) (lf 4630683653)) (node (lf 90068884478223274941366282) (lf 9150395794262824747036) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 120410282221763) (lf 900819989488533558) (lf 120410282221763) (lf 120410282221763)) (node (lf 1957999) (lf 134699570216972) (lf 1957999) (lf 1957999))) (node (node (lf 1695889) (lf 85771235967004) (lf 7231862348601457147924) (lf 1695889)) (node (lf 12148170899) (lf 11543756844) (lf 12148170899) (lf 12148170899)) (node (lf 48933972369477) (lf 8855392028460266979400) (lf 48933972369477) (lf 48933972369477)) (node (lf 8523817079) (lf 134701314785312) (lf 8523817079) (lf 8523817079))) (node (node (lf 1252047979033059346) (lf 963870385144250422) (lf 91266444738592) (lf 1252047979033059346)) (node (lf 34638576050203) (lf 14630764634) (lf 34638576050203) (lf 34638576050203)) (node (lf 16711885013) (lf 8412724220483030745172) (lf 16711885013) (lf 16711885013)) (node (lf 3260681) (lf 134701986414640) (lf 3260681) (lf 3260681))) (node (node (lf 10671579287) (lf 119856096428122) (lf 882806689014251576) (lf 10671579287)) (node (lf 97926681115943860034904068) (lf 1026915281496997932) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 7181459491) (lf 1035953265735155812) (lf 7181459491) (lf 7181459491)) (node (lf 3408183) (lf 675614717875765256) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1122313) (lf 3309929) (lf 972854491231813644) (lf 1122313)) (node (lf 1351106279510409228) (lf 900805695837372444) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 129756131049668) (lf 981884782781349942) (lf 129756131049668) (lf 129756131049668)) (node (lf 16108085478) (lf 1130494775867523092) (lf 16108085478) (lf 16108085478))) (node (node (lf 270353) (lf 14228185172) (lf 765694407004733462) (lf 270353)) (node (lf 9002857885867424759956) (lf 117659958689846) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 52232775720983) (lf 1008916276150272072) (lf 52232775720983) (lf 52232775720983)) (node (lf 1117028512710705334) (lf 138004682096672) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 14564139159) (lf 1035930178205564986) (lf 7453367401470543560740) (lf 14564139159)) (node (lf 12685107373) (lf 1032298) (lf 12685107373) (lf 12685107373)) (node (lf 1126021967331868826) (lf 8265123247394833252438) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3195157) (lf 134703328313412) (lf 3195157) (lf 3195157))) (node (node (lf 2886000675) (lf 123154363039840) (lf 972885278631592004) (lf 2886000675)) (node (lf 7822338331541218279556) (lf 7822320306140008218676) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1099008066820260004) (lf 1103458883646619656) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3277119) (lf 6494019600652427411464) (lf 3277119) (lf 3277119))))) (node (node (node (node (lf 286739) (lf 3490125) (lf 1071931485487415304) (lf 286739)) (node (lf 125905692565637) (lf 136347898544139) (lf 125905692565637) (lf 125905692565637)) (node (lf 4899528713) (lf 963869284760207412) (lf 4899528713) (lf 4899528713)) (node (lf 1108016365720846502) (lf 1103489669972656136) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 42333143932933) (lf 3408249) (lf 882782497476739084) (lf 42333143932933)) (node (lf 4228259887) (lf 8412724189696705167388) (lf 4228259887) (lf 4228259887)) (node (lf 6510207049) (lf 9150539925943575281722) (lf 6510207049) (lf 6510207049)) (node (lf 16175169712) (lf 1130500273559961622) (lf 16175169712) (lf 16175169712))) (node (node (lf 1220629) (lf 1138814) (lf 84669374922778) (lf 1220629)) (node (lf 105015642742935) (lf 123158724870216) (lf 105015642742935) (lf 105015642742935)) (node (lf 1777753) (lf 8265123241897275113548) (lf 1777753) (lf 1777753)) (node (lf 137455329968316) (lf 1103489671985922086) (lf 137455329968316) (lf 137455329968316))) (node (node (lf 102815008792731) (lf 112157300195339) (lf 8191210143922015158310) (lf 102815008792731)) (node (lf 105015911309471) (lf 8412616112101741101100) (lf 105015911309471) (lf 105015911309471)) (node (lf 122610245099679) (lf 8855446081551400173658) (lf 122610245099679) (lf 122610245099679)) (node (lf 3293473) (lf 1130525566756962392) (lf 3293473) (lf 3293473)))) (node (node (node (lf 1335443) (lf 3424599) (lf 7231790286609372577804) (lf 1335443)) (node (lf 100066766635142) (lf 10470015004) (lf 100066766635142) (lf 100066766635142)) (node (lf 118760746287240) (lf 1116991671688314932) (lf 118760746287240) (lf 118760746287240)) (node (lf 1630363545429098570) (lf 1130488178260787212) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 7526974222789667537028) (lf 10470121500) (lf 7231817312605183361044) (lf 7526974222789667537028)) (node (lf 132503030833297) (lf 1116978477951549468) (lf 132503030833297) (lf 132503030833297)) (node (lf 6107586579) (lf 1116994970223198266) (lf 6107586579) (lf 6107586579)) (node (lf 2023603) (lf 1130504671874973722) (lf 2023603) (lf 2023603))) (node (node (lf 14295474325) (lf 918833289358835764) (lf 8191120065332397817882) (lf 14295474325)) (node (lf 12416639157) (lf 131955623329876) (lf 12416639157) (lf 12416639157)) (node (lf 14564384981) (lf 112158642618444) (lf 14564384981) (lf 14564384981)) (node (lf 3219847) (lf 1103500667370799146) (lf 3219847) (lf 3219847))) (node (node (lf 1279039888305635348) (lf 1008923973604081750) (lf 93465468256298) (lf 1279039888305635348)) (node (lf 15235326147) (lf 963864886713696300) (lf 15235326147) (lf 15235326147)) (node (lf 794657) (lf 9150612004428334268512) (lf 794657) (lf 794657)) (node (lf 3211569) (lf 630578719320277000) (lf 3211569) (lf 3211569)))) (node (node (node (lf 11074084997) (lf 3318163) (lf 6789095450437302304780) (lf 11074084997)) (node (lf 94569476931722) (lf 8855256896282189807644) (lf 94569476931722) (lf 94569476931722)) (node (lf 981896882577490058) (lf 918834386655871030) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 69826572574823) (lf 1103503963892465676) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1695879) (lf 85771236130844) (lf 828743699994705940) (lf 1695879)) (node (lf 12550824099) (lf 117659824472116) (lf 12550824099) (lf 12550824099)) (node (lf 1531270608053633044) (lf 963880278534307912) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 8523800679) (lf 138001057775648) (lf 8523800679) (lf 8523800679))) (node (node (lf 14429642899) (lf 100064887128118) (lf 107759119400992) (lf 14429642899)) (node (lf 105016045559979) (lf 131956428636256) (lf 105016045559979) (lf 105016045559979)) (node (lf 16711885001) (lf 1008922873220038740) (lf 16711885001) (lf 16711885001)) (node (lf 3195149) (lf 1130522266074546232) (lf 3195149) (lf 3195149))) (node (node (lf 14966579351) (lf 119855828156506) (lf 909828286778523704) (lf 14966579351)) (node (lf 125907840311491) (lf 9150666019036560490540) (lf 125907840311491) (lf 125907840311491)) (node (lf 15504007363) (lf 9150666049822886068324) (lf 15504007363) (lf 15504007363)) (node (lf 3277113) (lf 7453178234893030866952) (lf 3277113) (lf 3277113)))) (node (node (node (lf 145140366778372) (lf 3441003) (lf 7231862344203410636812) (lf 145140366778372)) (node (lf 103915460059277) (lf 8412634117704157593628) (lf 103915460059277) (lf 103915460059277)) (node (lf 129756131000460) (lf 1008906380545622070) (lf 129756131000460) (lf 129756131000460)) (node (lf 16040902862) (lf 1103486372243030036) (lf 16040902862) (lf 16040902862))) (node (node (lf 11879456905) (lf 14630871130) (lf 8191210135125922136086) (lf 11879456905)) (node (lf 34638441930791) (lf 126456051843126) (lf 34638441930791) (lf 34638441930791)) (node (lf 65427317907527) (lf 1035937872572366920) (lf 65427317907527) (lf 65427317907527)) (node (lf 8121032761) (lf 1130504672546062372) (lf 8121032761) (lf 8121032761))) (node (node (lf 14564139145) (lf 102263037575179) (lf 90166933372964) (lf 14564139145)) (node (lf 1548445) (lf 7379508371979579588652) (lf 1548445) (lf 1548445)) (node (lf 1826911) (lf 9150566962934502342742) (lf 1826911) (lf 1826911)) (node (lf 3211543) (lf 138001863475268) (lf 3211543) (lf 3211543))) (node (node (lf 12013838499) (lf 1080989262411497483) (lf 118754235842630) (lf 12013838499)) (node (lf 8412670172896167501956) (lf 9150485879449511854132) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1892455) (lf 1103464381204840456) (lf 1892455) (lf 1892455)) (node (lf 3178821) (lf 792708305905909768) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1106053) (lf 3244369) (lf 8781623031379431981064) (lf 1106053)) (node (lf 1026915284114751620) (lf 100066027552796) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5973286981) (lf 981883683269722164) (lf 5973286981) (lf 5973286981)) (node (lf 66528037642343) (lf 1130514566271811592) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 81000834017446539126980612) (lf 3539321) (lf 8781532961585907662860) (lf 81000834017446539126980612)) (node (lf 7449468971) (lf 9150593952646429409308) (lf 7449468971) (lf 7449468971)) (node (lf 7584096333) (lf 963872581952913466) (lf 7584096333) (lf 7584096333)) (node (lf 811091) (lf 1130514567211335702) (lf 811091) (lf 811091))) (node (node (lf 46732801122309) (lf 900814492802809900) (lf 6272640667264605274138) (lf 46732801122309)) (node (lf 7010591510958326464662) (lf 131954818023496) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332287348809) (lf 8486511192379956658252) (lf 53332287348809) (lf 53332287348809)) (node (lf 69826438225983) (lf 1130522264866586662) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 120409073901723) (lf 1117004867103031372) (lf 999890383050162214) (lf 120409073901723)) (node (lf 12819308721) (lf 8265060173910305767468) (lf 12819308721) (lf 12819308721)) (node (lf 1008928926708908190) (lf 1035947768177016922) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3227943) (lf 1130534362850115672) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1089541) (lf 3277145) (lf 8191020978444014092300) (lf 1089541)) (node (lf 1035927981061849222) (lf 9150359765465805717532) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 58829979639883) (lf 1116991672091082804) (lf 58829979639883) (lf 58829979639883)) (node (lf 13355938164155175485482) (lf 1130493675819008012) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 385041) (lf 837755301926486044) (lf 747678904554356756) (lf 385041)) (node (lf 3691421747) (lf 116559775957036) (lf 3691421747) (lf 3691421747)) (node (lf 14295916691) (lf 1116994970625966138) (lf 14295916691) (lf 14295916691)) (node (lf 1859795) (lf 1130514567479771162) (lf 1859795) (lf 1859795))) (node (node (lf 99516339626117) (lf 963869282075574283) (lf 828747000811290650) (lf 99516339626117)) (node (lf 16711622839) (lf 123159664394326) (lf 16711622839) (lf 16711622839)) (node (lf 136903762043081) (lf 8265105231896812109908) (lf 136903762043081) (lf 136903762043081)) (node (lf 3318163) (lf 1130534359763107882) (lf 3318163) (lf 3318163))) (node (node (lf 103914386186389) (lf 1117010364392734806) (lf 882802288686039088) (lf 103914386186389)) (node (lf 1613893) (lf 981879285223211052) (lf 1613893) (lf 1613893)) (node (lf 15101313240) (lf 9150621011627589025888) (lf 15101313240) (lf 15101313240)) (node (lf 3326257) (lf 666607513789169672) (lf 3326257) (lf 3326257)))) (node (node (node (lf 13221601413) (lf 3391845) (lf 7969687071156861091852) (lf 13221601413)) (node (lf 1417261) (lf 9150422815860589019164) (lf 1417261) (lf 1417261)) (node (lf 5167996941) (lf 9150539923744552026166) (lf 5167996941) (lf 5167996941)) (node (lf 69826438324327) (lf 1130485979774369812) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1140957193) (lf 12214919222) (lf 972858890352525332) (lf 1140957193)) (node (lf 1387139475112869908) (lf 126455917625396) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 119311307415701) (lf 981894677043822664) (lf 119311307415701) (lf 119311307415701)) (node (lf 7986798647) (lf 16844898336) (lf 7986798647) (lf 7986798647))) (node (node (lf 100615985488019) (lf 900822184887795723) (lf 130849266532384) (lf 100615985488019)) (node (lf 102816351084699) (lf 131956697071716) (lf 102816351084699) (lf 102816351084699)) (node (lf 1558297154224275530) (lf 8855473099850629562452) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3326221) (lf 1130511271360757822) (lf 3326221) (lf 3326221))) (node (node (lf 1297089471455658000) (lf 1035951068658057312) (lf 8781650079365475319864) (lf 1297089471455658000)) (node (lf 112713432342661) (lf 8264961099116549947444) (lf 112713432342661) (lf 112713432342661)) (node (lf 57731139018789) (lf 126452293779558) (lf 57731139018789) (lf 57731139018789)) (node (lf 3391803) (lf 828737101985218568) (lf 3391803) (lf 3391803)))) (node (node (node (lf 900799099506311300) (lf 3162479) (lf 738667311682322444) (lf 900799099506311300)) (node (lf 130304007577765) (lf 918820094346887196) (lf 130304007577765) (lf 130304007577765)) (node (lf 778319) (lf 1035927978309894198) (lf 778319) (lf 778319)) (node (lf 925807) (lf 1130514567077117972) (lf 925807) (lf 925807))) (node (node (lf 1812111379) (lf 15301959780) (lf 999881586957139990) (lf 1812111379)) (node (lf 34638307581975) (lf 12214845494) (lf 34638307581975) (lf 34638307581975)) (node (lf 103367511405016791359471638) (lf 1080973869248757832) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 136905708437720) (lf 137999715713060) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 972878684649324680) (lf 981894679258415176) (lf 7010528451209908797478) (lf 972878684649324680)) (node (lf 1564735) (lf 8412526040109193527340) (lf 1564735) (lf 1564735)) (node (lf 52232909938767) (lf 1008923971389489238) (lf 52232909938767) (lf 52232909938767)) (node (lf 3326231) (lf 134704670638150) (lf 3326231) (lf 3326231))) (node (node (lf 15235080355) (lf 131948912394251) (lf 972888577166475338) (lf 15235080355)) (node (lf 12027664488512367419458) (lf 8412634130898297126964) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 57731273252903) (lf 137997836353544) (lf 57731273252903) (lf 57731273252903)) (node (lf 3162439) (lf 828737102924939272) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1597573) (lf 3375445) (lf 5682263784414951669772) (lf 1597573)) (node (lf 1368103) (lf 116558702215196) (lf 1368103) (lf 1368103)) (node (lf 57729259970569) (lf 8855446060660679245876) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129454227529) (lf 134699302060040) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 95118293082253) (lf 3383707) (lf 972854492306014220) (lf 95118293082253)) (node (lf 1450033) (lf 1026906485403975708) (lf 1450033) (lf 1450033)) (node (lf 12396716463577138528272) (lf 981886980462428218) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 2023669) (lf 137998776467478) (lf 2023669) (lf 2023669))) (node (node (lf 10537312403) (lf 1035922481624170540) (lf 747682207518474266) (lf 10537312403)) (node (lf 9076653869361651826838) (lf 123158993305676) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 66526963769429) (lf 1008918475173527628) (lf 66526963769429) (lf 66526963769429)) (node (lf 1040481) (lf 1130500274902138922) (lf 1040481) (lf 1040481))) (node (node (lf 8043618172539944263818) (lf 116555346771979) (lf 972868785957175334) (lf 8043618172539944263818)) (node (lf 12752191664) (lf 918828890439909420) (lf 12752191664) (lf 12752191664)) (node (lf 6510338137) (lf 1117012562409242714) (lf 6510338137) (lf 6510338137)) (node (lf 3244331) (lf 138004682096744) (lf 3244331) (lf 3244331)))) (node (node (node (lf 4630585349) (lf 3440987) (lf 675616912067182604) (lf 4630585349)) (node (lf 58827831877675) (lf 7527082315773431414812) (lf 58827831877675) (lf 58827831877675)) (node (lf 99740291233317385855918090) (lf 837769593363054646) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 15906676941) (lf 1130500272888872972) (lf 15906676941) (lf 15906676941))) (node (node (lf 1216014783430656010) (lf 963856091224653852) (lf 882786895388737556) (lf 1216014783430656010)) (node (lf 3691405347) (lf 126455380754476) (lf 3691405347) (lf 3691405347)) (node (lf 14698569923) (lf 918844283602698312) (lf 14698569923) (lf 14698569923)) (node (lf 2040053) (lf 137999044902938) (lf 2040053) (lf 2040053))) (node (node (lf 1237015) (lf 1116991672963498036) (lf 84669375234074) (lf 1237015)) (node (lf 16711622837) (lf 123159932829786) (lf 16711622837) (lf 16711622837)) (node (lf 136904298930389) (lf 8265123246295321624660) (lf 136904298930389) (lf 136904298930389)) (node (lf 3383707) (lf 1130514568956166192) (lf 3383707) (lf 3383707))) (node (node (lf 103364630364308) (lf 1008926172627337306) (lf 972874283515314224) (lf 103364630364308)) (node (lf 55531042054213) (lf 9150593961442522431532) (lf 55531042054213) (lf 55531042054213)) (node (lf 7181475939) (lf 123153758896224) (lf 7181475939) (lf 7181475939)) (node (lf 3473717) (lf 666607518621007880) (lf 3473717) (lf 3473717)))) (node (node (node (lf 7231862348606289805445) (lf 3539301) (lf 828739301008474124) (lf 7231862348606289805445)) (node (lf 26941055082509) (lf 8265042150715703230492) (lf 26941055082509) (lf 26941055082509)) (node (lf 130305886871749) (lf 9150548930943806783542) (lf 130305886871749) (lf 130305886871749)) (node (lf 69826438291535) (lf 137998641659924) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 2214731785) (lf 13422878792) (lf 693636812966674454) (lf 2214731785)) (node (lf 99517816152213) (lf 12080627764) (lf 99517816152213) (lf 99517816152213)) (node (lf 1098995421161226388) (lf 8486511190180933402696) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16712130743) (lf 134705073340448) (lf 16712130743) (lf 16712130743))) (node (node (lf 12416376981) (lf 981886982677020730) (lf 8191120070829955956772) (lf 12416376981)) (node (lf 9224218816401005428890) (lf 136354877866086) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 122610245066955) (lf 116556689129556) (lf 122610245066955) (lf 122610245066955)) (node (lf 3260687) (lf 1103503967247908926) (lf 3260687) (lf 3260687))) (node (node (lf 1297089471455658000) (lf 1080987065200279648) (lf 972885277557702724) (lf 1297089471455658000)) (node (lf 117111747289221) (lf 819754096684089396) (lf 117111747289221) (lf 117111747289221)) (node (lf 1603338648727093284) (lf 1117024657037197418) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3522875) (lf 74773770272776) (lf 3522875) (lf 3522875)))) (node (node (node (lf 352267) (lf 3359091) (lf 8781397853597086302220) (lf 352267)) (node (lf 6936768500368374268044) (lf 954848891365916700) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 7449731147) (lf 9150666024534118629430) (lf 7449731147) (lf 7449731147)) (node (lf 7584161841) (lf 134700107366420) (lf 7584161841) (lf 7584161841))) (node (node (lf 12013707411) (lf 1138794) (lf 1071939182069088278) (lf 12013707411)) (node (lf 101717107957927) (lf 123157785346106) (lf 101717107957927) (lf 101717107957927)) (node (lf 122609976631447) (lf 1080973870188331080) (lf 122609976631447) (lf 122609976631447)) (node (lf 136905573990584) (lf 1130525563267301412) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 32437539397651) (lf 109960491778120) (lf 7010591501604692099110) (lf 32437539397651)) (node (lf 1432179320012849198) (lf 8043600165833586163756) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 12913288357932669026382) (lf 1026938371241181270) (lf 12913288357932669026382) (lf 12913288357932669026382)) (node (lf 3277083) (lf 16845176902) (lf 3277083) (lf 3277083))) (node (node (lf 1351717) (lf 9329164394) (lf 1071978764487688286) (lf 1351717)) (node (lf 12027736550504854511682) (lf 918833288486420532) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 108203214755541699262988326) (lf 1130494775062216712) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3293511) (lf 855758700689211400) (lf 3293511) (lf 3293511)))))))
set_option maxRecDepth 524288 in
private def p42000 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa4c03f81d1039a3e747509299017e1d74399879725520bcc1cb8f54a613039c77353078e6a1dcc0a15305a53e3c7497980830476095c38387050e060a7c1408255005e4b1c760807d260a4c0c0728ee6a60b1c0c979808304aa009497384712532034c0e88f9ca6070a349525301845e0bb40a1529fa5e608ec13a8f4904da3cdc145807f04ae4a7a95dd2bb0f294bfe0ae8e82a5fb0c041d052fb807601a297cc8990f294bde19a83a0a5e74bcc06492f8a5e7395477380d900f61c1c9798f3725ee4be406681d1039a07247ce8ea11d8207040d480f925324b2405f82931e3a08bc17681430eda1dbc395872f0f0e1dec0eb8189030e15cc1208aa8a5f308ec7738e5504ae1c0c1c882ed25f206940d492d31d814be606c807b03aa1e1c3c4872b0e5e1db43a780930006010401c81431d06388c0ae8ea0a5ef1c1c382823b25e60a1c79b8e551dce036403d92e7004a00bc0f592c71e3a3b0414981a925be395411d8ee7005e4b1c76081a925e63cdc3838705050e07ac78e82930066036403d870101a207440e684511f3a3a847c5929901f24a1e2aa9286a5eb226c3bd52f384764bb4381826904aa00bc9638f030476095c72a80431dce036403d8ec10352024c978c74f0e5e4bbe3c481d4a5db1c1c38292eb8e060a1414492e9810e4ba2973c23b0e0e1c1438180c105564b9c142828925d307b412a52e784760aac7a49295018e030412b87070e02028c22683a11f160c040408f1d051a4a7a90ec4530e0211847c08f7308ea0e9420192e31f3a121c2cb859b0b3a138c90e52e591321fda971c475017e1d643ae872b0e66204c3fd849d0ae20fda970c77b25ab226c3ad528783121dec3978ac38eb602fa11dcac325663cdc7739287018a07440e681c91f3a3a847609299253a039c07c807f0e061c0496480bf047608f46588187193e1de42b9872b259b1e1c0eb52c981f24b32943cee725921c1c94392d507414b5e383928aa50f4acc79b92cb250e0c3c78e829303ce0bb477392d701aa4b8296bd2b31e6e4b2c943830f1e3a0a4c0f382ed1dce4b5c97048b78e0e1c0c04180850382231c11f88b6a5c3088c0ea879511321e1a96fc0d308e24b760ea92db817e4b669508786a5af4a1c773870701b2037c72a8e230106012c10e80ad255b05740df5287a5924b2c1768ee70e0e3a841d0928702861db43958787255a4b560d292d31d824a740d480ed1ca94b4e381870125a302140cf529da53a06a40418e54a5971c0c1c852978d6a1aa40318065063a4a5a964d2c9072e3d22964d2b31e6e2b0c12c8f0304b6395402a808305160cec38187011dce4b2471192cb034a02b40629295033e0bb418183011d823a8478e80f92587079c96152cf81f202fc966c7590eb61d74395872f0e661e1c3bd877103ae06242b88144a5970a2c03f92c4a5930154041870701d6084c056802f02d206fc963c1c925054b1607281d50f0e1e2c3c6872b0e661cd43ac87450f6602fc0388491054d4b0e0a1822325831dcc43c8798a57f050c03492bd8eda4aee44c8740a5731e2495bc89b0ecd4ad644f887ea5671c0c958c08704a14a1e07980f9250d48ae044922aa55f1cdc3cd486d913a21b2956c0e703a94a9e3cd80bf0e6e1d8210ec7030e024a9a10ac215003a0872955c085254d4aa60f38222a54f040c0d152a5854202fc951c7ad254322643ac529f81d20a843d6872b0eb202fc23a8f80a53b06940d381a91d06395494dc05301594a662408f80a52f1c0c066839095872b0c55dcac50e362b1a55cc7010d661aa45638abb0af215cc55c8abd0a6a141a94ac703252703141c8529180ca4a3e0f5822ea51b01849464ac38e0a1aa43508f9f0df20e5c7a486890d022b0a946c70700ee05bc945c0ef07414a2600f803304254a1e9418ec0a50b2f4c38e8bcea5071c0c3809281810a068a93fc6c307a61362934d2690fa949f60fa81f70d7949ee1b7924ea4f3055418e47bb913a1eea93ac6c524e949de36a83f509e949d616082e6a4e71b7c35f83370df549c60f88034a4df0da4096926c8f8b227c3e2526d8d7e0b0c19f82e6a4d71b0c258852f025e136a934c89f0f71220e25484cc9077220c34e48239122208a39fc73f1076155a933c3970d1949962a685b8a4c7210c42987dca4c3207c92fc89f1075497635f86f6a4b71a7441f88911105496627a881f1057227c41552578e060d6c1ae82cf049d1ef644887bca4ab0d041cd52538562034a928c4ab0ab1493e05081c0a49b0dbc387524b8c7e0f7423352498a26491e25384caa48b006c01883e6a48748ec920c08703da093a91fd237081a402291ec2a30f2a22643d6435f8e060d9c1af523b8e060d7a3f0c8990fc148e61b6870ea46f1084205900ca46b1ff4919c8790ee548c61b282c305c948be06580cf006907c60f781f10d7948b60448e1d2457121c22852298dba1642913c687244b122c06946fd8db61bf2911c4730941211e44c88468dff152437f52218d7e1bfa90fc06101de01da90ec3f72437127490cc7f7242f226440952158242081401a450b8a161ab428245959c2e155470e45918b2a03442c852138422082401a52118c861acc352920f86ea1c3a42bc89d10ad483635986a52417190c38752098d761ab40e381c90635481e21a855ca40b12d425b8034a40715c4900c4ab0aad) (q (ReplayFast.packedGroup 6 0x4eae3918dbe843b071c10e53a7810a1c0438193a6a75302143808703007200ec7228e71274f03f40da81a0a74b0af41bd834a8ecf1d9c44d8742a7473aac3158eb68b2b16546f953a18d1e19aa55ccab9053e2b029cfc28b051a3c129cec48b0b2d1cf67998f2b0e7a3e5a9cdc3a900294e662408f10a72f1c0c0e6830307214e560759356a71f03f49634ab98e0e0d049c881c9039a07449c781bf025e05b42d98ab7158a2ae455e851f1f1d4e3e9c780d1018a03249ca929b272e4e640d48ab91dc14e6655c8ebaa72f2ae4728529b818a032494d53958e021c149c980ad0166007c02b845108cd4e4e9c993951c4e069c7175395835a06a472d53939cbe3a940d58e32a7231c0c9c4538f94721c6c51b538d8cce19bc33884711c7d4e2e1708212a7130cd41c8537785724dda983c33b0425197e983875f0f3202fc32f822a8f8f091c399c0bf25aa1e72395c291017e1d7439987970eb21cac3d69337260617bc3e38b670c9e0a9a9c3c0870e06094412b9302a70b079c2fd822aa7074aa411485fb1e554e0605f937fa6324aa29bec88b0f2d4dee3c5937591161d12987c23b05221cbc23c9375265e4c3c0e6821d1d523b240af8e67034e4b72997c70300f201f403f8ea91e0a0724997537581ca3b22992d3750e02051427181dd0b3a164478c84f11e214c563158f12a61f1cbc11d847905221c0c9878f05010e094412a8257005e3b2496380e51d5201f498a530f8e5e3a2c9ba823b08f20a4403f8ec901ca02fc3ac872b0f0e4dec1769295264a4c2c71d825704b2020c7748055261e02b29bdc07f08f24c5a9bcc0bf2636052a9bac0f301f24dd29bbc2d524d20d2a3eac89f0fa94dd69638ea8a6e703441c84c7998fa31e43278c72a6e33c4c2fd8f74a6df226c3a7536d85da4aa29b5cea926d317ec75a52b58d3a4ad442a53678e2236829b2c64f0c9236829b1c05501594d8644d879ca6334c643cb535f8c96366a91ecf131c2e4cdc070923ca6bb06a405f809526b71d6444c874ca6b3015c05853578106012c05653558c962a929a9c703195a192c65453518e0e4ab29a7c039269201b4112874100261cac3fb83f8a69b11fc2418f748e6f4d3499b879b26921cdc70b87ff26694d3678983a9267d4d2e400873b817e1cec3b153498f2a1e6c39587370e821ffc98653478e664d163ae80bea68703a414892fd1e56380c2419341817e1d643ae872b0e661d043fd930da61a01b299fc0bf07f21d7499ec88b0ff54cee1368250a673078412a533783ce089299ac3a907f14cce1d484f107fd4cc62fd83f8a65f4a0c996c02f04a94cae38182232552078412a8f1ea653120c79e53278c560ea42aa8440843b021410e532580fe096c06d930a8e7b03cc07c92c71d551cbe11d873d0e5e2b02991c0e1017e1d643ae872b0e661d043b8932180d24c4e00181429c7f4c4c05f4b0181f24c5a578c7330ee2050a397d2ed2566019438387030e020c041c8822f019203440e881c9006607840f581c108a22bc43978ecd1d5a38fc7768f1f1e8a3cfc0d4855504ba28c2397d2fd16024c84397825904b638da990c2911db2392c75b8f8501ca06a424292ce96031c1c0e087011c7a3bac7558ecb1e5a3ccc12f81a90aaa28c2578c1cd01924acc5788e8c8e7b019439e81eb16022b0298fd31b017d4c5e98b80bea63b222c3b8531b8ee24c66445875ca62f4c1c3af5315817e19ec989c761054a4c4639b87b4a61b001c1fc530b85224a9297ec07d00fe3aaa979c65716f14b9e44c876ca54300f406f929f80d24a1e05f8bb3a5421d0239ec73d17653e5e278814a97671c1c1d08b4180ca2c06180822e8eff21e43bf472f852e01fc380847f0c562ecc123879d0e5e1d6c05f80e51d4a15547704af1805e4b1c019870101a207440e684511d1e3a247428e971d360964315855517651cf6383823b25fa1cf2560c70707411f1e381823f160e195c580473d805e4b1c019801d0e0e1c1404187350502087c381870106ee4a541c880ad01a207440e681a508a20e84191873d1d1e3a347438e9b1d120a4403f87c68e7b1c1c38282811f2e2b04315873d15e12b0614b807f1e7e3be476c8f850f8f0964072848525491cf638187010c562b045818b4116ce0af436982fb0f8e1cf43eb834b0aaa3bfc12c8f449f2f3b2c78f8eab1e663cb4072829100fa03e424292868e6b1c0c7cb423b8e0e1c14381823b25e6020c94f93050e6a0a047cbc1f304a91cd6982806525e6020c11d87030e021cd41c882ad01a207440e4822f1f3a3b0401984511f1615545a1871d168d1cd69828ee7072e0c3c75082ed261a050c3b6872b0f0e039c9888ec125e64b9c94f806526163dcc02b87730e6a1ff435a87070d420b9438081dd03aa16742d585a7034a069c7cb8f9d1d06135c0e885970b22121c09e847109c63e047c5802f075208c42f783fea6230724969930f834a0752986c0f301f24b1c760530b9e064c2c986804b00ed4c3698580491dce039c7aa8e2300d2106c3a38b1b0e6a1f3c38d832aa6173a8477387011f024c2c7cb85390a9616447ce85a709e22cda985c6b30d52143c2d584e90b72142459b5305a53e3c0c78e81e325e6020c973823b0e064c147a4826b1e6e01fc149930926160e44176839704461e5c44592970eba034c23880bea61708ec979826b1e6e) (ReplayFast.packedGroup 6 0x513e14a8f58846f50440a092c3039607247b08ee11e66037c03f8295046e02fca18c7590eba226444587870ee250aa11bc1cb08ea3dea0a0d2c31cae072c0e480d1019a032438082ed28623c647b08ee12822037c799807f052a513c77f803d03ca4a84034874111321fdc394945d1f0a11447bd803307460eac11b80151ed617bc0a0840907f5517623d8f7aa863395c0e480d101921c043819431282e3c34764939928a6515c78293af04aa095c0178033034211440d28f1301024bbc44d874f012638eca0e8f07051e4a92a2bce5728a64e640e48f0d282e01fc14a80bf0eb222643a08f1b084a01aaa29c039007638ec9d38e66a86311dc0e494310fee22643a09453007a515ca2d8ed2a8af514c01e94310fee22643a0941128ae3b2ca2dc0df00d1516614e8f36a8af50c43fd888b0eba01fc14a945581c602faa29d4310ff6222c3ae82ed0392513ca298ef11d8a01fc14a80df017d514ea08944f1dd550c6a18941105da072406880cd01921c04381822f005e00cc0d08451034a3b647ad8f2d01be01fc14a92dca8a31e1c0ea5431a8220bb49e281c9010250c43158f231d960a74a2792a11dd5513e066928ea8630bb496180cd2862513c2f79333251e3bdaa27c0d1019a08dc33781eb1e0550c6040941125860724068944f0cde0204a0885ef26663d6476b94311e55513e7b28ee71e6e50c614a92a0a587395c9e281cb039208747458e871d223a6ca0880df285e3a3403f8295017e1d643ae889911161d043fd92c305da513c74b862b28623a82a27c0d1019a032438084511d2a00cc1d183ab046e3a4c2f7944d88120fe2961c21d03963a6ca1781c91d22395c74594111d1a0a5474380df00fe02fc3af88790fce1d7444587fb0eb222643a094312585512e2f78230a863034433785ef1d2a3a7c20a930ca673169c25152c3a8723a8272bc1cb0392087472b92c31d0e3a4474d80df053250bca259431017e1d74445879701921c0c954822326723a32a25c1c9287b1c1c1ce52c3a58650f406f80e91d9950f672b943d28930a6495f544581921c0c9548223287f4ce476552bfa642213c3cd8223001e001495f52c39cae072c0648703287a0a64961943f2642213c3cd92a904464ce479953218e921dd499052c3a87a0a6472b80df01ae38cc9d3941d1cbe3b2c07a92c2a87f50f414c8e5701a250fc43c875f0f32088c114800b0bde02fc3379441890a4a62a1fd43d1cae08740e486b50d52087c1909441287e511457b5447a63208a2a22c6a9043e034435887171dce510e305866ea883395c10e81c90d6a1aa410f83210e022ba2a1ece57043a072435a86a9043e0c840e580c90e021c0c9d48ed31ec2037c03487410e8a1d1c44c888b10f21db43c5943f0286052463380f30aea50f2a1fc78d0ee603243808703028605240798571287b0684a1dc1a503ad50e638b8384a86f1d7ca1ac8790fcd50b6765940f1d8950ae06487010e06050c0ea80f32859395ea158e56a867169c96cc0bf25b2077272bc1c90e0e0e7410e8e571c5600e40e58e9b285e072474882991d0e037ca18929e9caf08740e58e9b285e072474882991d0e037ca1880bf0eb222643a093a725f6395aa18c07f00f63a34a0e8e2aa85f120474a542b83920324380870305ee4ea476980df00d21d043a1889911361d643b6874f285602ec14682931e723c8c9d7941d04aa095c722802f012650b60d281a0a85707240e58f61285639c407a814509e23d62a15c1c91da6037c0e58f61274e391403d942988ee02faa13cf3905ee3a3aa12c1d51d89508e38193aca5d34c743be52d5802a02fc96a872c8f43213c3d04eed8e063bb49748f1ea8435084760540f83da503aa10c3471e6d1fce44587f2a83f07b414248018fd62002a0ec0830e0609ac128535ba6b602faa0dc05504da50660f68212a5c30d1c05f92e1030d485e05f84a3242e1d623b3c03b01be069c03587670231505e06f8ec8a82b03dc07a8ea9043a3a2aa09cf1f068e3ce2a08c0870e6939060d281a926c63902a07c703010e09a4129540da6f60752a05cec91c76502606f81d500724ffe9ff878c968307ac5a0540783d6084aa02c6b10d52182aa01c347030d4ff606b93fca80300e401d8e631c4e4d8c73653ff80d621e43a353fd812601ac9fdd3750ea14fe607c8142a7ef0d1c12253f58e46339a9f9c5711b614fc603f8244a7df19949f6c7050d0d4fae94180fd03894f3e04287070e021c0c00d805900aa4f3a9f4c21d0d6a1aa40b8938f06351f5e44e87d6a7cf037c0ea814327cb4c743c553dd8e024f729f1c7fb07f14f8627185911d754f7e40e87eb0ead4f762dc8590a7b7058c6f95363810603b413a9362a7b31c6c618473b8e7620729ebce9b0e2e3a829ead3ab1bc54f4e05f8bb3976601aa9e8c01b00964f3e0e281a0a5b74b6c0ed53cd8e0e05a41cd53cb8e0e057c1cd419f810a1c0438181a3033e1c1c017801b01fa084c13a81c4907b227441e53c98ec202fa9e3ceb1043a3a429e2cb67278a0d049e34821913a20829e2cb67278a4f1e38d8b64a78b2d9c35086a90df6153438f8b4ca7870ae416b53c185720d2a9dfc71b16cd4ef62288f5aa777095479153b98e064aa411193391d554ede3388666a76b1c846f053b385720b529d8cf5b08fe3d929d7c0850e0609429d6c1c90721))) (q (ReplayFast.packedGroup 6 0x155431593669d9f0504742807d01a2032438084511d2a0e8c1d585fb1d2610241fc87fb11161d7473ec0bf01be3a1a3aac6b10d521c0c3078ca8854308dc0e78e8b0e560744748829901a20a8411285ef0cde3a842fd8e948e57032438181e103ce095474642a183a21c1c1ce81cf046e3a1c06f81411d0a01f474581d11d220a643cd884f0ec202fc3cb888b0fca1e7c3aa80d10d621aa41508e8d03ce0d1c1c1824b0cb6510c75042a18282073c742807d1d0e037c064870304a2507412b92c31c5508de11b82a10e560a6417b8e7d2446035c76794451c661e5ca0e888b1d961f94a32522385ee5122767c37728793b36a1b80be9cfb0504752472b846e3b4c11b889d1dc20a84068872b051a0a4c14d8ecd1d963b9c95982ad0cd51cae0a08ea500fa034406487031cfa0bcc76783971d9a03843958ee70cde19ac2f78671054e1ec44458797044a4cdca1f472b9d9a12149c3872b1d9522760e88ed291032274440869c9cfb511472dc79b109e1dd49fc47b583ce0d1c3d9c25704891946445877127f10a8676482378282034406487070e021c0c06f922303a208dc7548f1927320a843288f1d0f663c1412a941d006638ec0e0845103523c4c2aa8a228f674cbc14b80bf0eb21d7444c888b0f0e1dc499246519e32034406487030cd60ab412885b51e0a169c55e8aff047e2d32150d223046e03443828f0715824e84987423783a2037c11b86510f161e3444588790e8a1dc43cb875f0f6601a4001814505423d142788f3c854300e40028001006e037c14682a1034a4b12328c23703a2037c0ee81d5034a1ed43b68773113221e43a087ad0ebe1e6403480370002001401c8e5b0543034406280c9051a0a8415380bf044a095c3388651015a19ac72a4e5b8b4e3d123dac0df03aa07743838237074207440a08e5b00fa03e473e81450f621ed4964888b109e3d143a28761051a01c424780be9cb73aec2d192c91d72051407a816d1cb539f60d281d101f2069c0d4814525923d147288e7d051a0a84a0ac25725354b2638085711c8315d45a34237846e0bcc0e880df072e3d447208eef28c61d14445878b1caf169c0ee4e4182823abc03e80df281e390479092c9052650a211bc0df0282505c11b94151d5a3a9ca07945d1d5508dea0b80df00fa03e49fc93e70eda1dcc0d4889910f21d043af879928c608dc72b5463807a01a211bc0df046e38dca078e3d28bb0a4c95f522381be05049119463282e519c7588f3901f24fe49f3876d034a06a444c945d1c8a1d040359363007a3bc2a33d22328c6037ca245463a44604fc0a081d301be3aa478680f927f2518c9f387711c7606940d3888b1cce1f9494d94671e0a51a614a9465868e0dfa911c13f0282074c06f92231d523c3403e80f905e23c2ca318e3b28ca06940d38e672536095ca338f05052a0d1ca1e93631dd205b401e81e51e2e09143cf879d1116226c3a287710f1201ac0a2851703b9519e12b941d04da3c1c774828f007a0a8403493750f615196a318e3b02823aa406f80c90e060754a13878d06f20d1c43c8f050f660944a0e825705423c1aa31c1411d5201f406f80c90e0606a40ea94270f1a0d1c43c8f050ea6094412b80390125509e07c807d28ae061a911c13f0282074c06f87070e020bdc758807d01f2509c0d281bf03820754029839d0f161e34a0e888b10f23c8c3a287710ebe20641498145017e138c2c8859d244601ac1f98f58a4470314064803d007e3bc47ab827501620acc22984610ce2488c7ad542782820bdc758807d2776037c09f80c501925174a2f8037007200f401f8e451de23d5c05680af26c6095c23094271eb60a3423992a4a8c34a1c038545f82823ac407c807d01be0344064870100d61d0444c8729002a0e8c2288f5b07523d629ddc0c90e0607840f393baa8bb103c7ac54578e021df43bd888b11361dc43c4814503ae514e271859d0b2150c60b685b8a58700e4961541581be050406881e3257e4c8414d884f1d821e6ca0a541781be0a3495f5415844e4ca62f7866ea58706a40494e5f9e6e503c7814e5781a23bb40f38293017e08ac99485ef0cde3d2211bc0df01a24afc034828d05260a6c002803d1dda089ca0e85ef0cde3cda0a0c0d101921c0438181cb1cae4b0c0a082371e323b24a2b8f05275e095412b802f0066068422881a51e260204a29941703aa4f9c3c6941510f2399c3a993a7012638ea11bd2c303960874a088237286211dc72f54318d521acc03f8ecb1e5613c428685b50b4e26b272fc23728224b0c0e581c9043a397c7918ecb01be5174a1880bea8bb504476586a90e061acc2da850d1e56169c2788d7d06fa3252a18d2c328223b2c06f81412861397e07181412586072472f80032752050c14a931e9cbf038c11b81412586072406880cd01921c043818e5f034200bc01880f308a2050c3b988790ebe1ff405f829504623d6c2f793331eb1509614a828b1e71397e11b92c3278a072c0e4821d0d521c0c359942501c6397c05f829504823b4c2da850d1eb250ae2d384f11929397e0a092c30eb21d7444c888b0f0e1dc40a180f5285638cc9d38e5ea84b06949e281c90e0e022c06b81c528ba095c11e825d017e1d6444c8787284a0e6c0f593cf2715517606b823702824b0c0e480930ea21d3c445889b0ee21d6c0a480bf09e2) (q (ReplayFast.packedGroup 6 0x4f5c0d48e89028a13c4728936325423bfa744ce2b26c6518c74453d7a8d63a1c9dec4f1028939c60d28ec508ea4b24a1b8141046e504497e8f231eca3b4c14b81a7035202fc7388e450eb64d8c94d889b1de2095c396879d27793b1623a92c9028208dca0892fd28b202fc76294788b074bf438087030b06328c0c680f927ad160ea1083471d1a3ccc38b84f10b0551e623a92c9046e050406880cd01921c04a3c845128be0eac7594ec5828208dca0892fd08ea4b24a2c80bf0eb222643c38ec5291a3b140a0823728224bf423a92c928b202fc3ad889b0ef60d1ca408186a91b0754765548788a61132775cecb034e39a2762cec5028208dca0892fd08ea4b24a2c80bf0eb6226c3bd8eeb068e0634a40c011081e521a775c1a5028208dca0892fd08ea4b24a2c80bf0eb222643a094371d96103c0d48e3d26c63baca0ac03d00d53b160d28141046e504497e84752592516405f875f10f21f9c3ad889b0f3a50dc14f818329023b14a468005007a50047758e37282a0912a46c141046e504497e847525925164a45c0bf0eb222643a0840f00d55226229849c8f6707943d94ec583523b2c76281e504ba0912a40c2372822516406681eb290208baa43c141046e504497e84752592516405f875f10f21f9c3ae888b0ff603341fc94858bde520e11a948185da0dfaa3fc01d046151f6359856f0d5214343808703194632642aa947b89e23a5aa3cc23728220504a3bd3c527463b02a3ac62b0881516614a9458a8bf1d7444587fb074600cc204944b07f14b2623a80d10cd619c433785ef046e0504a0892fd01921c04a2f92c91e6a0a5420780bf28de1d7424f888b08a61fec22683f907523e22964d45f01a219bc2f78141046e50440648701082a4b24a3a83f907460ea42288ed8a8eb4bf43fd888b0eba02fca39c2951d954b2606480d1046e50440a092fd0cde17bca2f841528de19ac338870128e6128c2ce92c90ff61ff444588790eba1dcc05f82951d563ccc0e785911d1a138c07c8144a5931c041fe83f909c60ea42c892c8a8e7032406882372822050497e866f0bde517c20a946f0cd651c63389338a8df1c0440b881d11161fac3fd876307f202fc1d183a9052a51b62288f2ca42f169c90b545f81a219bc2f782370282504497e86a90e061acca2f93c51d623aac75f81cd03a2105475285b50a1a3a1475d85a709e24d041208c94a8bf034433785ef28be3d8c0e681d1081e3a7ca368f9aa8bf517ca358ed3082a073474380f909e201c495e8144a8d72274770545f882a034433586710cde17bc380946b0ade0744a1780f928be0fe43fb87fd113221e440987730946514c0a2545f800e004ca2f546b882a034433785ef28d601c43a088990fee0fe41d492c8a8d71054a35546d81f25172a35c0d10cd619c42d384a300e2519e9ba8816a8bb13c40a2923507f9513631587131961512614a83470022004c0c684390495511620a9340a593034406487011f0a11447bd83a307564b22a1fc4f126f14ef611b94111e46050497e80d101921c0401e81e5002a091c1d1862b277950de11b80d10e0e50a4335872f07394d369a68f8108f63e2aa17cf61039e3a42a14c7050d1d505e3ac80bea733169c21284a2a6d34bf4755936783ce39f2998c4811d6908de0688237258b501433752a3817e4a8c15352c3881e128a94cc34719350a860d485a7144908de11b81cd05423dce7b9829b053a3c327b9cf1d05323d92150c0e3046e0734150814101921c0c9618f1d1d823b9c7b28f9d253201f405f875911321d047b98f3704aa07b4a318f029ee70504760807d253202fc3ad889b0f3a1dec06880c501921c041a381e7048a095c94e8187031600442aa8f8b089a11447c0845307563dcc20492e2a587038c11b81cd054205049618f191ec23aec9628f33068e4cc42418f7aa6634b1479981e702823aec03e80d101921c0405f875b0eba226c445879d0ff6092c3158f8508a23dec1d183ab0bf64b26a268f6aa58b050475d807d01a20324380870304aa00cc0f084511f0a11fc73e85fb1ef54b0e11b81cd0e0e0e7424280e302820344064870125864f1475492c525fa4e8c05f84510eba4dac75a83a30756222c75987fb28994b160a080c90e060954a0e81e11c5e01ec9b48e7ca5871214071807d017e1d6444c8741258a4b0ca31942ca5871214071807d017e1d7444587fb258a4b243af8879109a1d6444c874d046e0734064870326621c5c99785551e5a0944a0e82572586392a998c07d01921c0c7918251283a095c9618e44a65f169c2bf5325a8c638da964c0d101921c04381845100660e8c1d582551e4e3c149648f2aa58b038c96252c98bf65132962c0c901a21c0411b81cd090a01f405f875f10f21f9c962845107461d7444587fb25923b2476b840f26614b2615082370b6a032438080d1039a121403e80bf0ebe21e43f392c5089a114c3ac889910261c0c9648717068e4c3e2d38ca6a5933d642d3840f09394b16380872b258a3d6a395c717068e0e0a11bc23702823a141508e9b0192034438087030e563a3412a803308a23a5c2aa8e870b6a3b3e2d38b3e9cfb4a9c112472b846e0a8474d942f1d161cac0a08e8500fa03441498ecf1d4219bc2f782250f36213c3b08e7c9d9f08dc745829305423a6ca1781411d0a1c047678e97258b) (ReplayFast.packedGroup 6 0x1144069866b07564f2e9e5846ea89f155403e80e308ee02fc3ac875d1132222c40987fb289e5176335866f0ce217bc7ba945788ee038c20784a30ae20ff2a27c07d0aaa038c23b80bf0eba222c3fd875b11361e743bd87591132204c3a080630196031c7ba840f2736091497181872897000c035539b83c2004c0f383f928963c4a971c1a50e0a095c97180ad0166015c23352e388ee1c14381846b1c960244645857309392ece2aa807d030a3a4c5d98f2a830b11dc44e8f748043060c0c292e300423a6c0a0870327363d841c882ed27ce3b82a1bc671054d0086382802101121c04244844d08a20eac2378027286d513612c8ab8a72f3cac7468481081e5172010c0210aaa4b8c0c2818302821c0c7628f5b07220bb49f38ed8993b0a2c99140218aaa1c043818347193a00940108027019e0954a3652e3830a060c0a0870300c64b8c9cd8f61272e0e441878f1915830504381839105da038c9978ac11f094cbe03e8473289a4cbc799544d88e610c403e817d0e0e1c149c38f45283a394423581c108ae28729cdc07d0e060d1c79980870e6a3a4c12a8f191f0a07840f682991dfe00f40718473017e1d6c44d872d27363dea971c063193a51347ac8141272e155403e92e327322b06044848901a619ac1588ac0a73311dc9cc52e380c632742aa818308ee4b8aa26c1830aaa018c64e848125c61c1403e855509024e6404487010912113422883ab08de018ca1bc1410cd6034c9e5c0ed0d1d4e660a087031eb6038c1c882ed061e3c4c997c29327014b8e03181410e021c1497180890912113474984511e460eac9cb846f01a64c0e0768ac0a5c701f40be87070e0a1c0c79680870e6a09440718f1304ae4c0c79f941d055a07042358a2b0b6a289424b8a1c993b15541a38c9d1e563dd4749c703010e095401987010912114264ec347176712042aa807d02821c04382889d01121224226845108a600cc1d183ab08de2ecc03e80e3081e4b8a5d9c703051e034c12a80ed1e3d22763818ed91e5a037c043873504aa103c78981ed05323be43cfc0bf007a2eca0c5cf9d09e23a820bfc6b30d5214343808f231d1a3ccc79b84f10e2e35c20a0c0e3028205fc0c58eb4846f0d1c0c641d3800e01aa0c5c23702fe062c0e893d728223cac9cc8f59068e1e7a0c5c2372822062c44e817f27ae08ec14b8f2a8317227411b943702fe39c464e814128224bf405f875b11361dec0c581cd03a6062407c8e9483a706940bf9437028208dca0892fd1dae06a4749418b8eb6226c3ce877b25fa074c9e5818b265e0d1c7ac532f8ebe21e44268f231d963ccc79b8717265d4f2e9e587b39eb20d1c3d953cba7963baaa13c763017d500e1a3870328993b1674d85551d2d327664e8ec52733073c0e8817f028208dca0892fd1dae3a549cc80f928ad4f5ea2794111e554e6674a8f2b1eb203e4a014ec583063b1405e879ea64f11e47c052cf91161cc23cfc17f286e050411b941125fa3dfc79584250f661e7c744c88b1d113b1664e81d11d894b26a2c9490a53716740ee47b3834a3b5c0d381a91cea39249b1929b0f663bda762c1a502fe50dc0a0823728224bf476b8f2b1eb206a414a8e939c924d8c9508ef6993b05fc0a0823728224bf47958e71193a074c44e823b052e02fc3ac88990f0e3a4c76281d51dc13b167498237282205fc7958141193a074c44e823b052e39c40bf8141046e504497e8ed7259e3a52749c17f1ef6050411b941125fa05fc7388f2b193a074c44e823b052e02fc3ae888b0ee206040c187031d2a05142b885790b6a329a44ec17f1ce222747bf881711161094744c74500e1327611b817f1ce2504464e4e7188ee3dea64ecf2b039a3d6414a814125fa02fc3ac875f113221e440987e7113a3dec7ac8295068e3e0438b8382913b05fc068866b0ce23dec76b93991efd05fe0a0823728224bf4964847502fe3b047559479052e02fa0bfcec5259208dca0887010e0605fc44e8c9f193a07447918f65291e18ac7ad4c9d8e0205fc381889d193e328c99392c902821ac435481d30476195c3028c9c913b05fc9938ec51ce23a240e8889d284e3a42744d32708ea4b240a0823728224bf40e9823b1d1202fc14b945f01f23a32744ce7127ae03e47494e71a64e11d496481811ce20744a2f8e8882ff05fc9938ec508ea4b240a0823728224bf4a4a9497017e524c38086a90d6614340e994810475525e9938ec5028208dca0892fd0eb21d6c44c889b0f0e1dec0c480f91d223a1c0e88e9b0b4e075aa4ac17f264e3b1423a92c9028208dca0892fd030a4f5c05f945f29270744a48cf23052e3d92a2fc2372822050406880c90e02074c11d82971d1a3ccc2788555028a3cb43b9845110f20e8c1d587fd07ee102479353d78eba222c3b8875911321e1c9938ec503aa4f5a749d32708ea08dc06880cd01921c0474d85551d2e1144a2f83ab1d254c9e76284752592050411b941125fa04fc0e6942f1e463d9414b80bf0eb6226c402948f264e3d6aa47c141046e504497e84751d8a4b247b28f23052e02fc06880cd01921c04a46c45128be0eac7ab417f830605fc73881d1259239c411d81cd046e504438086a90d6614347449481852e3a3479984f11ada19746b84e899ce20734a1b8237034a3b1423a814128224bf405f87590eba226444587410ee2)))) (q (q (ReplayFast.packedGroup 6 0x127a9c0cf9d1ef6120c78c85fb26194c3e01081851f3a19747bd8483011201f479987351e320a6c2fd80e3254e4d047bd52a7881e3dea32ec0e30cb94a8e78c8f9d0d621aa43818f7b0c1e2a962fd8ca88cbb00840c28f9d1f0a11fc03e81410e0619747b086791e660a5c5528f1907220bb41878b011d892a9601081851f3a19e4799829710f701f40a0870307220bb49c0467980fa050438180870e6a3c6412a83910536078417692a70445197601081851f3a1974a0894031e65197601081851f3a11fc03e829d017e1d6c44d879d1e321974799862b068e079c125465d830a00847ce847f00fa0a7405f865d1e8a19e414e92a28cbb021c3ad889b0e5a1d6444c874d030a01f4381941d04a20954728825703c200e4219d47d012610cc150c181002906160718021288201f4150818510f63d9414b80bf0eba222c3fd87591132204c3c38aa50e061974658930f27970224380840f26da19249e5536d881e0224380936c954b01f414b8183017e1d6444c8787154a02fc3ac889910261d7444587fb01121c0420786772797128c24f857108a60fdc1d1844ea6db4e6c1fe83a30ae25224227530f9dae16d4987465d8ae619740ee8ed6954b2a949a3c5a71dad48760ea8ec8995b0bb41c84aa583b63b5a43dc07d068e21ec5524c998756325e076846e90f71c5c43d4aa581c60a54a2080bf0eb21d7444c888b10261fec7c0944110f61976207865c90f71c0c583465d81121c042bc857307ee12741d18453089d0a86010944100fa050435487030d6621ec7b282a128223cac791839101c60bb41878e8d0a1a3b2c07c84f127ce4de40c18c970cba3262150ccad004221ec7b2818502fa1c1c0718aa505220a6c783941d1c7616d40e082a11d912a9638080890e060954019844f08a6094412b86a90d62183ca20807d017e1d6444c874d102651f4a368461283a02ac55285730942192c327935303062a827b2c23b1ec932b643d8021288201f479b8f051e460a6c07193470f2e0a6c0a0870307220bb49c14aa58e0a1c0c237868b01562a940c18cb1195a192465a487b8042038c3b0921c87075044a2c83828ec35044a20807d28b202fc3b0884f10f61d7c43c87e71e6e1c5c9b685ef00ca08d41768384a43b00841bb8f730d521c040c286b10c1e0224a20807d0e0a1c0c05f875911321d3490e87172796094412a82570066113c2299479030632c46568649196a1a2ca0e946d28fb00e404b547988a6095c05f875911321d3435486b10c1e1c1404c946d283a02ac3458aa5955a2aa43248aa4a8db38ec724840f28bf17ec9a053cb8e2e0084a20807d06ee3dcc05f8761109e21ec7958f050bf64db633b8662a43b022403e81410e021c0c79b825104aa095c01981ed089e3c0c229921d007a025c72a532f9f161ac435487030c1e4dc4656472b8cf60a9a0c2c55501c600847c5944100fa0504381872b1e5a0a5c05f875d0ebe222c43c87710f2e1f9c0c2936d1eb60e44176932ea6db3e2c1a387171ed71c0c2da930f1db1061614b81410e063c4c0c28f5b1dff4db41c8472b8e06021c39a82551e26078414d93711cf9061614b872a80431c040c280210112122422684511ef6114c1d183ab1ed6102423a80e30cd619bc33885ef093e48649cd4021830a3e1423980211dfe3ccc33785ef030a3e140a08703289e3d841c893cb1ef6517623983a92735513e33785ef08e6038c03e8295017e1d6c3ae889b11161dec3ce87fb28923dec9cdc40f07f13bfe3358671030a038c03e81410e06021c39a825104aa3c6412b802501a60abc7a2828d1c7d00860c28f850196033c0638f7b0752103c9cd8f611dfe00847995437913217bc3d69399a86e199a010c70302820e44176840f030a3e141d4847301c6008403e80670e0e1a8435a93cb07f20fdc2f786670ce24e6414582931e8a3c641cb830f1dc208c4762801d005e07ac07c84e927ce0b9457c8f8f034a05c42a2813ca73311cc05f87590eb6226444d88130f3a4e629e5c2ed1f0a11cc071807d0ff61ff444588790eba1dcc05f82931e324cbe18793f91d893bfe0a0870307220bb4071807d0e6a095478c81e103da3bfc01e806d0e822264394801503024cba9cdc1851ef6103c1d480c7019611cc071802100fa4b8c7998295017e1d643ad875d1132226c44588130f3a1fec1fc85ef0cce19c49ccc49f08a610d422a845704923dac728935984ae4d62971c7030e6a095478c81ed05321e7c77f4e4b91322866409849e830b05043808705143219ac7258a190cd600840c2855502821c0c7ad9429176616d476c85a712c52ece9298397252d286601081851432155403e86a90e061acc2448f7527321434762947d09e215cc2da8c949433155403e81410e021c1450c866b1766392e0448451004e494c3474bb38e063cb40718477010e1cd41288f13055a4e1c79f4a1980fa05f43838703019611c42448f2d01c61cd478993871e7e50747258ed9038206a450c418582821c0438281850112122422684510cd6009c1d593cb01a506160c28295289e1554010807d1d8a03e40718477017e1d643ad875d1132226c44588130ef61e743fd818728ba11dc07180cb019e031c7ba840f27364b8c12241858aaa01f4380818517660224244802708a1513e031802102821c043828bb3052a513c0448489089a) (q (ReplayFast.packedGroup 6 0x5129c1c06b000e0fda124c705274100863808021028209242cb93430b354d4e1878390a68714d42dc53198a6216e2150c4750cd619bc33885ef05414876380873781121142150c3fd2432128a124c24900421ac4354870509163d9439b8f5905423cf4345872f1e3719ec3078b6396ba2d8c32b8b6a85430504381824900421cdc7ac839105da122c7b2847100fa0a84a08830f16033cac5808e948543008439b82491eb21c0c0a0839105da122c7b2848708e201f4788829b054202fc98c938296030a5c5804cad8e3e128a3a7c75d11161fec3ac88991026103c38083a928ba0fdc2fd84e31e0e164433d824a8e6f0924010848b1eca1d3c14b848708e201f40a087030e6e32b47ad8391061e0bb45808e96995b11c403e82490042122c7b2874f052e02fc3ae888b0ff61d6444c8813081e1c041d483f709c616442ce867709451cde124802109163d943a78297081e121c238807d00ce32b478d93710e6d3c6e010848b0d521ac430782491eca1c0c3158ca90bf617cc78d4cad849200842458f650e9e0a5c243847100fa05043818183017e1d643ae889911161e1c3fd8797243a079c2fd945d045632b47ad474f8042122c124874f268650443978f22a6870084245874f081e09247b2847102fa10cc6444cab8e064d4c655443388664cee148829b1e0d32260338f1f1e0a17ec9a1474f8042121c23880c7019609240a087030e9e50447968f2307520e44176830f1d963a3407c93e7028606940d48eeb0eda1dcc71e8053113221e405788130ffa114c71b474f849200842458f65090e11c4065807d0d621aa4307874f19125274a4d941d1e0a0a6c9a5933aa93b1c14045845708d6321a644c7031e5a4dc41289353055a32aa643c7031912322c32b8c868e9f0924010848b1eca11c406380cf019601f40a08183293a1d3ca4d941d1e0a0a6c96f8ecaa9370924010848b1eca121c2388e3d293638eaa4ec2490042122c7b2848708e23cb4789949b85360a823a7c0390752115c04a87510e9e222c44d87fb102a38daa4cc62b187d09260718248a92b019406947359e6e507472a42498042050412484870e6a525464b94978e0a11e49d08f80a64f4b14993549588ea1cd638080210282092424385970b3a022422883ab074611342298735052a01f405f87590eba226444588130ff638dc7b494938836127264bc0890e0211441d58027089a1c1464b80d28493092423a8f7508e60922a42d37b03b9092639a8249290a500c7ba548584921cd414a807d017e1d6444c881300424b0c7c094438e0205042cb859d288319ac33884a3084a3dfa32ec07d0cb94b0e2458f8084931cd414a8249068e103c032807d017e1d7c43c87e70eba222c3fd875911321d040e98ef9a90a4e6a125c59d094509261248735052a01f4a018f1326e24d9a124c735052a01f405f87591132204c01081410e02092c1248f8b091619ac2cb86710b3a4b0a124c0650e6a0a5403e80bf0eba222c3fd875b11361e743bd87591132204c1a3802102821c043819449081e517471b83f70bde114c21a845709c651fc4b482490b36095c063848b01623952125c0210d621aa41258f8b0916510a125c735052a01f405f875d11161fec3ad889b0f3a1dec3ac889910260d1c010944902821c042078e3707ee10d4271824b0b36079c2458f1c9c6f1c0420783f728a6127239ac0210e6a38dc77c8e9308ea4c9a9c0d3fb012d3be623a8f2a9c6f1c04243808908a200cc38182550e02050424385970b3a022422883ab074611342298f2b1e4e3be4204921a8e6b1cd423c8735053a008403e80bf0eb21d743af8899111621e440987fb0fce38dca088f2d1dee3caa77cc1410e023be277bc3a900ca0a74380840f28ba0fdc2f784e30b22167411a84a305da193c1c24e378e6a0a74a2082a11c6e01f414e80bf010e1d6444c87ad0e821c0c79e938104ae094c0f694631ded4e0614e867b054538de14e843380fa02fc2198e369df3166c27193809c6f021c3ac88990e821c0c12a81ed28c63ba2219c0870e0617ec12a81e11cf90a86043807d017e1c0ca07941d04a2095412b81e105423dd43ad889b0e5a1d6444c874d00fa3bdc724803d08650a8603e80bf0eb6226c396875911321d3471b803d070e3c4c71d83a9054138de3ad889b0e5a1d6444c874d00fa3be471b83a900720a861508092a8830a7403e80bf0eba222c3fd8f2d1e0a3cac99dc5fb28b91cd601094411f1611cc79b80870e6a0ddc7b9807d017e1d6444c87411f023c0e20780870e0601b401c803d1caa4cec78154918eb222643a094631cbd510603e81410e02122c2cb859d261e50443358f2b290219c4a208f350fee105444c948f9026128aa44c2f7257d520623a84731ee951e614782991e0d51b63818f111e56021c12a81e10449510638081410916166c271889d07524e0620783f6a61f122c962465d81f2061617b9378804300840c2865d1ef64c3c07183831ec24a9e7ce8297090601f40a08703017e1d744458771254e3c641c882ed061e4fe474d52a7852e120c03e81e7070f17ec73e438381c601f41a392a71f3a3dec2418297017e1d6444c87410eba222c3fd938100ca1d7c43c87e70eb6226c3ce881307064e6c2f78231046a0784176824b0cae0e1a1c1c29701121c041d18013089e092c22983830c96) (ReplayFast.packedGroup 6 0x222c3fd840f00421c047678f171eb60ea472083f69e2f00843808703294a0d1c2ba8ca29d9f122420780210e023c8c72094a49ccf51cc7694d8b9ec20a54799437d8e021c0c64d8d931b1a09041be8f228cf31d7444587fb0eb6226c3bd945d2736527c7ad418b8282062c33c89cd88e211d49d08e7093830504380866b11de2eca33cc9c1031605040108701274216d433c8ec91e32169c6c98d8d137e2ecc3358d8f0c9608ea33cc141072e0ddc01086a10e021aa433c8f650cd62ecc37c89d30e3627324e0cd8b0316270411d8f110e0605041c882ed00fa0a6c05f887b8eb21d7444c888b0e821e5c0348005044519e614d807d017e1d7444587971d9e399c43d86791e653b3e0a0870307220bb411192a903c650b2733c07d053650ca6c5c6a913821ac4307840f031608ec0108e671d92362c2438f1307523b3c14b8f05283a38ec0d4940a9d9f062c7648141072e270411d80c701964a5c010807d017e4b7c3ad81a9113638ec402941d28ea3c126c5cec90e0216d478c85a71b26363432b8d8a9ccf05040c5870307220bb403e829b0bf62b06a2380be9383122c2da80210e0227047bd8ecf1dad2706207818b091616d435486b50e0605041cb8391063a008438089c11e323b242d381dd02aa1e2c6b3888b09ca1d1478b806b02c200ec73349c1881e122c0c5870302820e5c94b839105da27047708ac1035201c47288741283a226479987951c6f0a4c95449c18316122c2da84890196008403e870113820a4c7b48e371d9e3b6271bc3a91c6e51727b4c7030bde17dc33382ad04a23cd271bc02100fa1fdc3fc889911361d043c388050876115c4e1940f283a4c924e1ce571d95270620781410e060e4417680bf0eb21d7444c888b10261fec3cb89c12736004c11549c18bde17dc33394711dc9160e7b28f0d0e021ac435485fb0c1e27044e180d2887f0ab412841d3868e1c54651418b887e074c786818b004205043808e370b36165c96284e30b3a3d947ac87010d621aa420785830bf6183c3fb8d9b1b2e2264775c64b291d38de010807d0916121c7ac8f651eb617ec1d4945d294e273e3fc865d913620120e9c1d3087f11c423a932683a7062c21f92c51ee61c040a0859b09c64b1403e80bf0eba222c3fd85830eb6226c40287591132204c3a085970b3a3c447c0865d1d2a13f47bc8423093a114c0e98f750f6b022422641d3804201f40e9845728ea3924a0e8f2a8b07103c2c1443f8316008403e848b090e3dcc05f87590eb61d7444c889b1116204c40287fb087e3c447898f1d0752500471b443f80fa02fc3ad889b100a1e743ac88990e9a121c06580210e06273c20792c31eea1ed421f843b0c56001c77549cf80fa02fc3ad889b100a1e743ac88990e82122c2438021139e3dd43da81d30875273e03e80bf0eb6226c3bd875911321d0401094ad00fa02fca2f94908317062c7ac8f69031600840a092c5139d52b61a3944ba89606324e7c7010d621aa43818f7b1f02183c38b8d9b194636844e78649068e3694a568f2aa95f02fc3ac88990e8201b40028e7ca95b1c0c043825129570abc0694f6983163da47ac54a7a8ea10ec7918457283a39127b4c18b00423da4a5354a98b4a15faa53c0210e023dec7c08717168d3da623880cb00fa1c0c2448f751e220a6405f87590eb6226444d874d0ef61e7440287b50876001ca248eeb9e5650741288e4904ae025a3dac299018e032c03e845308aa115c7b48e49283a015c79587b50161062e010807d0e021ac43548475081e062c9628f730c1e3bac7b08f0d1eca17ec05f8d9b1b2e1d643ae864b1132222c40987fb094615d42c14eeb83164b147b9847500fa3bac05f5401a8ea115c9b2cf05283a38ea94cc7171b353bae23a840f258a1d7444587fb0eb6226c40287591132204c3a080210e0222747758089089a114422983a3093e4d949cd4eeb881e11d4010807d03a64e6c9b885fb08823c647648649267122762da80210e021c0c7ce8ee72922169c94c458387ee0ff41d183a9243a4dc47c5418b881e11d4010807d0e021ac4354818b1ec23c342c18f651ee6183c2fd80bf1b36365c3ac875d0c96226444588130ff6128c2ba83fc8b0711d4010807d09123d6c1d4858328ba17dc7b145838ff21fec44d888b100a1d7421d80bf08ae0a4c1c3ce45283a3c8a0c5c40f08ea0a7c03e889d1ee602fc3ac875b1132226c3a0877b294e138c0c580cf004205f40a087070d6a1aa4775815b0632057c03581bf007a50020c5c07d017e1d7c43c884d0eb6226c3bd80cb004205f4381858303164b8c12a84f103c20e1c74554a78eba222c3fd875911321d042078475270552963ad875d1136222c3bd87fb293e0fda44ec48908ea008403e87010e0a16d4a5280bf052a0a6444e8f191e0a3b24a0e85a708d638ec22b8d0ea94b1224067840f08ea00840a086b50d521d6c3ae889b11161dec3fd949f07ee4e6c27194a31dd6056c19a8318a947528c2fb8f1909e23a2aa51cf9b09e23a7aa50c0cf0d6a1aa4775815b02ce0c62775c0cb00fa1c0c01780f301f609540c68189068e3baaa4fc02100fa00441d4818d068e2272010c0e30041526e0a086a90e061acc7ac8391061e14d42844f1b8e0a1a2c35886a91e363cf29d0c7010b2e166c35a86a90e060e442dc839709fa0c7298dc0bf2636))) (q (ReplayFast.packedGroup 6 0x5f4a57806d0bf6000c7b2942103191d167b9933b260910ce0c5817d081e0aa43a2807d017e1d6444c874108663c0a3a2cc891e6d0aa6245818b00fa0504381876107220bb41548f191e8a0a3405f937f12bd0aa60c582a904721d143cfd39f05263c1a3a2c2a902821c0c3b0839105da12240c5807d017e1d744458797113a11049548f12888301f405f875d11161fec3ad889b100a1d6444c8813081e00841d4945d08820fdc2f784e30cce4e34338823f0946167496142a98e061d8424480cb081e062c03e879f04aa09440f081ed04ae257c4e0828d1e263ba401e806d0e821d1444c888b0fee1ec4a2e82a90bde4eda4e0c18b00fa3cfc77683a9007a01b43a088990fee1ca41fb801509e2139407b8e8f1e860584736495f81961c0c207879f04a2095c05f875d11161e5c952889d82821c0c1c882ed01964cac783479f9e3e3c1414680bf295e50dc3ac47618916032c207802100fa1c0438187611ec24b8c799834715f91d8624480cb081e062c03e8703113a1d8412a81ed12be3c3479c8ef1051a1e7a4afc40f031601f4a3c80bf0eb219e444c85ef1026199c338891d8b4a128a44ec489018e032c207818b00fa509405f87590cf222642f788130cce19c4251849f1e2e114c7ad8f3908ae115471f8e4526b23d5a3b0c4890316008403e81411e3e3c8c14780bf0eb6529444d84e309e213943bd8e8d0ca35284798418b8282062c1c1c47108ea11cc64b8f74846f1c0438183470e2e328a0c5c761031608dc1bb83830ca205043808f7b0b36526c2cb4651870608dc0c581410e060e4418782ed06ee1d84a0880210e0215bc32885b51eca19ac76b8bb30edb169c4df4383846e062c0a0870307220c3c3b0802100fa1c0435486b3081e1db41c189c104764a9c14b859b0b2e02fc284859d0eb214c444c8cd71dd6336a1c1c237081e1db40c581410e060e4418782ed06ee1d84a0880210e021aa4359856f0ca216d42868f65258619ac5d982ad138e08fc48e42378ec2062c03e823727ae02fc3ac889910260e0c44e8f59282200840a087010e063e0464b8f2b068e327c3158f74913b510c7bd438380fa062c11b93d7017e1d6444c8813070622747ac43838ec24d1ca2042378ec2062ca08802100fa050420789c312be4b2405f875b1136201411b8f231eca4c9c64b8f5a846f1d7444587fb0eb6226c402877b03165044010807d02821c041c1859b09c6325c1fb8ef7002208da1c1c02100fa3e747998383264e3e124afc40f031650446c5895f1ec1362e20781410e02166c2cb84e30b3a0a824afc02100ce1c043818f33289e0d1c4af8f8493871d840c5941100ca008403e870113864b2405f875b1136201444e8f231eca4c9c7ad8089291922763af8879109a15bc0c5941100421c04381889d0e2e328c2bf8b01868e169c76549c3881e1d840c59411004201f4335867113862c047694c8388ae262a580c56f06fa485a4e1c18b0ec219bc2f7866b0ce250442b7840f004201f403387010e0616d44e18e671d9602fc1a3867912bf257c641844d08a20f2421549c38e02169c99c89bf28dd1d860c5941100fa0504381876107220bb41878d8b27422c0411d465180fa194414b80bf0eb21d7444c888b0f0e1dc49fc8e568ca3270c74686510f154e862458f7b1d2a3b5c2d38f69a7f23b3e9f281dc9b171d840c581410e060e4418782ed2822008403e8701081e3da411d8d8b1d9e121c3b68297017e1d643ad875d1132226c4458787100a1fec3b8932509c616442ce932703ba3b62993c3a928e94c961fb80110752052c74b476d831605043818391061e0bb4a08876d1d193b3e9538f329b17103c010807d0d521acc2b78d8b0a1a0a5c05f87590eba226444587870ff63b3c2788e579cae3a1a767c7011d9d3da62078761031605043818391061e0bb42458f691d361db69fc876d261b22643a080709ed31acc3b0818b02821c0c1c8830f0d52122c28685b52822008403e87011b163da405f92c3048236846c685751ad94b0e38087031946326c2ba8c929ed312243b0818b02821c0c1c8830f0eba222c3b88f691d2e03e49de4f698eba222c3fd875b113620142078761031605043818391061e031c0658065004201f41d4945d07ee10ec2f784f108a6115c333947f1c563be615680b09b171acc354850d0b6a1c047658e8d0b4e13c46b347618ec23d640c594111b161d8401087010e0a1c0c7c08f2b068e327c651864b0d0e32823b0c18b2822362c964802100fa02fc3b0875b1136201477c8f611eca121c7ad83a9294d3be60c594111b164b2403e80bf0ebe21e43f3875d11161fec3ad889b0ef61d8403280211ed20d1c0c680111df13da6a088f33090e3bde3af88790fce1d7444587fb0eb22264409941129223bdc7964761881e362c0c5806500fa02fc3ac88990e821d847b485ef046207aca0a8ef09ed302fc3ae888b0ff61d6444c8741081e4c32767cd6d07fa195c6b8476180fa02fc3ad889b0ef61d6444c8741081e0084a5687610315362e0c5941100421c04381848b1b1639067ac8f2b03a63dea6c5c48b0316504403e8e41017e362c03e8e41017e122c0c594110042399c1bec5a70b6a0df2720c40f0912122c0c59411004201f43ac875b0cf2226444d85ef0e82204c3bd86670ce2128c7208f61295a3cca720c4890eba) (q (ReplayFast.packedGroup 6 0x3aec05f87170eb21d743af8899111621e440987fb109a4f2ca54486180423b0414e840f01c611c49e287010d621aa43078ea90bf628649d184871d76218494c4a19804250749a78e2e90c300847608ea90bf61aa4358860f053a038c238848d1d761c5c4fa8773817e1d643ae88991116204c3fd936c887300840a087070e021c0c07184391d62021496981a3004603f444e8021278e3ac49d484710912122c7ad8f611eb20ea464b44398ee610e40108a19190621843354c838ee64b1250cc7010e0a021404180891c5e11ac6418eb690c301940a092528ee71dcc0108471019e032c07181410e021c0c50c8eb500fe0a5410e81a3017e3a54079875d11161dc40a18cd705ee3c423b9c0210916122423880cb0872038c0a087010d521c0c359877313823adc7c2807f052a08740d18e970a1a03cc2788d7119260dec9bc4773993a50442458471019e032c07181410e021c0c430821d034600bc07982310bde517440287fd052a21e47998e8d0ee64ef2430cc9d2822008423880c70196038c755829510c22014229845508ae17bc7598e2f0cce015c77c4c9d8042122c24484710196038c0a087010e06327478989c11d6e3e1414c807f194532762458471019605043808703193a08740d1802f04aa328414a8cad85323c12650c3a90102103c0718805017e1d7444587fb29460fda64ec02108e2038c7548299100a17dc75f443981c600840a087070e021c0c21c8eb1010a4b4c0d1802301fa227401093c71d624ea49e284710912122c7ad8f61193a3d624e1c08525a6068c01180fd113b3284069443981c610e401081410e0e1c04381889d13863ad404292d30346525407e8ca09387038c21c92c4913b038c21c866b0ce219bc2f789c3052a01fc010870108ea103c6c580bf113a1d643ae88991116204c3fd9457093e3aec7c28453010a113221cc48b091211c406780cb13860a5403f80bf0eba222c3b88439195a335e01081410e021c0c75a821d03463a5401780f3260132b601081410e021c0c44e8eb71f0a08740d18e9701e64ef221cc9c300fe0a5423880bf0eb6226c3968489019632b403f8021278a050438087031d6a3c447ba81a303ce10e407980fd002a00ec73a4cad8042122c2448471019605043808703113a3adc7c28f13194708740d18e9701e6327e17b943e938700840a087070e021c0c07189c328223aac1c1808525a6068c07e8c9f292a328607681c4993f0084755821d1d1a1c0438180850282068c07e8e6900764f14244848b13823ccc50c8c9d8872325e20784f1191301ac1fb8b43a5ca1d024afc02102821c043818eb11e4602144af49c3a58a038c0658489138628644e0829908e2227250cc02102821c043818eb512be3caa4e1c02102821c043818ea912be3c124e0c02102821c043818eb71e5a257e99681a2913b4f1421a88618102103c40280bf0bde1d6433388990ce22862402c081269651723b0cf0d1eca1c0435886a90c1e3d642fd8d968e9f4bd43fc402181c60082220c54b0b610aa698a8f1c8317000c0344021831600842388475292d0086154818b088200843978f1b260900863a782a90ec23d64a08818b0e0a110434582a900421c043818f811e5619ec1a38ca08ec31d3c0c5870508821a2c15480210d621aa47c0860f0ec11d3e0c582a91e791106154818b00fa0504381844107220bb479e874f28220c3c74a8c9d1e551d3e0c58f3d02821c0c1c882ed00fa3c441469387017e4dfc79544418552062c01087010e061104a0882490916390239ec88110c11106154844100fa3c447ac8299017e1d643ae889911161eb43cb873d0bde4e6239ecf11266e51b2220c18b1e790aa60c580210e021ac4354870508821a2c154872f260a183c3b084331e0e17ec9af8d968553110444e9411259200840c587050d161cf4154840f00fa1c0405f87590eb6226444d8813100a1d3c7b28f230cf64c9c4e5849f290e3d6a3a7c441113a5044964807d017e1d6c44d877b0eb2226440987410042062c382868b0e7a0aa4207814112be0d1c3a7495f8e023cdc33d8da509461c5c2ce85971e652276220807d1ee602fc207930d0eb11d8633d84328cf31c5c2fd8d9a8883062c12482a98042062c154941108821cbc382868b0e7a4b24207807d0e0202fc3ac875b0eba226444d888b0e82204c3bd87fb0cf21d3c1a38f650cf632b46d2474f804201f4a25473d8e021c0ca098f49193e328c3258ca08cf31c1434587011e463c7c79b867b1b4a367438b86571e6651742438f2c8883122424582a92822103c0c5802102821c0435487030d6619e41c882ed061e143439e844105161d3c6b6824119251106207818b00fa02fc3ae888b0ff61dc4992874f08824c8c74d4441888251ea3a7cf4509e23a3a39ecf331e5a3a341d4873d09e21ddc40083f68cf312240c5807d0e0a1d3ca1286788e9f12241549411031601f43828f231e3e0a3c33cc0bf0cf217bc347866688671c046d28d9d0cae3662154c18b05521d14382868b004201f40a087010e0602fc219875d11161e5c3a78391260a0bb49c28f070cf62d0a3a7c18b05521d14219823900fa02fc35486b10c1e1c14345840f113a1d8478c8f0d1e3a121c1a3874f26e232aa44ec23903161d1401087611e1a08dc78e476180fa02fc3ad889b0ef61d6444c87410042) (ReplayFast.packedGroup 6 0x18ac3078aa51c2901b60a081d31d4a039c03692c483a7074c962438381ce39f20e9c17f0282122c036823d0552074c0738ee08553039c76c423d81ce3b4a0e9c5550e021c0c0e941858042039c6fb417f82fe4bf47658f2d1e6e11fc0a0818501ce02fa0c2cf3708fe0084701875d11161fec79583a914320fe420581651e6105fe0108e0301de3aac796806302821c0476580e700da4c3c06985b51e6615543b6414182820a541498f0c828332b4791406d891611c497e80bf00da122c2da80210e0e0e6c9ed80210282058c70e41418042050401086a90d660d1c0b381630a061654961414182c63832036c75f10f221343ad889b0ef611c47918f2d1d563cac7998ecb0aaa169c2be84e309ca1942010c17f030a038c0368021089a1cba010c17f030a038c03681410e060e4418782ed28220224380802125a6068c24689c3034a03cc24482a9052e08ea010c141030a05fc071806d0e060e4418782ed282201940448021278a3ad497e8eab1d0a0e0c207823d017e0a5c1208ec10cb6494c335423d8eb21d7444c888b0e821dc4989806a80db061404481410e021c0c11e806d034600c4228847109121d144e6406d830a08f40bf80210d621aa47548eb51d5a0a34036823b0c1e120c2fd936911f64e1a11ec08902fe00840a086b50d521c0c1c8839705da0c7410e8ea91d6a103c038874111321e549dc829305363aac7498ec0830b038c0bf818502821c0c1c8830f0602504432c8703047a05040bf839100ce4fa211ec70302fe050401093c513823aac1458241047a3ab432d866b17660ab448a465b9d4a3a1435487030d66122c75d850d0b6a50ac75a465982fe06140a0870307220c043838659074212363808703010a05040d180f3005e4b4c0d2817f07220c3c176941100ca270c15480c708e201fc96f80bf091a3a1a32cc17f030a05043818391061e50440108eb725fa3a140a0817f0e060e4417680210e023a9423980bf0eb21d7444c888b0f0e1dc40ee81490b3a169c9f0418581c60612326d423072e0c720c2c17f02821c0435a86a90e0606141c882ed0c9a021410e92d303460c740d2802f01e60e5c12a879f0551193605d80211d6e3aa414682931d5a3aaca07941d25663a9c7178257007a518c22b9380830b0504380870312be02140d1802f04aa27d443d817f278a019c3818af104760614241847f0cb2193432d8f2b160e08fc91e4af193ea11c443d824893eb257c4e6c7010e0602140a081a301e600bc96981a5043a05fc1c8825505da0aa403f80bf0eb21d7444c888b0f0e1dc40ea81431d0d257e43d80211d5a3adc754847300423adc040817f02821c0c05f93870eba3aac44587971dfd21ee0bf802102821ad4354870307220e5c176831d043a3adc754808110f6273405f479b88f63d6232fc67b093d1136244824880db00840a084891d26487401883ab25063acc7568eb525fa00fc20480e100da1d0444c875908ea02fa21cc65f1d41061679f8f1f0c563d220bfd43d00424f140a087010e0610e40bf8eb11eca02140d193a90062061403f82970c563d6c2288f5908e2038ca45418592be05fe21c81410e021c140bf81852822270c4e08089089a114464c9494830b1e6c0bf8141138606123cdc4391ee605fc01081410e021c0c4fa859b09c62bc40448451006600c41d192831d823aa49b5848307fe1ffc427879b04aa008499b8eaa93eb1aa421c86b10c1e3dcc0bf802102821c04578808908a200c41d183ab25063acc7608ebb26d61024241871707f227d43fd888b0eba5152578c4391ee605fc0a089c301c64d340108ec11d523adc2fd880493871c1c380870313852706010947685533a349f38eca82ff11c406780cb08720504380870301c605fc154941128b2061410e81a3005e03cc7958e9500fe218605f848d845e1d741768af0855305fc21c8f7301c611c406581410e021c0c0c2821d034600bc07982551e563c4474a807f05ee4c5a0c2c0211d6905fe06780cb08720504380870310c2068c01780fd04aa51640c282310bde05fc243840f01c611c40658805138239dc03f803b27a505fe21c8861043a061406787010e06032c0a081a3005e08c411782ed0bde0954a2c840f01c611c4154817f00fe4d02154c48d0e06032c380814110c2068c017825528b203cc10e80e308e20aa403f80bf0eb21d7444c888b10261fec3b8936d02863a6a154c70301961c040a08861034600bc12a821d01e64e5c79941858e06032c3808141034600bc12a80f3043a1ad43548321030a121c154465f8c563a32154d45901c611c49e2865f143201fc05f875d11161dc415485fb1d421dce17b81428cbf1aa4358860f01c611c406588051f163c4c4e08e9703ce01fc32f4185843a1ad435483210d62183c38180cb0e0205040d1802f04aa51640798031081e038c23893c50d661234286844f08a61dcc0c2817f00fe02fc3ac88991026127c24e85a7190619247734c838e02366c2ba8d6a8ee71aa4358860f28b23e747998f191d3601fc2fd81e70cbf0bdc32f8c76830b516420780e3278a1dcc50c807f017e1d643ae88991116204c3fd849d279615c475081851e39286679b85fb1e091dce35486b10c1e51640718a1900fe1dca50ccf371e0a3a3438b82f718ed2186071847100424f14760829d10c2504497e93a3090e))))) (q (q (q (ReplayFast.packedGroup 6 0x16ac0b78f3086fb008470181851c2a388414a84730752103499f424580da504497e82451eb63d842aa8f6108fa00847068ed3282208f47ac837d0b4e02fc3af8879109a15f427884e51d2205947ae424580da50441228f2d068e008470b8f851db21c0435487030d6616d47b585a7193615e464a850302ca1432122c06d28220914a0886790cb61c1c1cd86590ca119e614a8e671e6615541be465b88f639c232cc5b528221aa435980e71d963b841a38555258605bc2814651a8224bf405f875f10f21f9c3ae888b0ff61d6c44d879d0ef616d4a0887010e0619442aa8afd16022cfa328d41100ca3ccc7cd83472892520c2f78f7b081a0fe2122c0211c060d1c12245838bde4da221fc43f26ad1236030804f00ed11463248d9a84a318ac7ce41d38ebe02fa036d43d0e0601b406481d31d623adc754808105321144a3b8ec1281e5074128847f1d4e38bc12b804308ae05fc06c8ea488a33aa414c8eb70102034406487030cde17bc239848d283a095471781e108a1123675b847301a219bc2f78ea9091a039c752448d85324da2228c0dd1cf90e1e2a585b8848b16d401087010e06165470e8df70b4e326a0e9c07d00da0344962934d1ee6074c7ad8f0d1eca3d649dd83a90bf6091474880f908a218ac7918387281e3bc402180150e5a226c3ad87f9017e4ccc06c946a88a3091474886b50d520c8478680d1258a3d947ac85fb00423834358860f0e0e1c0c3b08ca918e6060c1798aa11e9610fe0b481be848b3c3406892c51eca3d642fd86a90d62183c3838701027e50bc76985550ec218ac7918387283a06a40e08a8883a71aa403680d1258a1ac430780c90d6a1c0c0e98f131f164dc412283211d2e0bdc61e8c7318ee0d1c3258f2d087e31d2122c1cf1db216d47c285a70e2e36e20e9c06d01a24b147b986a90d62183c35a848d0642074c045941d08a209142c1940326c9160e17b8583068e3a32122c703048a0d1ca4c44518d521ac430787031e3a3a847c0942105ee114461e41d38d521ac4307934d0e0e1c1423581c103a6194471d8ec908ae52740d48a4b06f629da328c70508d61d54397867883a71c0c78e8ea11caa074c17b8457068e30e2246c06d01a24b1438381cf0cb619620e9c07d0e6a397c773845701ba010c9ae406d80da074c3288ec11d523adc758941d0d6a1ac435487050c1e3ad42fd848d06423a1417b846b0cf1123635486510d62183c0e98ec11d5200846f98eb71d6201b4a0e86b50e0a058c18c8eaf08d60bbc38941d380da08e40e98387281e3bc4021865127623d6c03e8f730e06021c12a81e11eb20ea42468e9101f20054396889b0eb6037405f448d9e1a19447b28f590bf61aa4358860f004238340368239070e3d6ca0e87070e0a11ac0ae845703864e4c538444d8cf231e432b86491901074e03e86511ee601b435a86b10d52183c2268321091a3c4c74b8f8b26e20bdc0e9448d8e0a50742358087281e1c0c128825704aa01f435486b10c1e4d340f08239091a1c4c3aa93651dd2115c06e804326ba3b223aac70508d60bdc7158e9508ae52742fd837b1a551c4ea0e82390cf21cbc38993648cf31c0433c8c648e5f17ec724871388ae313c32b8c528cf331cc21a8c4c891b01f475087351cbe3e0407c848c889b19449a6870300da021c1288257283a503c383844d0cb7058c1cd46598d521ac430780210e0237fc7118e150b2a19e470e465180da1aa4381808704a21ac4156860b0ccd12361d4804308ae037404b8015259e1d42226c0211c2e00846ff8dfb1bd20a64021845701ba05fe9ad809680db11340bf94770d6a1aa4036832100421ac4359860f091a38347ad8f0d1eb23d9474885fb0c561d84639855505e63d847a5816f0a124f72246c6a902fe1ac4307844d28ee1ad403683210e060d1c2468f131d2e3e2c9b882f718791236226817f28ee1ad4354806d064212322c1c70305ee3a547508439154912361a3848d0b06500c78e458385ee3a5475084390bf61d52246c6a90d62183c3818c3f187a18ac78e8f8108a317dc7cf444d82fe1ad4354806d06423c8c7828e8d05ee091679b86b10d523cac3078a1903a71c4c63b417f8d6a1aa4036832102fe3ac47548e8505ee1aa4359930f1d6a143475d84f10e2a31820bfc06d02fe1ad4354832102824bf438086b3261e14340e98f5b1eb23d8474884f10aaa2cd20e9d30f258a0d1c35986a90a1a11c42da82371d8a074c07c8f131eea3e141548c9e846f1c043818c3b25863c6417b8e9a83a711c42aa8ec51e323b8407c82f701ce4c5a0bfc6b50d520c847918f2d1e0a3a3417b8e8d0e021aa4359930f1e56143479984f10aaa316a036c17f00da51dc12286a90d62183c0e980ef0e0e1c0c11b8f5b1e1a3d647b285830bf618ac6548183255a2a8211bc6a90d62183c0318703068e08dc7898f751f1617ec655896724a508de38082370b2e166c27e85b8846f0d1c38182370c5632c438b92a2846f3e742aa85b5046d09160bf806d048a3d6c7c583470e264cba122c6a900da1ac497e817f03a6183c0a08703048a3c347ac8f650bf618ac3b08ca903064d445504245868e500c23880c71e3a3b9c0f380e7017e1d6c44d877b0f3a091412b929d030e03dc97f42378e021c0c1a382371936169c77341d380421ac435487031bfe383470b8e23068e) (q (ReplayFast.packedGroup 6 0x1acc13a815d00ee07f40df814d006a02bc1e483b4817f01b435487070e021ac438281c1017e4c3c307823b28ee18ac7828ecb1c7a3cac0d485fb151210d42358a70817f1c1c0e082450d521ad41be831d0e0a02fc7528ebb1c5e11ac2da85a708ae196453640bf8e0e070412286a90d6a0df418e8701017e114432d8ee088a31c1c0e0870108a2196e2aa88c30cb305749c9445181963ccc12886591ca102fe036824501de1aa435a837d063a073494b808101a611c42288ec91dc23b2c71982930aaa19e476b80bf08ae0ea43b1843b0fd6201a228c06d048a1aa435a837d063a073494b865b0e5d10ce219864b08a11cbe03686a90d6a0df418e81cd252e091407787070382020438087030e2619e40ae939314a6090496f47138e021c1471e81a908d6115c535465b81de02042aa8f191e66394414981a901b24b7a122c06d0d521ad41be831d039a4a5c01087070e0237cc6fb8245010e507495981c11bd21c4c15682ab0352034c5178a2314561654325848b1c4509160108dff05da380c149865b0e26020c1224713804237dc6f987070e0a07046f481a908d6115c539465b8042380c6f98df70e0e08dc31580830196388c0e08de90cb319ac0d482ad116e22c21bec39700d90a86554871b154d08f644c8778846f00846ff8e03052609120d1c70508d501b6383806d0739050607a814280db0504036870703463d6c1cd817d278e0084706876100ca03bc0b78f5d00ee100476994111e4608f42d58335278a08bc315802f1eca4a0c06881cb1eb23d8427882a083471c1c1cd806d0282019419a822f005e4a0c0e586a9043a1acc9e281a3003a03140b7850702d2034438180850e02068411a85ef00664a3c2da82371db23a5c7c18f850b46139c62e8c9506f635f211bc1a5282208dc964837d08e6020407392dc846f020438381c50d52087435985070d42136c03280770802504404286b10e0a196c33582370852179c33883ed0cb2114c05582950e263b847bd80e728de127a389c66b0ce202042da87030e263b74273859f192a08fc5d4471381ce485a0d1c141282201b40108e171c06068c3158e2286fb3b2c3158ee684a3094479942379d0e039c38085b90d521acc28485911d0e3a6474d8e950b46139415041a38102504403280850e021c0c1be85ef0cde08c4068802f0345067e3818254828301b40cf8f5b0042383404287070e021c0c11b80811da605f49e38f0d278a0504791862b1eca08f423980bf0eb21d7444c888b0f0e1dc43cb87131e960bcc3974713804238340b78f5d055316ac0ee419f80da1c4c04287070e021c0c11b806d033e3dcc38382a907351d8602680850e0e1c0438193d085531c4c9e28169043a1d847898f2d05523e2c7c481e700fe11e42fa8e7c8ec3020421c84730eda18ac741930901ea1d823b6cf051d963cdc79a82f701ce17d45604761810210e423980bf0eba222c3b8814305ee3c143158f1c833f01b438980850e0e1c04381819f046f507412a802f03424f340e2419f80da087435a86a906421c1c0a0819f07361c4c0b78169043a08dc7898ed905523a5c73b8f8305ee03d439ac5ab1d9e050a11bc7130d621ad40fe80ef0e6a01fc030821d278a02143828237009601dc2008761056602c4338845308ce0f249628473245e03cc3b6875b0ef60bdc0738ec88ef7050c3b8888b0fca0dfc11f8ab28edb01fc7458e871d3e3a540f380e70bee39f23b0c2ad0ebf501433342378e2605bc2dc816901de1cd403f8061043a4f1404287070e021aa438287030d660a1c33c81c505664b4c0d086710396006c283807708021d7c11f8237086e10d43ad475f8e021c0c3af8bb7170e0dec5bf419f80da1c1c0cf839a8ebf10dc21a86790eb702fc7258758833f0cec0cf875581a24b1239ac21d1e5a3c147658e8d01020bdc23980e7017e1d7444587710f2e1cbe0a180f3001e4a0c11580d126511c4e10e8085004237fc70b8df105320bdc122c08100421c0c0c28473017e1d744458797048a08ac0f081e704aa380a122c0211c4217dc70a406d848a3adc036941128ee3ad41d4847b1d623aac14a92fd1d7e103475280e7017e1d643ae88991116204c3fd83f90bde199c337867109164ce475d465189165252122c707048a0e7221fc1eb042d091621f80211c1a1c4c122443f848a10fc01087131c2d10fe0368245087e1944389c7070e021aa4359839b02c605bc2dc85090b211946a0880211c46500c701443f848a01b40328021091619ac33786710bde10fc7068f5b1da61e6c11e8f591ec603bc1d4840d07f21fdc44c88130946127c2d584551eba19447ab443f80da0914245866f0bde19ac338941125fa1c0421f8f2d05523dd47c4829508ea103405f87590eba226444588130ff6128ca2983fc8cb311cca0880651d963cd479580e7081a0ea41fc87f71132204c251849f0b5611547988f270ca301442138076887f01b4239941125fa0914245866b0cde17bc1be86710e0e0e6c15686510cb210fc33cc0e701ba38ca21fc0ef0e0e10fa32cc295017e19643ae8ed71dca222c1d4840d27c5196614a80ef00ca02fc3ac875b0eba1d7c44c889b111621e43c3877b0f3a1fec3f3944928ca0bb4117801d005601dca4a840103aa0fe43d94651a8223b2ca408f351e56039c20683a907f21fdc44c88130946) (ReplayFast.packedGroup 6 0x32562c684b90ac9324e0e381030335321e063866a9513024c54481d699070424161819a98f308541b98c77842a085c16282e698eb01fc14a92e098e70dcc1724c65a5760892630c88507cd316e41f8556989f0ed41304c4d85820b9261fc36f073530f623b884c9877018c0e680d298730e643874bb38072106c22d806b17534fec04a4ba7a56e4bba5c3c29726892dfe2a9818c91174d8c232888a966b0e2c0694b01809603bc13a82b301620e5457ec63b0e1d2bc60e8922495d314ac258927e956716ac24e4aa5874a0fda550c0fb02b52a3602e83e69517075c04a8a89a6de1e22539c88507d529c617993f894d7122c3364a5386260c2c35e4a318ed21d42141c2831c6d288e15c8348943b116c04a4a19807201a24fac4a7113d27362d581d693870514960822a9383178c38749678d7e1c3a4afd3e502892456264811a918705149748188916f0bb49bc48b185da0d0c1c848a3a6ea01aa44fc7390f71226e2fb8899874a0fe2141c7990f9e0c9a13fc2830e1a09fa448d37d102d0c7e179831e911706ec387488990621eca443d40d00d521f6049887d0ea122161d783ad0d79119602a827d08ca02c221cc27d087121fe03492bd27f110de01c843690fb4dd4034431f9cb638da18bc3170d5e0c7a430c06510c105fe03d817e900b11ec402487b8262485243cc07f27ed21de071949290e311dc99c486b851e0a9a434c47d26651d9e07b876690cf01ec9fe486388ea4e6a42dc07b28f91656010859490b301649c54853884648da428c70124591bfe35f86fe812f01ec04b409b80f6026a123c07f048d062603e8188831b01f40c6409380f6024a21ec081087910ee040843a812b01ec04a409980f60262150c6bf054120ee448883a905f2244417484f91222162398c88b0e6120d644588348f9b222c3e6476991161da2426c899282d1ca644c87289007226443b47ed9132200a3efc7ed0fbd1f0e3f687c28f571fb43d547858fda1e12421c853108520c64298830904f214c413480f90a6203a3c1c8530f0520e643e8870906f21f4431480d90fa203240ec87d10b51ce644f8738900f227c43547eb8fd621a23fdc7eb10a11fde3f588388feb1fac40e47f18fd61fd23f4c84f10cd1f4642787d08fcf21e441b47cf90f21f3a3c6c8790f191cb644d872c8fcb226c3f8479391361e4a393c8a30e4d1a76444869c8f67221c34e47a7910a1a7239cc87f0d39005639c80148e631cc400a472d8e5a0052394c729002910de06f84368f3f0d9493646fd8d7e1bf2224c089089102d604180b48163020c05845e78d82179a174c6c505d108be032822e88970224225444f8112113a119c065046508c60328230846b019411a4255810e0952127c087049d094e043825286b71c0c1ad44db8d86136a2b3c7010acd15a638085688ad71c042b545658e0215920adc06302b502be04180ae815b020c05640b3810602ca2f2c6c10bc917b636085ec8bd31b042f445eb8d8217aa270c6c309c1137636184dc89b31b0c26c44df8d86137a03bc06100ed0b9e36282e685d71b1417542e58d8a0b9237cc6bf0df11bee35f86fa86c31c0c1b0435d8e060d721acc70306b10676042819c833702140cd41a1810a06822b6c7010ad902fe21880be833f021c0cf479d88ea39c23cdc6db24b91e5e36292308f2b013c90f477b8042388a3bcc0211c391dc60108e188edb008470b4763804238523b0c0211c211d760108e088eb3008470247558042380a397c0211bfd1c4e0108dfa8def00846fb465b804237c232cc0211bd919360108de88b0700846f9445180423832226c0211c4110e613d870e886f5034034418780fa03dc0d3818688671efc1dac87d0f4d0e0e07092fa86fb0db414042a18a6e1b7437b42518c86119a122c72503b908de98e87e483fb213c3f441a385e64afa05fc06d0d6a1aa405f821d0c9902fe9e2806d017e1c0c1c880d1046e4acc156866b048a08ec380843300da1c0c05f839101a208dc95982ad0cd608ec383941d038207341cb843503460914643844d03fa3aa474282f31d5d07f60c181fc848b1ac43548606846f4f140368703017e0e440e8823705420e0ca3b423780da02fc1cb8703072203240e68237048a074438387010d521acc1be81bf02d6141c1c1823b087209443158f051e423cc417984e718b50e0e03687030eaa0e421bec3970e060e4406481cd046e034494a870126ae0ab4335823b087218ac7828f2105e62ba2150c0d1010210dc2aa8ee11e323ccc128829303ce19bc2f78382848b01b438180bf0722074406882451d523a9475d8eab28ee38bc14993310cde03642c14245817e1c1c03681c1048a0e5c38183910192073411b81d101a21c041da862b260a19ac2da82ad0542294c11f8a3085431aa4359939306fa0a840b58506876b1c4c765437d9dc206a472842a18e024b0c11f8bb7176215d45d3424580da1c0c1c881d1039a0e5c38284351d8a15547708f191ea2394417981a908d6292a11bc0211be238246ff82f3046d02fe38386a10d6a1aa41be831d048a02fca0e81c102ba068c9c981650df60a840fe8701151a1c6c54541fd886a287205fc2450d521ad41be831d03fa02fc38381c102ba4e4c554871b154e059493941fd81de01b435486b5063a4a5c38381fd255a4d5a0fec0ef0106012c38386b50d62))) (q (ReplayFast.packedGroup 6 0x1c3a472c721245a23944e58183125e08fc4fc492f93be021c04291230de2150489648e58c762392477c36b11de1c6c3908083010a27e475189990122436c7c5904e91df1c840438085047e23bc49783252246060c4c58ea3139524be49e8ea3125d3e268268f8120ce0e64064802900320e441cd836b027a3e22472c8e5207a3e6c11f88eea07b020c0158085012208bc81e4ee786f63b9a477c0890106021c0489085086a23ba81ed04f207a0bcc82450db8306274a85ec3c121771ecc855c8270995418631c870ea0bb14e42834a0ba17642ac0d4902a92bf257c0ee4399868224241cc8a0b209b1c6c4954ea38c7642e2505c72112e2282a72cc53d09b138b62ed89db903a1efa4b8c36d0106021c156923c928b0adc16b4399868224241cc897091ab1b8428448c58a52392a457c71b121d0e667c2834112123e0412b92a3005641744ed839910b23a8c462439993be0e644a289db1c5a18e446a8e59115d235619d88d493b708fc4ed498b9176060c4c54945928a08fc47f4945873200ac1178257018202240418087010a412c86d911722564854888825f22420e5c1598e2d224a18ec17b845712890e660418087010a0e64889906124e6020c042825d04b24132830c393115e060c85e90611d45444e1b58393073222bc12b80190056084c88981831cb242f4830c34720c142f694c922d11dd235646a820111ed42e6044808308d542a62df85daa0bb0d044848f81253a419c7c4cea3047e03241c890bd20c13a8e04390a91d4606a40d590b89d4742a40418087204e069c82e4e598106021c83681a9228538b604480850e1e1a947c4856b115e23bc0418085030638b472c81ad1d454a8e0648089072201b294ed299245a032c06485b90b6a14a42cd4f9b9f36231a916c089010a48b294cc02900320cec09e5297899a4a3e16b927f8f8620a2939d04b04be4482889c083010e0214823911104b6444a916c4b30ad5485600c802b260d3e160648f811f0a48541c880290192056c9168f5d121149b62b7855893cb279438f8a10a45b0d04465815f20c148567c288dd005203240ad922d0a764852916c8dd019200a40ad8f85245948f631e8284a46f08fc1a68631246320e43ed522da35648564a8837b142146ae1a08f6aa20720742ec50a98106021c042904b220606b485451078e42282e38d8a0aa17b253c1bd89fea15b274c1bd8948996311ec658505181820aca7cdc183138d3d9619d839a93b71c8c4ed4f639ec63d927c2c029019242b40ad85351f02231446e80c9215a05840b38f8507223e6a4efc7230e42277a7cdc18320a20e6c1b58f8b9f16236a7c2c029019242b40ad85351f0a3e6a830c083220e3d8e7b190bd03564182883c083010a3d92856c5b91f3d419e38d88ce9ecb3d94883505181060214882904f035a42aa7cfc72311e53e763ca83a09c8b1b147224f9b8e4626fa7c5c32511a9231639188c49f1300a400c86c50d8604f27c2c089010a12e42b54f8186de020c04281c09ef71c6c4aa4f73810602140de4f6b8dba1bea4b8c71b12e13d9685681ad20a13d8e0d381a920593d860d590669ebb1b7429d86fa9eb707cc1184f59a57a050a7abc05701612c765958b1d077a2c2a7a8c1f903f61af27a5c07f05164f227a4c1eb04613d162fd83fc9e8703e498d4f3f9d5a1cda79ec08108fa213279cc0ed04d602c279bc1c906aa066a79ac2691e6707b41294f2d8e363cb2798c6210c3a33c2796c7211bb53cae390871b19fd3c9e031850a9e4712e470e4f218b7e177264cc475081e32641fe4f1f88ae025278ec40f07f93c6e2aa843a9e331dfc3a98094922b011c48a4f1781ea03e480f4f138e5a1d0a788c05d00693c362e78f078dc61af2782c2ab06da190c05182849e070a2c0f28259048d3bfe24185f307f13be60e3810302b53bde98f81489de30b041b982e69ddb0d541294eeb8dbe0ccc37d4ee981da02c2773c23f0c9646aa770c38905920d6276ec0ab03893b4e56d8add0c3a2b52765c33f05cd3b262de85da9d7f129c28884cc9d6704b41734eb1826a0cec1734eaf8dbe1be2756c4b90acd3a9e07e819a9d4b12cc26c4ea18bb23a46427886e9d1f18e43474e218b9a081c2f343ef9c4211721f2c3e5003e0fba746c05708c23a2e1d583e69d071f0c16a4e778b0a16c273ac80d08b939c625984da9cdb0b0c91d4e699042215c2ec86970995399e25984de9cbf0cec1754e5b82aa1b942864e579046132a72ac8390c69394635b85e70bca01741d683e69c9712c426d4e4586d61c3a720c36b05cd38f640387a29c770f742f54e2f8dca055418d4e238a1e16c2710c807101138760ca85669c33173401a4e17907e208c2664e158b9a172c01a4e1186ce1c3a706c5410b61382609784da9c0b0ed43ed4e038f0637fe08a81b09bf71eac1324df7855a0e726f9c16d037d37c6156868a9bdb0ae41a64de9810201fc6cd4d9d908636626cdc5bf0c693666254855c9b2f0d549d64d8b8ffe4cf49579345001608926b6c08108fe213239ec01b042517f639e85fc9ad7015c0574d2b8f6a1cdc1d5846e99af4dbc3fc4cb18752105464d4cad89e221a491a814a9957010406c8ca902824b9c3a64ca9835a024a651c28f06fd328636286c10431327e01f80e1083e01aa64ec03f0812326e1fc8c99968601aa64bc04b015d) (q (ReplayFast.packedGroup 6 0x3eec87a80f5028a1dbc919936f0e8e518c1c19165236e216c10b511180c6018429781729f373e6c826c41b084a478a42dc25704ea216c8474f9b8d82138c21284231f6e018c00b80251f3643e48f790d509f613e407a81450ede48cc9b7874728c60e0c8b791bb0bc21af416e821304ae09d442d909a9157229c2128423118605b48f748a79186018445385ab1fb1229e7db84990926230c030900b114e123c24d80cf019a40240b68fbd1156138c2cc48ab80c2018c7e280f500ca3f8c98d8299051a3ffc1cb8fee914f0184709808100fa229c45590071f9a18ec2b091109fa3190c055846e9187103c206848f0926033c06680611f363fec82684e31186165a7dfc027002e18ec31c83e8918710342078061081640540b68fbf21ba3e6c4a5855301ea230c0a28fd10ede158432e91132021445e06780271ff1444e1d4843aa2230334011819d13fa4a02879c0cd004615ac23581b903353ede06780cd00c21c042cb87789f6b3e9c7db8fa103523ed27d3d0f31f4e06ac7e450f3835a069c7d250ef8e462322875c2010bbd28063918a0094630254518811a9ff318ec2254fad80c201ec04088a71f5a11847fc50e580c23efc2068fbc9937004c0028c9aa1bb018c0308fc7081a3f124a5c0611fbe10347ec48df8682252c46f50db88a60fb246bc2f311ad42b631c85e4a107129c93b508186da419e15683a0a09b033c0668598a08716648054fbb9f76103c20d90d29f7701847de84031f75335e66b8094a07b1274392849ea0271b7c19b86f89f3701844dc91f1084a402a4dcc40f081a40624bcc6410e1d237e4dc897900c2404c8f6840f00c210b446f497992f20c8c7c5c06300c205e24bcc06323560d044bc91c921d613a44754c9d874a327244fc89f05a926e67c580cf019a018c2cc89b90b2d3e2e06780cd0dba16624f9c7e50785275e36f86fa937312e42844979819e03347b5859892a7254c8f885f523e5254e2fb85fb23fd252e757897912961c7c4a94979819a033c29d85991f161be436d89b912f20fd44eb49798a9e25e24dcc9b90e3e26aa4ebc9f30e3e275a4bcc9850e3e25e27c5c06500c6472487b82f3232d3b761ba8edc9f1349fc9e14f7b8b92182a444c6d5111249da778c7470ffa103c9c14ee7a6920892770c255049e0b24745c36706b53a0e1d2840507ed228e45188169cd3031c3374c6588c228161d5844893ff49f411749fd86d21c3a2aac555031927e607c814a93d70ecc35e49e5818603041d5805b0069277e02d83e907da135c21649d3888a3252461c0f9034e230a4e5c0eb00ed271e0db8ea6937f20e431749bb907221024d9c8070f7126be1b18ee0933310c431745d58f721f0c39c88970baa1bca4cbc06300c205ca4c5c5bf0b8634824b8c70306c61c3a4b6c6e50d7925ae1df89638b7e1762349c6930d2a4a5a4aac3311de125461de86210bb125361df8e68921f1c34481c1c1037e014c05848ff8b92179247ec80f10b923de2f385e500ba3a2a479c64b0b7e3a8431748ed8ae6155a470c8070c5d236e1ba864301560a12463c3cb07b600d245ac05701691bfe45a856d07323e1406580c9118e236c47e83910cde243c37f837b0c9e470c17990f28dff22d437f802b045e03241c88087010a45ec88f83472321231e4b889028dff15b44b8839911ee1bfc37c8903118e242237fc56d12e2240c47b86ff118f185c47e46ff91ee22d41cc8f850196032448488db11fa1b7430c88ed072219bc48788e106f6193c37f90f3118e23ca47bc8b50ada25c41b683990192253436d839112062424065861d11b623dc487891f06f623fc3358f8b0c96470a4a6c56d12e2240c39083990df224224a4c5bf125f176c495ce8310bd249e01c817e9247153c910491f8106021c320820d050d23962a386fa916b15b44b8896b0e4225b445a872512c52376632806a8adb15b446e48c78196032427185750b32477417891d6916b15341cc92208adb0e6445a856d11ca2444463854d0df6248c7c280cb01921b6c48f866f072224ac32b837b21e6470c1799192918f0e644888f811f0a0324043892f118e08fc1c888cf06f6249a497c399122225247c280cb01920214497855303060e442cd894d12a208fc4d9857913fd254604380852246445c1779124925f0e644aa8951047e0224042892f138d25568568089010a24ba4a8c9111f0a03240438391124f45dc87282f3234d23967c088b511ca0e6406580c9010e249c46589511d4628141c88a110cd63b9c4fe4951932e02444a8823f13f925467c280c90106021c840904305e20e44841494f86d60b922b6c8e513ca0e647ae856d135e1c7c4dd456d8ada0dbc1cc80c9128f0e441cd493d8db61be22b6c4e3116a0e647c280cb019200ac042856d0b26251c36d8233072224f44a6894f06f642b40c188ce929f470487782f3231d253689a90dd05e644724a3c3990df124f649e89bf0af227aa49ec5710aea274a488c02b045d1c9e42687268adb0e6427186f90196032404480850d5a16642b648b5916a253438f8954916b23944a88399127a25247c088b5128e24424a4c5331ed5251e4aa81830aa6032c0648087010a251c2cd8579225e08fc4a7493d873202240428949125f15ac35688ef8a9a1bea472cf7b1f0a4a8c1cc904d1f123e04833922d0d863e044728f8111de) (ReplayFast.packedGroup 6 0x26ac278885a910307a41dc89ab09e20ee487b485b8b323f7222fc0cf004e112c200872d004e033c90e8e07091e117c61c872d08c216040f4806110b601ec2068fb290b716044a5872d08c2114c2c081b701ea07a4066806500c2008c4408fa91f5611d407383b9051a216c1f984f103ae3ec40d28fa7111315840ce4881836e010406c83b91515216e072931a9063084c2f5482d819a4e44036476fa7e21e847a543f38f161e1c98e884d07e60512396cf270b03103c0f44491835a069c82b441f836e043c4cb427b898a0f9a0f4c1e904f610948a9438386d206fa13dc27b083e07a40db80df084a0ee40eb878b26ea0e0c8dd441f891e0e5c20f43b98b3a0ee220fc1e9084a107c0db858101ea09ec248458180c643e2248d3e705ee476a20fc065233109ee0db81a503d210940d6909b04f607a420f80c3002e02bc056864300c21d8c23091110e1d107e0618017015e02b432180610ec610042338e070e1d09ee0f481b70802030c0328017092216d42dc872d083e06940d3841b0b02415488d9139015e02b4230826f04f644ec8949115010211cc14992a0883f12442dc85b50ade107a2c0c70d004e005c2c081b90ac2423c23590a28e5b12442da856f0b7206dc0d6841f86de143c0f485410a6a153445e88bf1192129c36584f5105a20c441088950de6107c9244491877223c2247c85b036d0e4e9b78092837303340618023002e06e47f980ac8547129c44441e980c206dc7fb81e91fb20a8c2ce806100c63f1407a8145263a1e2c70987630186005c07381d7072606940d68faf015e482c05642a380c2018c7e281b703d23f6407a8145263a1e2c07383b903ae06940d682a31f5d0ee62d384d28547039c03080631f8a03d40a28775262248cc0328fe30186005c056825707723fa4151826b093212447f788a9051a074a1dcc0e700c2018c7e280f5028a4c743c5876f26c201947f180cd004601fc14981e726364fc4247834303ae066c0d38fcc8547030c00b80ad04ae01940308fe304d63fbc14680e505450bd60d682f485f301fc0f3872c85eb036404a41e99f7616e42878fbb0a8215340db80611fee3eec2ce8fd901ce0e4c7e58e130ec6100406180170b6a1c3c2b7911d200207a40d281ad1f5e02bc32180ac83d306dc023806101ce018c7e28fbb0b3a03d40328fe303ae1e2c3b4931d0236050425383b905ea0be427a882d110207a450388ad0e610e4e03080631f8a03d40328fe31fae075c3c5931d0ee60e4c7ff4fd780c23f5a7e5c0611c261d8c7e5863b18721a3a7ebc1ad1f5e033406180610046005c0d281a7213202b2545c1ad15153f2e2008027002e0f9c7934995808203644ca4fc38d6e137a7ddc0611fb23eec2d388f09f77018427180cf019a410a793c0611e4e400420c900c9e4f1034453c403200906de45381b700c23c9c7fb84031fe93c9e79381b71f753ef603286e10c153ee61468fb89f7705b47dd49a98ade033c066806300c2009c01186b30d521c0432d921d25061434278859513513ee61498fe6914f106c45348ab84be025a453c40f036e3c9c8e2816d21a506de0db8f2702da4394453473b8e761282453c8a700c23ef2453c1b702da3c9a2c0c0cd00464a041b4819c836f3c9c03081b709ae3ee420790ce836f229c455840100c23c9c2b7840f1f723f5c2d385b500c21d740318fc309e2120488e8e0713561c3c0db853b1f96278407c81450e361ddc3fd8580915701844554a078e361c845034f27914e15bc2db910b1e4d062e070828d109a4c6c3a0818aa217103c205910aa223106c7b34f27a1ea15bc793806300c23f6480485ab1f8a139c4d5510b80c248fc80a50f393b6177a453c8a70b72442a84ccfcd1fe70d9c0cd4fed8c7a1c3a7d6c06122421d62703c027002e1b0c36083ea914f43cc88588a722224264200806500c2100c0b685410eba3f847038ff51fae44743878fad05320a347f983951fd93eb620180611fea1004013801707ce114c7d680e708ea4b62891d44d0ea94486067806500c2009c90e911f817e1db2888c8a7222243ca453d0f302da103c453511d804e005c1f5863f07cd4446030816d1fed442e84c90f791be279e4f0871b13cd43d6211842523dd43ce03090e51f7b3ef421290d4a1cb103c87250ef8f1a0772851c54107cd42662ce84d29f6f1ff499e9233268a00240a24ba78b92179a500c6b70d5614224e3c71f141926463dd82da8c1b183435586089187190c91c41b7819a008c00b81b7138e0d9409e44d380c2230c26988ab9fee229e21291ca90b7018c030810f02e1134e46180631156134c851899121ed134e46188a71156109486a885b0802237c24d84931186229c45589970aa2131420d80cd0186008c00b803b01ea26448a891e109a6265484c8a01034a069c057913d08c228c62b2819c940300ec5d3811a932b06b4518499190b6100446f84990926230c45589970aa21b0c7db80cf019a164c25984df132a2644500870e9323009c00b899107d126568778723132943be38684b309be030c00b90f521de1184056836721e543be235856121de415682a910b0356419282ac1ad034e415287ac70d06d243cc2b0846103793e6e973814293231b04387863f0c722642500c63b1401216e27188a70836230c249849b0802018c0138017004a22ac8888f9b07d6)))) (q (q (ReplayFast.packedGroup 6 0x3bc2395c0e90e5527be0718c98900b038c402485b8106216a455c043115527b62418f4493bb184c79849cb81ba28724e4c0411951271631d868e936303745d94879852a21e2438c0e710e126a6072886a90cf00e4433449b88e6126a1f9c1cb07e526861b98eb285eb010417a48e5868223924cfc1cd26a526761b58eb090a30084428496180fa020475b8eb500fe3aaca088ea91d263b0435886a9139125563808703034200c496880d10e6e072403649218e06009412a8023019a4a0c97e806300c2196c2c180f90ec6009c38080cf0e6e1db423d8fad00ca1cbc14689a90ef2166c271806d01d222dc1c8491f85863d8248cc371123d244e09689549203012c4e548f586823d72471c7032545234e4ea896113b237ec9188de88c1318f431d853f0c12031c05980b11302007c22746098c7a18ec29f87b50896260400f80b48a7f23d446880b084e3246448082710a7e01ec040863d0c72234c304821520e5182631c863d140514fe48c89010c1209c403d807f11a6246429f89210c720854501906c91a30074127460991a6246429f892104e2117c31c88e308a601ec127803303da07ec2258489140641c483c906b0bf6182447d47a98bf62c22138c8d3123214fc3d485b504e21e8e4f889dc84e31e8c13888d10f4515a60ca856884e3238c3848705010201ec03f86410c7a10e413889ef22ba37a4439880f08ba175c8d847a991a6246429f87a311c6114c4ce80c70f6a112c2da8033003e0eac1d885670f5223d405a81b509be240446988e308a602d431c821b12251ea6471863d0f512676471845312423d5c05980b1003a007c02a89c5089e093c489890093031c344bec19512cb159c35d923a9227238c03f86391226280c8af85b52286169c4ea83c11339244e03e808100f601fc22e9127101220440ca87d50f5637ec48949218f46238c040807b0c8218f44f78de910e6203c22e83c1077a26844c089930f5327742d289b08f47238c040807b00fe27dc490863913da080413287a30f52497c407845d076e0f041de899f12fa264c4ec89fb09b212c4259896493f7150c39189fa9bf701f403f8dec938b007c0298e67089d23d6063824f0066112a29fc91911a6238c03e808100f601fc2b7853f13ee248431c89ed040209943d187a924be203c2ad845d138a0edc1e083bd133e25f42598dfa8a7f234c47189190ade26c429f88d18c7201ec03f88f511a23efc501c8f5040223424e4c5fb0c1e23ea29fc8e3010201fc4e48a030a7e202440386330c6a191c2dd85c311f6282636d86048a7f2724501808100f6117429f89f10b7227724f8c71f141114fe29f89a10776153c4c0453f8a8614fc4c0849313b9272638d8a08936301f4040807b0c8218f44f78de910e6203c421845d0ab60edc1e083bd139226844c084b309b214f42a189dd0e46280a490c9f70c7a24824b2c0811362480c4e2492980f601fc4948fbb13e1244e03d807f12ca244c7ddc20104c937ee2a284d8932714f42d84925832a160248cc71d1219238e48c863f11c5246647a807b00fe3eec4c989190c7627dc4928de90402263e6fd88749233264c03d807f123208044c78fbf84ca38f46f449938c7a190c4c94fbb9f76234432188e29f7701ec03f820104ca1e943d187bd100e37a47dd86990b7a0b5447d8721064624f44fd4fbb80fe01ec10082650f46201c6f487a5109e1ef42ed86110c3a23ec4fd86db0df20c8c16a82b7202623627d8c2c906313eae14f83a09f4f14e42854f6186ca0d6208ec4c902393d2e017801b04312a2e1798a8a9937326c1134f278d72182a773c6bb063933d6027940699df2a840bd4c97891219a2584cc9b1dcd2a2e0f182229427122c503c1d10b2d26de02c813c936b473c8ec862b235126ae1e08f20892312447b0910c912b187c44a4997881e41324a5c8c919ea192467d48c98c9e192c67748bf8dc6172430248ad915a48fa45ed23b04d2490a429c8ad10a64052456c40f21e922a658888958c462d62440c3c1077e2c2243ec6110c3e1874679441f8072107a42dc06101d64892416c0eb192d1cb60f682168b0312cc2b344d38ba200d224dc3a708aa10ea247c39106c648ea22fc1f3049d107e06b887c878b0c0c6cb4049809210642eb83c487e7121c2b0859687e30cfc37c43b99426289c1008a1484430dd47f641e98c1a181418a86e102b506e602b80ac802b00542c090dc836f12a42654141872e1a3a089c041151500560f48581081a01940308fe50b02252c200872d004e005c20f83b90a820f9c22981e9091e160422f911d08d616744168e0700c200540898141010201f47e781b90e1d050607384750d061cea089c1b703d2123c2c0872d08be039c41684011c0e03d4089808107e60772089c06118723fc200ac1e9036e03d420f872d08ea0ee429a854d0802009c00b854107ce114c24d83f101ce167405d84d30eee1e440a081d70442005408988e689a707a407384530b3a11d43fa84a10e421c74506449b81ce16744db84d302890ee60f481b7083e1604396847501ea100401380170936138c297853b07ce114c4a580e7077205144f084d38eee1fd439084a0893707a40db848f0b021cb422f8475105a100470380f500c222047ed808110b6134c24c849b09e226d498d8fbf051a30e47ea485b8b0207a403080cf019a) (q (ReplayFast.packedGroup 6 0x21f47e688d29db737d400b85b51c221afc7e78fcd0e36278a6fbc36d1bed38463818e109d831b6c3074ea98c362d5272ec089240a136426d83ab024e00d2579c32515e535a62ba8d689b3b187430f8cf89a830eac2a384d8994b148c28d8d76802f005c646cc8d06ea02ac6528e5d1f1a4a040e04ca586ea1c0c38786bf1ebe3f342da8fd6991b3efc50e8edb1cba4b447f48ca51fce323438e8a7f1a8a32440c1836d12ce1aa43588eb51d523b0430785fb1ab132367f38d6314f632346a0818306da259c75d87111d8132967df8fe90b6a08e42188fc5088e3b1c6524cb5a4c60d32652ccb513ce366c43a87df194a1c746538d931b3a2a62652cca5152a363c6cec1831bd932d638f8725155a369465a8dd1030636746cd4fe99f7e3b6c6f84fbf8e060d9c7df8df512ce3f9e7f3871d0e3635827f3cd630e4235927eecfdd0e3a1c7c6a54fdd9ac61c946a74fbf86ce1c0c11c8df508623f7490689672472028c49a869f0d823f9c38e871b1556368c08a84a91f7e3fa27f3cfe70e42369c5578dd3095204546cd886f10463fa671184cc9fcf2ab46f28da51ba204542548d9b10de208c266850f0a2a140c6c24fdd92ce3f6e7e68fd79f9e1c747eac71b1b813f3e7e68dc30e4237127e6c71f0e4a1c8c6f24447888e3f2e38f87251bc13f167e28c1f983e1c746114fc58e3e1c9461a4fbf904a207c41c925f0c663eb638885569f1b00bc12a4e5d81a239727aec4a71075009e0138f5c9ec305547d34f5f9be2122439b83ab1fa13d7606787369e8b1b842814f318a663bc636e85029dbf209c42e4edb89123972768c4891be13b1e0fd82549d270ecc1d585e49b3b367443941fb83f607b42f34e5d84aa00cc39b4e578a3e14846714e558d6e1aac2814e4787aa23fa721c31b1c73071c081819c9c63223c3dd882105ae38a634d84cc9c37480c9308ebe9ab712243354d559aaa356a29bc6dd0a6e140a6aac64f1aa933c6325865719e1384e2a784289b6b192c32b8db49aaf192c32b8d56998314642918cc091db12a4476473b8b4e1cea456c4bd0d79214e45688529c1712a46cc9261099518d62df86350bb1381e34f870e9bfb39544204df5855a1a3a6f3c4890d15005e6f3801699df33bc0bc4de79bce11140448dfd01560dd46fa81c09bfb009412a4df586ea064412a80d303da37be15582889bd737b493493b28c6b3a4431a4de7832a48442b34cd38c92356231bc5c30cae18da654c1151d7d30361df9248802f005c2b387010d4a48e2464c8c919ed2f862a485b092770c944a249398f86251200bc5b5002d24d649a871d0e36377a49ad3b51bc524c615b88f3907621ba1ebc54d0b61093638d87211869028e49d871d0e4230da00bc01701461c0412688b3011211144988c0d086223cc1eb49279b621c6c6d743d7847205f46498a1d07ae249c49a893913cf36c438e8dac927316fc31a88750fbe37b457f49359b7e1c6c6de4927926a24e2479c70110fb1afc91c44479b7e1c746dd43d797c2306460e85bf0c6a21d43ef834d056a0af45eb83210dbe3ac2126c0170e020d9c38786bf1d6e1b04351869f0d7e09341aa819906ce005c0518445088e0224218845304ae11bc1db89e71d2600d44f2805d00a20f5c14482af0cd632a4669887d0c0a3d6a43ec6c10d461a7c35f8607124e04545478a99152a21f44794927924e3892669cdbd0e4236ea654cc19183a308c60f8ed311e5279e35f89e69537147428f8a64947b147428f8cea813705d42138170802f005c49889350135287e604871b180d24e61568938943b07cc12a49dd8e362ab249dcc350e3630ca49cc36d127124d600e82549263031412a802f0335026e380809b11671b0491c426f81fa04f20bfc51d0a3e1444669409b888a028c2378017088e1c04229836d0112303412b870f0d7e09bc04d8255005e07cc09e88b3126201040bf81ad022329fc38d8a7c81370fac2008c9304ae0954017813d116624c402081150222219c04d8751263a24d45014939851207b410c4935884e384c70d93bd1bdd09be044870f04ae1a7c3538c0d1926095401781f3027a0c8449888b3008205fc0d68a49147a28ec1bd85a71ebd05fe76f8ed11d8e037423b829902fd005e0518563088a111c38082390112095c1b3819906ae0d54126870f002e3a4c01a803701aa1b0435f845304ae11bc02d805d00a20f5c14482af0cd609bc76988b3012e1d449ba8931126a287c0d68df5084a01ba49ac6bf04de1a8c34f8115126a181443e49358d821afc4548a9a90fb277443e8aaa926339ec2d38e5c9167393c2d38e3084df3b8c2d38f98802f1a7c218801700c6019409e83210a1a019403180610d7e114c23783b71c0e10041378931124e22cc08a8723134522ce032806300c2219c4598e0b1bfa0bdc6f749279cf639bc7328deb08ee037414c89269263390c6f38e251c8e393c7148e3901c6120407a84f105324c6a137c6c10d7e24c449c8a1d127624d42df8635094e395c43740a3888a09ac13780a319513ade6a6871b1a9d3ace38d8a989d633084755c71b18453a4e0cb80d299530224606839c9407280c64cc59f0b563b7a606cf370392008c0694bb38d360b5a544c6c70d9a2f7a50ec51f0a223032501cedb0b4e3e324fdc51d0a3e2fba4fbc0d915110476023811c8227036408949f181c6) (ReplayFast.packedGroup 6 0x443610086870c8e18bc43787bd109e0b6c37785daa1bb16d45e050d38b6a36c282bd0570e060d8c4b385b51db5415e38d87230b6a308a7f6c61512d53d7e9798b7c937f308c32b8c1a91fb117447e85dc92fb0f04048880a92770b6432389bf0f7d0bee43787bd05b106be0d7897d0e0624ec17d8a7f0e36437217dc93b05f6357c381871b10223572727c50f08510bee6fa910d127606bc6fa870308620bec8698f5f06c63fb42df90570402259c72750e586461be2727c70306c6415c8728091135e25f462b82b70e1e3eac31787111c9e3bf402a80b49f5721bc43a87bd0f560b5413383231f5543964b38d04a0af259c5d14fed92ce35427afc93b086237d40d782fb0e0620446b24d5998e2099a17dc7030e3626bc1b18c09174a354c62c870f0b7e080415b86cd064a1a9c34f86a305aa0d643df87b906ee207441c87c505f6176c317821f0bea191c3078d5898e30a7c346493b835e25f449d8c7115521c6c4c78aa698e337d48868df5035e25f449d8c710e0610c47af905706c6439488885bf040226ac7f68854a223259c54e50e592ce29d282bc703102228da7afc97d0e3626bc51c8a77153e294410082b7064a39d649589aa9c071c6c5234c7194921c0c38d8811148d25f61b4897c927737d48868df5035e24ec63887030862380c73a8f5f01220d8c82b83c11015415e4b38dca9ebf1c0c4088bca9ceb263c69649eb876227aa701c1150e3634bc6e689af078239d2638cc310e36263c617493b9bea443449d4bc997a61c7c5df496597a643dc5e4493b9bea06bc82b8e0318e210c449d81150e063d7c048896506c6259c7e6c5b50e293d7e0d7870308623d7c2df8201135e0d8c4b889670d3e1a8c62882b705b21efc41c90f70c5e43946944f5f8e0620446924e6f8b5e06ca29bcd351a4e347c73782010f7e1f0440e88271e423afc1df8d0d0a6e32fa701cc71086237d40d790571276380c0488965131e374a701c98f1a6931c66fa81af20ae10c449d870306c6259c562481186c6259a405c11508ba202c40888230f0a133c6ff84a502fa159a49dc71b1ebe2c94048893b12cb08041e08fcc927704544d7836318e2259449d817d1c061f027afc71b022a2f1c5cf89af0b7e0f045c2893b0f7e1f0440e88271ebd415e6fa9057221b3ffc225910b89121a1a7ffc033003e3ffa87bc5c30cae18ba82bd0570e060d8c4b38adca1eb024422e4eab8e463aaa872c6470c09415e6fa84310a7e16fc38d8b7d17fe02441e0845d10123fb64038fed0c5d14fe38d8c2883f714fc1b48195038106be0d781fb0e06415c49490dd86c6259c53e50578e3624a453f41fb835e37d482b81fb047210c431a90dd21ca263c6ae50e584721c0c21890e51b3621d43d5836312ce43d25d0cba50e3e2e8287acba31a0a0996100809104c943964c78d50a1bb10c46fa823920ae07ec0d7863521a7301c4c7c6bf12e118d631a898f1d671c6c6af498f8e36341c5d2898f1aa518d638d8c08835f37d482b81fb04721c0c2188363035e24a431a8eb312ce2a9a838c71f15253ace49483630e063acc4b3907087730ee44d54a6d94ee1c7c53650c5953e1c7c547507194ea2a748388a369d670d8c3818967148d18d649481af1bea415c0fd845f0c6a1c6c5544929832a25c435285668c6b08e421889290c692ac63918eb2925325c43528567032a1c6c51c8a7720e22a7a31ac23912e21a9434f86a30ace065452186350c26182c52241af86c637d482b81fb11a214fc22f82390e06069409e8929156204540d790c49ceb2f3473280911cea1efa68ccd190e3e34ba862c3630e06259c4b88bcb218a34b2732cbcd1cca31f273dc7c305b106be08a8671086206ba739ce6f0e3e31247328b969cdf2e7c6298e6584020adc16c47279a3a1c7c69a47159ba61c7c6d745a99a2a1c7c69341af847225c486986a51ce6399473d8e251b36159c240807b10ea05f41aa8785035e39bc2d480d90e2a0a6439350d386c61c0c4b38971178a3494862c0911c492ac65588967185d2ac62188967156142d65be871f16e942665ff871f17e9423e614871f18312ac65bd8c2720e62ff2494c53f08be08e42188ab1022a24a438d8bcd211e34ba766c36305920e241ad4929822a08e438d90991b3621bc43a87bd0f0a1eac49d89291d99428e10089aa9d9b0d0c4b886a51ce6399473d8e250ace12040be8355035e39bc06c838105323b3284ccbc71a4e423e0488e2512e12ac69ec8ab10e362ffc614907381220f041f78d9aa0e316fc1e08d9b04023a442ee498f840202444c78d9aa0af00bc1275043901e11720fdc8d103f600cc7ffc3b3075620c20fdc44b03f648ba7f9c055015d3fc64ed82d89fdf217442f87c3104e0b6434d84ce9fdb191c3434fe9904e13427e6c9ab1f7f23f422e4eb79d6e1c7c3918d649f1b1c7c6de4e2390de208c71184d09ebf176437684d09e0b2abc38f8a969db730dc38f8c20991b42d486281a9207528fe26081990acd18d651f8a43078218d2469c70305923c321b3cd9b0c6e30a21afc01706ce0d7a459c4890cdd0d9e00b8e110d8222ca1afc3670e060ab414082851bce10e439b86a700620d7c1ac81c9033922ce22283670e06022491c82ad1e0a1a9414082850ace02a40cb80d3004a086200bcc8d0e0222cc00b8edb1bea323438085b51f8a))) (q (ReplayFast.packedGroup 6 0x3404405c539085118ce1b3819707ae16d431986359ffe442c39b46338e461c6c5e08115086236c42df910c87af06940cb835f1da21ed21b3c1a5032e07ec1b3835f0d0e1c0c218864709121cdc1d883b307ae16fc317886f10e6210c2da8edb0d7e213c319871f17ae304436984a90aae20ec2bc82b518161b7435e4633982e308c90188f5181d0f5e1b1870312ce415c6134367832e0bee88587b483f71c6c56f41afa1ee304c4768c1a832f06bc0cb8d5f0e361c7c6ae83d71a91065e0cb863d0c7607ec0d782fb14fe1c6c38f8a7d07ae29e217dc2fb032e18f40d7843106ce18cc2df86350402202c04888fd077a234442788e10e3e234c1eb8cc291a702445f0868d18aa1efc15b88d291c302446658c59056e1a343df88d385aa0c8c491468d876a20e4133862f053e191c34648d19992110475b480b8c76341c682871f07ae340a31ac63d17420f5c5d146338c72354c6a8871f07ae351a1b3c2fb035e065c31d86390c7a1c34218871b1a0e354c5d280910b7e08041b389af18b20adc1928fab05aa18bc3df8647076a35621b3c2390c690bee0cb863d0c7607ec0d786390c1210c45b98bf3180a29046048c03012216fc38d8c070e3e30045f083e517ce0ef422e909310121c4447042d78472366a0d7c1970c7618f421881fb035e0b5c554871b154e1c7c1eb8a9285af18ec16b82fb06ce25f46978d190e360f5c69643678c7618e46918dcd01221c6c38f880b1b9636ac1dd8be119d10bee31e8bcd0e361c7c5e583d717750b5e618871b0e3e30bc1eb8c1c835f065c31e863b03f610c41b382d7035e0bec10083c11356158c42a880711a21c7c87b863307ae2dbc54848d18c660f5c54c849314ce1ffe1a089228c6716d471e42fb832e18f431d81fb0c720bec54f90c50e360f5c54e45a9a51e134217dc1af06ce0b5c0cb863d0862024440583bb05f61c6c38f85a9109e2dbc319479b8fd21ffa319c6390c662f8458846338c7231a46d48cdd056e1b4c2e190f7054221bc7ae8d728b5318e47e642fb832e0d9c16b81af0862024440583bb022a18e467682fb1ba62f841508db11afe3afc41487851cdd0bee0cb86390e46434a0d7c2d706ce065c31e863b03f618e40d78a6f14ee16fc100871b14da29d45f0884f14b6292c1df82b70da63c8442a8739094a129c7988a68835f0d9c16b81970c7a18ec31c91170e1210c408a86330b5216fc1008563077e06bc5b7871b147e1c9c65e83ef18a216c415b86d30a620b644fa8d0a835f18ec31e81af109e1e6c5f08c4319760adc17d90f68f371c7c68b8e73136643da0d7c71b0c7634a439390f710de16c43de88230a1e06ba2d4c115086216a438d8d25109e312c15b86d311a2234c3cd86db0a1e1be42668323127220a2469c98b11e63482468c4a5094e3cc468446338c762c922b1c1151fde3c821dccfe910b90b5e0cb863d0c7607ec1b382d707721c6c5b7863d15890ee6468819685af18e431e84310ac618cc16b8a35077228e216bc3c10c7a10c408a88d10e36234c1e0863d05ae21bc87b8abe85af1ef441184d1099e143c34d922106460b5a469c9651c462f22468c63d158d213e16489af07121b7c19b845f063118ce31d863d17362e7c87b886f0e361c7c4278b9d172e2f847f68b8c8ac718ec31c863d17322f1c5198bc3022a43dc43788230e361c7c5e28bb917c22e3c1dd924909a2133c5d5850f094a3bc21b3c1970c7a18ec0fd8a150862065c31e86090c7218ec0fd863306ce158c46888d3078216fc176809108ba2024403862f0c8e183456f871121260eac1f6801d045d234e21885630c762ffc38d8b6f17f92346614871b16de309a2b1c6390c7a158c46888d3149229141dcd0f710de213c1dc48d38782024422e8809100e2b7c87b8ad691a3158c31d8bff17f243dc4378873109e203c84c8a4717c23fb45f245638c7618e45fb8c29184a290c87b809110e6203c5f5436786ce2b240cb863d147e445c38483ef8dc61c0c0448ecd135e158c4688f5111a600d21b3c633032e18f431d81fb0c7210c41b38bd517b22f6c5ef8a3b07820fbc87b4633832e18f431d863908622ddc5b88b7d078218cc38d8b7b16df1b6c4c0c3410df118ce31e863916ee16fc7af8b790c5e21bc42785d90c2a184c5b78b7b17c242d20fdc1fb13010d9e0cb863d08620b241b38ecd135e0e240ca823908be18cc4378873109e203c7149043148e30b438d8c2aa0871b7c19b8318948f170c82183c10bb211743098091148d410e31d8e9197fe1c6c5fe4e298c7618e45fb8c29148602445f5c45d0e36423c1dd8c2717c22faa1b3c63b0c723b344d7819504720d9c5fc8c2520e629121f7c09107dd0d9e32b836717fe30a45248873078202448214e198b7e08043178e911c511b5e15b86d70e7120462f685e707c238620cbc1970b6a1c0c4088eb6a2230adc16a50dd93b60b6a0cbc19720af1b044b848f391e643da782c6e3063924a62b186bc832f065c49485b5131e38f65588f049c5316fc79083b708de1a1c347808b0c8e0a7c3178e3d04cd065e0cb8e29131e378c6dec71f0b6a36f2714c71b141b1c8c4f0c5b51b7d06be71482d8832f37d40d7905721ba16d42228089131e25c43528567032e283438f89e1222128365069111a4a62712872d0e505b5437608a84310e361c8c86985bf21ba) (q (ReplayFast.packedGroup 6 0x264e02980ac93171ba42b148e1825e138200bc0171c1a005c47089518a8e24ee1a0922091c3009c2b147278c7a38422a1c5190a46333a013c543002e009c4078727089d15ce2b98d688e4f0ec46a04543802e12cc013893b1a82112c24488db0a86151c4df45438a8639c4910816908590fbe1008abc87af14b47784027802e38341af83ef12761ed4244853707de24ec22783ab0762005c38880268437364438f8da6804f0fbc49d844f003e2384019821b0f6a031c0588489004e1c543938e3d17920244100907507ae41e249dc80f002d24e637185d10d7924be2bc85731af5009e01380171c1a0d7a491c45f06b123b62df90f70c263a82346c24f2475009e1f780171c1a203c22780330f6a122429b824f135e0eac1d8801f0b4a009c3468e5d09be143c087871b0e46248c68f8d93178231bc10082b7064a1b3416a893b077a175467384ab0a5635f2346c80f0b4a1ed42448537089e00cc12783b3006203441b1819d1d9a48ec15a86af13161c6c39189231b722f0463785bf0c2608043464873864a2bb2407c6c30c7625c2388c12f09bd1a36192892e8c1315e46b9453f8a3635ca1f7c3ef15ba005c492853f1c7a1b0c4b886390c761a3229fc3ef002e1b0c4b8863d0a7e18244c98bc88c131b0c4b8863d0c7618e44df8541179114fe00b83ef0d8625c431e86090c7218ec25985670a7e21cc2df817d0862080449c89930e4e024440790f70c5e1c7c32387111b6e41d4476821b03d6183249cc2010b7e1b0c4b8863b0c7210c44df8939012223f438f83bd0a82339249cc5410e4d21ce36189710c7618e443989930e2921ce4df85410e29203e43a88730f0a203c49c453f896610c45e98d351ba6080404885bf11fa0edc1de84d90a8a34021f7c017124a0fbc29f885d8e36292229fc3ef002e1b0c4b88639086214fc38d85bf0c7618f45ff8b7d012221745f8899306bd21761de8fbf12a10fbe00b83ef0d8625c431d8639124a1a3455843ef802e1b0c4b8863b0c721c6c1f7868d932615044df43ef8966159c36189710c7618e488b863d02fa28fc21889230b7e21741f787231a3e2f04637809104020adc19282d50d1a1efa42ec5bf0d8625c431d863d0e46347c5e08db90122080430988fd1d920edc42e84df0f06043c0d849bf8966136473883ab00b60fa24d9c63911fd25f637086bc927743747904939812211740d883b7021e137a498c54509b523b6259805d00b2137a470c6391ffd005e00b8b330e3e16d459448db8c721a1a3d3c6c10d9f18e44b845a58c721ed422784891be23ffa29bc63d1be106be4b18197a156217200bc5b5002e18f40cb863b0f6a113c019801f0c72086c1d583b3091225f450481af0a6e16943678d190e3e213c1e08bbb1b6608cc100915b22da17ec8b246cf8e3e36aa2d2ce13127514de7098938835f065c00b863b089e0ecc3da848912fa282431e8033049e007c31c821b075618242188537035e1c7c2d2884f1c261e9c10086cf078245b438891688d9f345c65c8657077e45b22d2c71f1b1236a442784a90b861b3c87b893118d106be0d788550e3e423c85a9099137e0f044d591ad04ba425a29bc63b089e0ecc3da848914121ba431e8033003e18e410d83ab0762182438688db11c2213c709823311da080429b83c122ca45a48b6915b0b4a17ec6dc45378a6e043c08a81c514ed2386470810f022a071454f48db9c26236a4bec563002e18f40cb863b089e00cc127863912fa0d7c38d871f135e1c543938bc91b2231b42df83c1040212a415b86d312c9262e117860e92fb113c019824f003e086c1d5835f124626bc4be8dc51a6a2f4c1e082010b4a45a24bec5bf0e462f046c98d1f18de080425483c1056e1b344b2d2b51e41248e6e983678e4636c200bc5b5002e248c35f836712ca23cc83849658d7e23cc554493b983a2fec2498bec927336fc697849319f5248e2da8563002f263c00b48f38e0627f2476cbc1172a124c5cf41afa4be201c0d748db98462ffc17dc49317e1005e82b8367032e005c2da82fa91a7380c52442fb9c7a0da417d48d19a02168638f8ce485f71c0c38782fb06be10c42d082150c6a2f2438a820107ae3bf231ac71b0c671c8c5a945a18b422f2470c87148b431c6c3918db11c322f021ebc5a50e2237121afceab1db5005e15681971bce1ed41af801711b50d9e0cb83d70c6a0d9a2b1d3d50e363e321b3c3d706ce065c2b1884f0b421c7c2da8b4c8b4310c46d08dcd186212a408a8e650f721f0492f88270aae13342d089e08ac70d9c2b1871b1b79158e1b38a0d1bc50d9e0cb83d70c6a065c1eb85b50c660d9c468871f022a06942188563109e1e9c10a8b490b7e080446984a90d0e191c244862f0e6e21bc4398031003e1ef44118843027a0b6487284cd0aae432415b86dd09ca3172469cc630d0e0adc49d47a78e3e2ec45c08bb909520adc36985bf0f4e20ec41c883f1f5a18ba2b1c71f022a2f2438a8d910b7e08042548563076e0efc67286870c8e18bc43788231c9e1332468c197034a0f5c2da863306ce045421888d1109e234c47085bf04021a1c32384890c5e1cdc43780330062007c3de821b027a0b6486582b70b4a31ba470c4311b62365470d88f51afd234e2188bb71782386c47a8bae91a304542188da717921c546e282011c36158c6c383b7077e) (ReplayFast.packedGroup 6 0x37445cd8d2709261ffc676401791ca23d400b42fba4fe133a00bc2fb109e049c38c926f17aa164441180171a322eec6a48d77183a36341e082010af21ffc1f2821522d1005e42782fb0e3249bc5ea88231142005c6248b8117ae317462a8435078208042bc84ab0e7e3c8200bc84f05f61c649378bd5114216fc4118591088e005c09386d30ffe085454f82b707de2dd42548bdb12c92dd66818d37086a2f9a54fc3e516ea2fd46008be117d522862df8bb11ace34fc6318c1117961b642538ba0904735f46df8d931846353c2558822888f307c2238fdd172a16fc25488230e3a346c6bc8c6b086a2f1a411c5bf1afa2f046378d1f0db2080415b92b513551e965e28dbe8e330bec42783690e062e6c2238fdd0b7e208c5ca84a924de3f141a0839b07420ddc14f8a9f0e3a2ef46bc8c6b04021b642bc8bb90f4a20fc45082610aae18ac38c4a9f9afa2f046378bc30db2080415b87a50d3a099c3e1808b05b2043c0e248238e060da45cd8fdd088e0bec0ca8b9724f6129435686b70d7627041ad923b0d1a0e2c11c845f147211142b4848b0c1e243c5cc886f10460d0437d8a9f037d0bee47282fa971b080456342fb91ea1c7c42783690e0649bc5f68b9b0a2e2fdc3ff82fb17e62e3415b8b9c97e71c7c5b34b9d8e3e16fc5f98b9d1a1a124c66a4b9d895216fc38f86d90a222e7485d8435077e32fa5fbcd13182e35c46338da11a8a0f0415b86d90a22129c2df90ba97e71c7c69e8d07086a2e725f6c7250e3e3f147e58d851ac6320415b85bf0db2144425390bb077e1ffc67f4beb89520f0421a8f2110aa497c2ab856f002e0f0421a821522cd2fa641381b697cf15e48b84be593b63c825f0c20115a52f1e2bc8bc697b70f041df8cb897b33b7c7904b9d8db212ac5ce473f8e7e21520cbc19713552f5635f812712e2191447a8516979730448518d0e92470b244918fb0978f2ee462d4bc59b26347c16b8d4e978731bc6be8bc31845029e05381c4957b0efc85d490f9b6a2af46e1451786d2065416886bb06b60e2c35f89710e06145c5cd890f0ad12f0e2558bb9856e1b6441d4bab8a5a392a5ced25b2405239647286ad17392e8615b92b4973b04bc2a384da973718ec4b34b998b7e18c2168c19506d238742b58a1505a12e5e0ca83690ad638742228a150b31118e23181c0929308044a44b7d82be06fa54ec4870b2527ae24489eb0e6d292e2678edf12c5290e100911085af10d41e081b71c1620940be883905ae48ea504cedf0bbd049e0938a9c8d9f0b0c4d0421b9b261c6c10d412796fa049c5948a43032a05f44278b7d14121b041b4834111ea0e8477c86cf0682111c5ca8a4b095220fc41182b301de05c40bc8a9f821e143c2664a438ffe2824093836914862606357898094972e5454f8a4b0e3a346a5cacd930e3a363a5c7c3bb23ca115c8484b7d94122a7436087ff0d9e2df25c6cc530926311a17dc71f05f642625bec7250e3e34cc2498cfe96f3031c2cc490f8b32031c4874b778976484a5b9c48b0b25268619d89a096e3121c3da4b4d89761af2576c431076e119a564d2b70ff1290e521868d2486007401983e70bd12afe46385e4957b19246dc4a9f9a3e292c6c94a9d9fb60da438181389527121c2254a91821e06fa53cc3bb249129d6332925294df17242f44a6d8c722e9a534c6390bd9296e19a838906d20e6a525c4a9240d292600e803307cd291e36085c91e0d29161928aea94871ae42e6868c93f727ec5f78c210a3a301a4fdca4313f6148c5f34a4397d214846004a158192285228bc01705a3121c2cc417f8a2e05fc66082d0948345542d391fc947f0b3c1ac4a39804a034a28bca3f1472145a51fcd371a9a146c6614a398a2a148466649c1810a00ac346451799ca144c6bd42d19a76145c664412785a249bc381836905a228e40938fc485a30b441b486c10e0628fc161813b13820ba2168c36914122904161813b09be27d417484b5096e0b42520c12714821c0c1b48a391f89290609387a7148204ec0514a4194120da426f89f50d7612d425b8a3f05d20b46909821101860b4251fc1270f4e028a519c0ed05650b4605881c4859f0b3c168803493eb021404181c2924b0714075817291c3031c15948318d961b3462e471182364ae40eb41398d824182093c2d306d2049c259922d124a06542b58487142a16641f18a3309b2137c27d81390e221a3435c88311f9e0b4c09384b3032a15ac492848707c6137c09c8369245a28542cc84d909f61c4434686b9106228cc38e871f1fa920c631c883087c70f741ebc3ab0895049e1b486c10e060f5c09383e320c23f3a1f1c3d7024e0da436087030e3a1c7c38d870f0c723702093c59114660f8c1e88591096215bc91488df0a5a136c0938711006a48bc06485968e231b0438182cf0b9a1af21ebc71106d21b04381870f0c72111c1eb89511f9d0f5e36083690e061c3c31c8a090e3a1c7c38d8d8f1b82346c427843518d61b4c47083d907ae338c6bc8579095647e42ab840d084227d251dc12f038928e631c8966946b0e2419a8fb0946712c429684d8942b074492b47119412113c1d883ab0e21283631f8e4694131b0431f88f291c3151c47049fd8756113a1ebc4b107ad27d627a882f107d27864f0861d0c4633a24f0cdc90c4233da4dfc6c70d9a31f2495c6951255)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4b417545d59cb615422bcc0ff02021af22acc4c10acd145e67b871d19f5110e2358d2b088648aa265c4cb0a42145466744cb998a146c69c44638a1e16e2223d241123d107e87982d486b71b1c3658d8485af097c20f42d184022b120cbc5bf0c5d063e310861d162d009e01380170b72150400b40cf802a260a013ca5b031e1b3c0cb8027019e3acc4df871b18622f3463e8da104020adc19284a90ab1065e00b83690e060d6c35d86a70a2e1c3a0c7c027019e02863748934804f005c06783690e061c6c16880270d760ad435382c305921c3c223851708c602845c28c6717be175462940a18c8a12a40cb8578804f0b44067871b14b6005c1b489a106b6118c0138b8518ce2f7c16b820118a6132c31d83b7077e16d42338c47031e1c62013c0171f020da432282d70952065c4a08bff0c7602840134719890e4c642cd4645976e305c0cb8201064a0adc5b784a7077e35c498c8cda88c716fc6048c59174a35141008325056e252436687190c4212ac66593191a790b4606787210e360b4452d8c8085a3033c3748fe70e421c6c1b4870305a21aec35382c30e1e30d4322819708c61a362548da485a3033c3748fe70e421c6c4d0835b186a0b446d24579895216fc5ef857917fd0d6e0ca835b0d191756100884e8af31b3485e455985aa1f042ea8be885a312a40cbc5bf1045033e00b83690e06033c35d82b50d4e0b0c1648831032e111c38782d10a2e15645b285bf168a12a42bc93190f66132c85d820117a61b4c5c147b38782203a2bcc4a90b7e15e426590bb0402249c5e9457987820efc1c38cbc8ab32ff46178bdd182a30dc1e085bf09521b4c85d4517832a15ac88b855885a3005c1b48ba3134635746828c0718ae359410085bf0ab2350c21a82d1263233241de896511fa043c28b42d19a760b445e345599f020da40ca8e1d0b12161c4e0892a832f033c41886a706d21c0c4f382c30f663f9c49a801710824c640cb8559095215e41df81af099608045e74197985e30cc60a819717dd1ece16486a7056a1aec1b487030e1e3f9c2318935002e0da42df89ab124e26ec16887390f66207c42184cd021e06fc0be926d0b69118e1b4819508c615aa4f3c6450e1d21062c28f22819f033c3d2d343002d15e6680871d19f915664dd8da689972f640db4383884a37e20cbc4a9035d033e067883110820e0c0cb8d811a5a378c6cf84a7078215e4265881f24be15640be868c832f0da42df89e713421e9416b83c1176a35bc0cb8c148f4b0da46888d0b17fa0b442bc86d1152231441c487a493cf369c16b8d34938337cc2dc4383802e033c1b481950705210606788311a76357468285bf0d1a05f40ca8d4305a210d4903883f108220e46cd8239135e315c5dc89a1180d1a3600b836907071a3491d83830382007479c94310741065e2538201032d033e1b489c1002e20c41ad89e70c7616d40c7859b019e121c23580170c7602862da818f0142489a0c7c369031e28524f3c9351356279c1688a9f0e3a360a54fc5bf06d21b442bc8fe70e3a2f3c4d080a304022a4463f89af1d9a0e2411c817d073a156414f8c4f10812a465dc82b7107e1ecc2ac882702fa2a4426649e786b626ee38e8da2885f152c21749ab802e361c6b28de5094e06bc1c38d00924f1b443698c5e804f18ec2358027090e34aa472c33d073520c69328016835f0efc30f81ae8ad3031c2cd435b86d206541ad838b06d2270400b81950d1a493c01280d3088a161c2b4480f877e32f2168c4a9095634ea093c9bb240d005e16881271356005c493451781160712168c0170ac6239454f85bf1356145c16482b50d76005c4f3871b1fae2f04637880f04020c9468f8b6f076e0ef426c8ce70a560b444184b6f97ca0b5254fc9e711ca26ac28b82c90d4e0ad400b871b1d6e3f3c5e08c6f088e08041928e751a3d279e28b82c3002e0d7a4b2c2011fe23c82495d2530741145e28b80170ac5145e28b926b11ca1c6c2df89ab0a2e279c4b2892b1781259600b89af1d9a08e40be8fd71afa086c40784ab1a3e10d46fe920692572a7c10088e50b7e26ac28b89e7002e20c6418871b1afa086c63784ab0e31248e49585da89a7173c2694517802e145c2b147a5866a0e6a28bc8e5153e26ac00b83690b7e1e94491871b1d6e086c3758bc116de12a410087190a2e31ba491c7a511ca26ac4b2871b16dd1e962df88e5153e26ac00b836916ea1c6c75b8fd704361e9422384a9124631bc411c6cd10452dd62df88e5153e26ac00b819512ca3b341688831094a1c6c75b882318dd2dbe6a785151af92a7e54f871b16dd279e4b289e6927324e401a4b6f9356268461143cd879a137a54fc9ab002e26846104a398066085a28bc3890dca145a4b2c369138206544b2868c93cf12cc16849ab8e46239600b88e516a1248e1c4892292cb0da40ca803306b60e2c79184b90b1a15ac51c927b0895248e34f851691cb005c38f8b6c914318ec23744bb89763c3244fd3df0939213e1e089ab1dbe06da3b7c28b0edd208e15b83250e7242ec2ea888d05aa175c379473f8c262d2a38cc2b7064a227a28bc3351245111e31d88f2802f23d44728017109e049c1b48703088e36ac6348d731b62279c6a384a7173634549378c190a2e362421a85790aae20fc5dc85c316de36a2223c017024e0da4381871f0e4a) (q (ReplayFast.packedGroup 6 0x39f2559c40b156533761d9856b0ace17a4667c3ab15250df631e837c998b1c343474cc18b0e16c24a2c115128932ee0aa817892471a444914cb988e6127a296c52d24b93226116821298db0b1c01a812105cd0cce1998eae98d7173c3054b8386620b045c18c4e87671adc2b3856b07662a4a634c48708912df63628b7c909315f40c492f51091319e8dd909b04a6096c8d74c63871a0e7a62fc36b18a9317625e850898b70cd41cf4c55865e31325ccc5bf103a20e45cc85da98a71c047224c5180ba1692627c33116dd312e2fd85f52395197e074865e9893084c4778252977f00ec07b81a701be06245df806a809311540244c4389ce0a9261bc4811d0530ce23a84e91d0530c623d83a907ed30be07b8188985b0e9420284c90785271e070806a91d723c439188ea926304bc49844f5894e13d2443c0df110d25d64ba8575130923ae47888eb138d30ae1ec90ac91d723ac2ba890a938f237c4e34c29938e23c260ec5451839309e0328063184b1ae4355831c98470ae439c4c219e2601aa60fc4f118012e665cc81ff04720a0260ec3d91d49306e1ec88fe98331ed431d8d2a982f07444b88390982b3d447704c138432085c608c37117eb0b0419882e693e311d44f8472b85221caa5c0c6dd17e919161b98644915718fc71d485b83a2216a06dc0db1155272606c89c89243190471048ef86ca248236fc70317010ce636f833911dd301614e943890d70a3c9e4931110d5300e20d803f00d530064f8840f24660514008800319112ffe03e8f4297f7013c9384bf98a7210b25fbc2ab01a52fd6299925c97e704549e14bed86e21c3a5f5c05b07cd2fa6337868697cf09541434be584d20e5c1ae4be1813e37ba236c083011211b20acc159063922b642188ac97b7053418e4bd98d5a1abc0864bd781d602c25eac5cb07a217925e5cd871a02144c6b24bc78b4a15aa0dac1b50bd92f1635c86ab06352f0e29a8a00977f4bd43a14bbb8c061af25dcc36f03892ede25484ce976b1b8c3054bb184aa0a124ddc6e3240a26ea5d0c4b3096e4a02497c44f00d9208e49788231b212e7606887b500d92e5e2e68658969b1b945a64125842204925cac213170707ac38c4b7d85823c32130c23f04c121663ac88590c992ae61e884b509bd1c4e04280872475196631c85e68b4b02242d2461b8eb201b432c87128ab3186c5b04193832615624b6c4b912d9272e38793eb038121669598ab904b61d523a2c045139505061b781410c721b043a289710e1e216415692ec90b30dbc0e081c517024e3c42c839a92430b0c173485183924a023d7c23f1bd51cf6017873c8f1f01742f2474586de050431c86c112e21c3c35885eb0e7724840e081c5010a2e0407e938f00b601b42d2c3ab0069114622785cb075617aa152c0f50289057e1568288828305041b786390d821c3c35a89a082831e9c360863906de050438787010d62057c71d85a505490be656f871b15b90a96360863906de1c3c35885eb00ae38ec15286c10c720dbc38789010eda02040368713174e19c41cb875901d2196412b82811eb61cbc14694811c7d057e360863906de1c3c480815f06464c0ca0d875500fe015438086710dee42041d08213016200cc0f584530e5e447c149873710a20614238873a82bf1b0431c836f02821c3c480875d02be0e5c747415f8d8218e41b7870f28361d5403f87010ce2114403682950b4a1d8c22983dd08ea1d8420181850eb5050631c814106de1b0438786b10bcd050602a814106460dbc48086390d821c3c380815f21020e84109803303d616d4915911e82bf1b0431c836f0e1e01540a0832302be0a9698190810161057e360863906de1c3c02a8141064624040558213006607ac5c0815f0ee205fc61f86b50e3205e40e692ca82bf1ad41b785510e320e6c1d092cb223e03440e88f3e828305040af41db80ae06d61f385cb0bcd057e31c8ba706de24040418671034a1b0438786b112421d7438985eb1d1a01b41cb87590dee03a40da81bf0b06057c32d80f905f216740ed87890f1e4bd498881890b2a196412b809f05020a945788f5b0e891966958912285f31aa4359816d0f5d06d6746806d258e2e0492280ab04a6448a0a0c36f120218e436081b50e1e05043ae943105f1091e3158246836b24040da81419d1a0dbc31c86c10e1e1d740a0806c836b0dbc48086390d8219640da870f0eba1aa4359836f02da2df43d7c7710a1205fa32cc90105f3506c02a836f0c7219c4360870f0e021d843ae87550cb2011c5c1821304ae02ac15685a50eb201b43b6828b16820e9c39781bf01d24b1c15280f305f21eba5c1c36f037e2e06019802f0e024a0496380d116ef48740364b7581da23f2548c6c115221b044568b768ad303142b442a38b860a8a092c37302492dbe11887189347268c5e94a9f89e23d0a548c2c112d928560c8856693cf1c7c5874125a4260b1c09249bf8dc626ee42186bc824b049417349b9807601aa4d5c1070d79268e6f1823f196d260e4dc91f092cb10342128ff6928313e427d81f0915b1b9445649278bce1ae4172491f8a8216e2163c2c5058e00d2421c2cb108523f6734868a8a3b2e4c5df851d1745213e0e7817890870b3401a48419f8e13c480648318b4e4532411c5751add203e37284bd059a1af238cc6e524f11b1e055846a8c8b) (ReplayFast.packedGroup 6 0x385c2ab4e1d8e3e28ba70dc109033526264bd871f1311229e20788a69c3303bc709c05100ed14ee2a6853b0b21383e47b83e4930322bc4c0497d896225f25f2c183246d27d609d89f487330db4042833517ca0e624fac37313e9382e065866e9a83129c28a84cc991b0454646446d8c7e11b24b4c23f0112020c0438085012242148258435030625a2248c4911a8114f629e85b888db0f742364e03803200ac10c4dfd8c761a1a6f8c3630e2537be321920e9bd71abc35c86049bcf10548264981930224226e9c083010e0a14605c0830032021c0158641043209fa4c0d01313020e6449e86fe930303248098087010a302c4c0848e886710cc1304dcd8356416a69fd0551a7d37263578f269b7b408c2eb902e9b7306a40eb4d6f89ae0faa61ad33d07f1302e043808506bb0d8c1ae4869810e02141b28e6c8e9f21a43a78554902318fc4084c07a6c627125fec63f0bc92c3e31e896691570f747e188aa953703b40574a5f8b9a081c45549fb8e160e82488c32307411ea61e089628e7f1c6c5f8451d878a387a0efc1df180d141e353870b0e12021c0418713050a15b21f7c71b18690f162078f7c83bf0f045fe41738e362cca08bc50f0b72045c48881730d8a1afc75841738a3e1b1435f8adc822f2444264850f021e077c0b985070e16045408b8a5f0e7e2a6c0e28d6f1df216e41e283ef1dba027c05280630a1e1b0434f870b0d8a1a94281851d1de63b547078f67283609d410c80df1e4a0e7479d81eb08260a2c5788f0f0f523dc228ec6c10d861b141f683e50066100410c89fa87df1b0436282151e010f1628781731ade3be40e381030e16071439f817b00c61b041e2839d161e0fbc28f842d0a392c3e34f86a70e161a945fb826b06b24a042c6850287df0fbc5a443c5872e07fc0e3870b0e120f14140801707212a6e48881151536147c35f8a2c9537045428785b91449297e087850f03be0cd40bd49fb9bf2221c76149d38d320b52488c6bf08c62442492c0df00d5077e28781df0b7224920efc50f021e1c2c26489fb0a0e3b8c03984010d821b0c4e98f6d0b56039c7be847503be1e2c3c8933d0fea2c3c86d849c93a706940d681a70a1e16e403a8073021e297c191817500c2141c3858e531d7a16ac04180ad105a38e40e38c0b13a62fdc1d04a5f8a0e143c34f86a51dc63d4c0b18e9d0b720a942d5931d0f1627340d28509181527ee48081c50b721afc36186c513f6045454d8a970a42297a6d7c6c50d82013c10c81ed042a1c2c38489010f2a0a1269bcb431861335e38d8cca99874ad42ec4c038e3a35925fcd36f05e9297e661811514bd2cbe97287ee965b11841f646d78b7a1b5a595c0dd1862115c66b4b0f87462b5e23a83f694eb038c6014a3d822a2992492c6bf12231b0c75b451d8d8a1afc36189fb0d8214741008d51147a36ba473c48b0c09227638e8dd28e7f1a9c38587131f09141e28786bf0a0e34dc59d851f0b722cda283c50f11ce141c290851f0e7e239c36086bf0d8a227449281151da62b54488861315ad24963608a270c3a184c5158911145123a608a8a24913b2b2c08a8a1a8e7f16e43608b0f169223a439f45078a1e239c08786c10d7e1b1456e8909120a045451689250c2e141c44e869f0e121a9406392270a05227635f890512121c2444e868e924b1afc28788e70d8a2b7408a8a2d120a242408786c111d22c6444a8a7516d123a608786a30d3e1c2c35285090a061814305815311d12276385889c92231c2434386a31f7a2fe433280751221141e34f86a502a6249428349118d461a7c35285090c1605540a9891094eb1c2c38481c5120205cc0a9868714ea1a3a474c48b11d20714075842c924b1c2c49287091ade072c91348e980c6055448848e78d821a8c34f86bf0d861c2435288e7165623a4598861d0c42184c5978b0b165a14243028503039e122c069868f01de10b269bc6c3164d30b60238c2c98171b0c3628a831816045469b434d857208fc1a64db78d86483a6dad291045e07d44a743b18762157c39b4da98af200d205ac0530169368e320820d174d368632085e6915b22b401a461b8e0e1c14140861a9b3f12c46c9c6e502aa14226c8c6c31b1b1c04387471181ea1c425ebc04b17ad2dde5bb83ab00d9362e25392589af70dec15e83489ad3122c3354b5d9ad22d740d591049ae718fc2f64d6f8e1606fa6b4c1ad16b9359e0d681a72091356614c82289a9f07ac187822e8f53120c3d44d4d81ae01aa6a3c0e7284d323e11c817d068e0d746474d459a8a466c8f485fb23f535166a291950be646726a2c5f70bea47aa6a1cd430356069c8314d43a0a606b48844d3f9a7e40c269dcd3b2049350681a90b30352430a69fd0c1035242c269dd0a7035242da5aed05f034e413a30bc61716b22da43088b5e96ab2d641688adc8c2f2d745ab861716a92d76309861d16b9244648880d285c30dac17083a09a730dbc0e04d2d9ea2094a694c4870ac22812693c4871409348e38d8b3c9a434dec0344d1992aa160a68bc4e90a49344e1d4847b07f134469ff81dc9a1f23142a0817b0b6605cc26d8335039e041c0ad4d098c7a18ec5c980911979340e1878305073d33de38e8aae99db013c10c82130c8217924e6c0e7139933a60f9822e99cb085421f82c1065e0dac02c82e68027362c1fc800d0026))) (q (ReplayFast.packedGroup 6 0x8bc17685ef206a10440a8901d09d205243bb880108ea0ff20f4c67f1351009632382ed018a08bc674823503d6409c811807f052e0bc40f480251f410bc61768ce9204e0a5c03f822f003a031481682f120560ec403b816f080240c481a848309d2039c71045d180fa4c5a1ffc00d204e0ffc2f78f5a876340e40fec1fd20763e8406f902d01a2389c71285d105da4a44811803d046a08bc67480690bde180c813937524fa40c47838cb1090240cc1d890368ba33e8406f9031082a198c03890370e82072c9738ebe83fb3e8406f8661203e072c2e89037090a07f4176929120464a843b9cce900fe409a0fed02d206e037c99081fd1809198e06f84f109023002330c5d11f4201f481885f3090651122e8cfa1016e0a5c14e8291204e40b481481f3039a072480e901f064e408c01e887f071f0bb41174327a5220e3c79a41e983a240847119036804b40c400e8077080207cc813903b052e08b40f585d1005e17bc241802507fa0c9c80e81cd03d10c9e81080e71f6d009601784e30602407401284f103a240da012d01d09d240d42789037005600940698487206620147d0816f064e40e2182c1f3204e07ac811802b004a198479f83048cc307cc81381eb204600ac012903109e240dc578824b01e119460f9902703d6408c0158025052e40ec181830595e240dc278903086070a2c8148f3f04950c060e6815a82cf0bb4033847501c60c0c3a0937525ca4be40b38305204a0c047ad902d1e0e409a182c4150bee326a181c40f01c601c20b3c4751f42038c2f78c9d205e103c431945d07fa003400380112066138c03587410e964b9c11e92f90fea0c0c0b3901d09e2050c81b8487109a0c1424f84a308a6167469385530ac2166480f81d1031a0de481643058d0240a41cb902d0ee60a54750902482cf3e8420780e30bde218c003806b0e961fd4a2e9033074611d41fe8167206a408455984e50f610c0e1768143203a0c1418190251ab240b2313c487206d130e80e80ef13020bb403282310bde1b8c039807708020cd404d902f20620e9423a83f90ffa48cc9fc81490286407c27880f3206e00d40e585cf11ce0dfa22ec0e71cca39743fa877680e740e4027805114de0144817804f1b7a01cc20c8b10880f11d401e842500de1d2c3fa87490fd21d0440192e501c6101c81d86730be63bfc251849f0c4e27bca2e83a5206611742438809206e201c2ba86610cc60a5c6cd440788ea00f4212806f0e961fd4071848b206e19f448e438180ca0c3435e8885020e4814261432b8ce640e2193c72b0ce640a407783270136384a193d02f074a101a113c73303c6089c7b887988447408423a80e70446409417883771ee219443ba931d03fa1f443c58f0706560c9c0ea902703e60e040be8ee1045d0e060d887810faa37b438d83808ca305240a184f100123c5c81b81d3010a072c147829d205240ec07786509ee34084073878d0b5e0772111c2f103c60a64111879926fa48cc9a280090285270e3408cb880930e9c024422b85ee002c9a2937926fa003c115400b8012002c4e14f67a03a3d7e187902c9e7f01fc818903901aa031c06280c11e7e3e841bf8f5da05211d4340828b1e87096471f4f3fa06240e406a803d082a01ac3a08efd2042035406380c5007a17bc03f8e271c4a40c420789ef00de138c3a3878d109a0a5414b902d2076180430189ab203a13c481b929b0b3126ae187815b020a26aa125cefd206203bc7d0807f01aa031c062840f180213c4a0a84e3206e1d043a5884d0fea0a5c81d8a6b0ce2092c2cc4f3b9cea40aa769c4e309e23b4a798c477242d3c9e0d18f23872e40aa789c08103a61e34154437f80c203bc06940bb80fa02ec000901f06fe221c1a181a503353c4606a80709e1f3bf406a9031075227ac81c4c97851e21324f5c41507f22d0c0384929861e40b418683151dfa05340a8806305da389c71280890912034c06a90211e1e409c0f98c9713d63b8430089289e1f01fc14a81d325ba50d40d2946906fe407c1a1819a992f07cc64b824f0e4e0952783c07f052a4d1277ec47520613bc64428f109dc743bc40c4edf818e19b276dc40d20713b560b2903490f30fe4399c5f7207109fe0f981eb04fe00ac0778475003a01dc12b902703c2019481c89212042039c3ff82ad06da185c11681c510f20e441a18733052e40ec57890370882169c5a78b510c3a2d22399c07f0e664fc2769c15b203921e60f9902700fe07d40f0802f205a0d6414a819b158621e480f4ed185da051a3cdc0e90d02128a203c5f3205e36f42038eff0f36189a75fd3f9203d3af603f936691bb000400588dc9d6701c47d04eb1a9124072750cce9204d1ede39590388f5b3d6c813472b8f5a1caa3d8c4531d411eb62f9840d052219ec07484750f621eb43db933d10061fd477f83fd0cc6197c25183a3075215d422990331d432a4c81b4e83881e3e840b2840b206939d61cb902c9ce70dd404f81c496bb100c207900294172d745054bc18e462f02737c4f1167139b636086c503d60862732c4e90291397623a85ab0816128a43cd36110f12cb602b86c10d862cb272dc05b02792cb61d58b2c9973115465c4e4f8106380c14348a381c6108c45184a29c8f139c08b4e3ba7be127a714cf5b1e920a1a711c4852541388698d8fb71c2f00441fb45578952) (q (ReplayFast.packedGroup 6 0x1dd60148023004a0d3c06980d50ba2409418a847b1d06004a33fc71d0afd15561cb9028869f40c42e8902504460d3c8138471068e40b4081901f00fa0c5407980250cfe40ec2458489206e40cc0e993c90efe4abc2aa88b11c6d19fe23883150bf63af21a7c471068e40b4081901f00fa0c547138e2503a61dfc33f80f3006200bc12a824f06860d3c0c685532416113a33fc103203e01f418a84710ba240940e9877f0cfe40ec9a2933d206640c42fd83a91d060fe233fc0f3005e122c2449037206619fc2aa43478206407c08280f3005e0ddc3be87990efe0d1c24584890f6240da1a3c7990efe088c081901f06ee17448128105005e1f442f790310eea0c540798031068e3af40c6847b0aa61cdc81947d18cde1df23d8d0330aaa0d1c3ba47ad8ace1cda3ccc2230206407c03e83151dfa074a3bec2230ef91dd63ba90268efb40ec2e890250efa1e062fa90388efb040c1bb85d1204a041418a802f0eea409c23c8ebc8eeb0954745824e8ba305342e8467f86860952336c02f04611746017822e862b19b4017822f0cda0c5481d8297204e287414e83892059052e2e8814a862b19b4079802f0cfe122c2449031206e40cc3ba823305da3b6c18a901d09e23e5c2e8d23518610c56017866d0eea08cc7138e250206041c18a830f205a30542e847758cfe40c424490330752122c81b866d017a03cc018801b004600a47138e250bde40e420683f90ff24bd43ba8343059e15543a7810b203d1dd633f85ef091240cc2459037206219b4079802f004a09548138295205a0e444cf82ed195a407233fc66d017a02dc018801b004600a401780251c4e3894069867f04aa409c1458295205240b41bf8fa1046217bc3008f3f207240c4811929105da26fc18789eb02164074003887f203d19fe01480230cda00c400d802f1c4e3894167867f04621d3e3008bba8cff00c41a180f3004a041c260810b097a407439b901f206619bc2f790310e9e166c81b466d804600a40178025204a0a6c1468293207640a4813866d049e52ac335466da04a0a4c813802f04aa0a6c81d8489206640c41d4848b206e0a4c8138299205a02f4079834306aa407c2aa877d267a3b6c43c466385e60bdc79d45d1852a409a004d37504463c1c813874125ca04fc0048011109a0a6414790252052198c7d085d11eb5198e0f984c319d10c161118661060a1d049ba92e525ce050c008903108ea218c78385ef0f590c16111830500d519860038003007a050c81187771e9220042e8c5ef10c640c22d6c479053a4d12195d031065617cc81c432ba0620e9423a840107f24cf440b832b10e110460448487004a0dfc21543fb8f3640e2123c297048d0ec603f8f4286c33edc1fb4327804a0a441bf9028860b109481c4025804a40c2113d48500e1088e073902082af07b4134824e804b00948128157203a073481682992042039c1118fa1081e11d458485fb2076055c80e902101ce071c80f807d004a40940e6902d0532073c81b82231f42103c798867101a217bc336422382ae40741118165044d08ae2018aa4844f055c80e9021039e40dc2d390350b6e102c27281531999088e23a8157203a071c80f807d004a409481080e7039a40b414c9345267a073c81b80d108023cc43388223206a13941fe89ed0bde19b481d415788ea0094812902101ce055c278903703a2072c816901f1e2e0a6417b85d0844710042139039113640ba0abd02101ce11d4111902d0392407c5ff822b2042088c81681d1206e169c23a80e7004a4094068829b051a40ec814815708020ff499e8817094619c43354157a04211d40738c011f42055c81a8025204a1e540b7902320560bcc113422b804a1ccc8124223a04211d40738025204a0a64399822a82af408407385ab1d9e055a0fac78b03b9055e01290251cca055c0fa41f79ea209520fac2f7205907a612a873706862dfa0abc1cd0392074480e8f17277a40da066c0e128c5009601280cd1f4205440fa40cd819a009481080df039e40dc0e6902d00d24dd40ab8ce9204e11dc783415782a20092066c025019a03247138e25007a00fc811902f03d608c411786e3061a055c778402583d24074062801d03ee07ac012807706c205bc29c8427044640e42f48dbd16710096810901d1f42037c012903b03d207ac811803d00d21d0497383b103920c1478b8144804b3e8406f8479004a0fec0008003007a4c5c8118291052e0ec48148327204d0fee01280df07f601a40048f5887f7037c012887f253e407c14e81c92059088e815903109e240dc0e8902d0446408c0f581e886c307d4178c33502e907d681080c5046a08bc6749291003a07d4813807720620bc480e83fb02de40d4274841103a2072c816901f06c20d1c57d858b0b5a2bfa208cce9045e07d4062801d20620bc480e8235252201dc1fd816f206a13a481090371f4e168c2db8b3687f74074811902b013605d41118539205a40e453781d11b7a39bc81b42f1a04e07340e381cf02a60594816901f06c240dc81a834709ca2bea0fec2b3205107a681882f1207208bc1768151203a0fec278903703a2072c816901f20424fe40fe877509864c440f4902887f708bc0a8901d20720bb411885ef02921ddc91988010e8e10447d0841500de001c1fd4411845e0544261816f18c50bc611890392062) (ReplayFast.packedGroup 6 0x389c712832b203a092c3cd881710364cf498883fd1352138c4d5902c8657004c812903901de40a43409031081a11d406a81fd0bde4084030800b06561e6c40b881b10264cf498883f9046a0ff44d4800d075240bc816884d2066014432885a4865707f4039903b0026409430080ef2052035406385ef206240e481080251c4e38942ce85a7206e0cac145828f204e40b46748a13061225b42cc432b881a11d419592e5109a00341fc432b8d02103443287230c51004e8189039081a11d4077902901aa07f42f7828d002507f6818903903fa40942fb832b01aa03bc814828d08ea1034009432ba06240e40fe90250bee01cc81d898120420184012832b068a40a418a80d3206611d4206848b075240dc1fc921910e10d164c08061004a07a4069432ba06240e40fe90250bee09fc340902884ff40c4039903b207226048108061004a0c540699033044611d4206848b075240dc1fc85a721de1ff20fed0312072260403080251eb608c47a49027003a408c19580d300ee100413f83450ce21a040fe4345a04201cc81d848b206e169c11184711dc6128a195c07f206240e406a80ef1eb901ce81c80730be640c2193c291268901ce8189039081a01cc5898327206a40c481c872b2052103433982232042109c817823506564cf481b881708220d12193c07311f640c481c840d0ce6088c24189812042397440b87f5267a0fe41fe83a909ca40cc81b8487064e509a039d03120721cac81480ef081a19cc11184830c8e260481080250c1a5254039834f205e109c81a8e5d102e4cf41fc83fd075213943139032869f40c4323860d00e640e44c080250e5640a40779495081a19cc1119021046a0cac99e9037102e121c1a2ccb9206501ce81c872b205203bc0398076846f11d420584e9046e00347104237881608da18ac48906fd092e81085ab1da908de2748360846b11d42018898843f408423a848b206e3b6c2d383fa83d340c4812828d044611c476d87330025068e81d84892066122c81b8edb075202040f0822308e2002c012821f03d607cc8119027051609641d893c9268a1dbc34087a1267a3c0c1fb83f90c5a3b4c27784eb09e217f480e83451ebd06360129495020708d47a49023007a035403493751eb63bf48138f0704963d9a011d03104620e942f79039044611d44f5400ba06211d4005903b0346088c0118103203a0c54079931a8017002c81b8223004640c4081901d062a03cc0148025069e40a46008fa106fe121c81980812635008e11184e3004607a48128237205a40c439981e9204a063480f8315005e3af473e902703c60d5477690231e6a095c9529028846f040c80e84e303d2409417b8103203a0c5407993170047002c81b818d203e008c0148025010240cc24385610ad2034a0f4c18d203e042c0848103203a0c54079802f1c4e389411181e9046e40ec3a781a3116e08ca11bc1e92062040c80e80f3005e08dc7d0840f0cda17bc1fe87fd24663b4411741e98446063480f810b0212040c80e831501e600bc7138e2503d23e8411b903b0e9e068c3be8232846f40c4081802f045e40e4261872b205107a6081901d09c6088c18a80f3005e2184818840f001640dc0c6901f006200940408001206601ac243856108921d2c2c984530fea167424e400b805e002c812838f001640940f48103203a40c4278818d203e0c54079822326f201fc8138355143907a6816903101e6040c80e81e91f2e1ddc400931d00164094278831504464de478383fe83d3002c0f490248017040c80e800b05ee08dc816400ba062174481d85fb02064074278831501e6088c0059378846f08dc8148103203a0bcc79145d18206407481884f1062a03cc111931b0347063480f8031005e01fc0409027034640ca11bc103203a40c4278831501e603a498d802f00fe409c11b8254869f1edc8184237831a407c8188103203a03cc1a18355205a0bdc7cb82371945068e244825503321cda0c6d0310206407418a807d034640a4074818d206e120454f418da06211d41a7902d0052068c8148023004a03a433180d3020601f40be831501e600c400d8ac325ea1744176839106860b3c0c6810d0aa61e022e8c1a3205203a42e8434f834640a41a790250206407417b877483470d3c8128103203a01f4818831501e600a401282230cc60dfc7d081a308ea40ac3cc93168cc7198c81d8103203a01f4818831508e212242459427206640dc40083a909e23b6c1fb477581d23bf42e84663844640c433187b72051198e081901d069e409433187748f330bdc73a47758eea40c21a7c02f069e08c23c0c4bd0ad11df617693168eeb120c2e8c103203a01f40798315262d0d3e8188475020605f41a782230c02407403e9031062a03cc018801b004600a401780251c4e38940e9923303d23e5c4fc903709c6122c2cd84c1137e08ba1a7cbd91bd6181435b810c868f03a4038422991ba2b020f4c02f071d040e114903b08f2040c80f8775068e40cc0148023004a0d3c06980d50ba2409403e831501e600c401781d30efe3af40f490268eeb08a481d85d10f0240921a3d031045240ec2e890250bf61dd2114c029004600941a780d301aa0d1c81685d1204a041c081831500623894337866b0bde19c481890390eea40cc3d6844b1ff2114c60b82ed08ea103424f88910451)))) (q (q (ReplayFast.packedGroup 6 0x200e1ea90ac8f8f01fc3e347e980b635ba3f0c73d136d1f4615c82d88f6f0dac19e86fb85ca1abc37d4127886a049c31747b187120b24717417782aa4a240bb884317291eb65c18c5e8f4311d424f47998402215c3dd878193a6176a3bec215043218f4a0f47198916074469c808506de071438c8d69125650c424581d11a720dbc38c8d69010a24ac9ce819527111dd65b487738e362daa399c71d16d91cae3748fda8e3334e40e887190e564e7238cc06303a2122c395859b17863ef438c472b80ca0744245819507220cd46138bb50cdd1c66245866e8d8f11d4600441f8572107a336c36b11c9198e1ea8d7284b3121c12c4651833606840e585648c6318c43288b208cc300bc0198a4910220faa328cb1d0c620eec588463191022c72316c33b129d18a619d88ee81731494419883525ca1e2c1fb80b903ad189e4e692b9122917f623e8f1a8bb30f0452545d186e20cec83343498c6248c41a445ad85822df449c459386da18f46c8455781fa0672029c053015d155611c89af194d13be29c850889d7122463244c39046371220ac5891429104634f86a91185101e02280d903523c640c443ff805e006c10b43fb8c7a37d21efc3c10bb10ec61ef84de871f0dac72f434f86d6317c02c8bf4869b0b041988e2e868b0dd40df432b86620c9c0bbc059009e05da193c0350242304a18cc2c106621c62182c2c10b922a44536425987561cda05dc0bb211241dc12c908686070d8c1cd42f7822a155a153c1cb15390a36360897884ff2d7420d9008848b0dbc1b1819a847735a411d418d80ca0632119c2b904020d3411f8fbb03560b62114c1151f121342112c6c517d9088e1e984e0843f0f6426e86b7215907f611f8d7a83e705f46f641e9823e3b720d1c71b16a5062e0e8859882cf190c363415b8d721aac18c410388c227f2078c0e5064d030e1b7839c817702ec8d2825d22c502ee12f825b22c101ce0e481bc806f039c61e4025a52207ac7a482b319ca26cc02e821300470dac5fa401380ae1692005c0df183d002600482ed01764094012901d02b601cc948902306063a82004c01300e603c405d902502b6009480e8073018603040098fa10016389c7128103001240b401b902706060a5c811903b252207ac3018309004500de004902d01764094012901d00263e8403980d5001607cc0c5901f10fe00dc01e9023168209a4624400980e602ec8128025203a004c7d0815b017a035433080690e8200247cd40bb82b6002c1468299052640a481690270176407c79b8395038902ee012901d02ce40ac03980131f42035453892330e8e02ea0b3c15b053240b4146855482b73bf40ad4023831a008c817415b82b6059c81281a3004a407403980d500263e8494f8003007a4c5c81182ed2521068e039800b00fe01f4813901f03e6062e79b8e731dd9059e03980d502ce40a40c587470e921e349889021048a0a9a0c5c07301aa004c7d080690002059c8148025203a01cc06a80131f4221349a2929f03161d049be800500e208941fa903082cf056c012901d00e603540098f271f41056e03980d500263e84012901d205a056c911902482b7056c0098fa102ce00f4948902282cf004c7d0807301aa4a7c0ad8025203a40b40b3902505ee23620b3c77302b740b40ad8167204906360f58ef082cf004c7d08025203a0bb4182415b804a4074816807301aa004c9118fa0804b00940b39024804b40c40ad92e5004a138c0098fa1081e11d439983fc82cf056c972807302ce009427180131f42040c2f790311dfa3c720adc74100e603540098fa1017740c42078070804b059c818800b004a056c77e82ed00e603540098fa1081e02ec816830f204a01c43a092f90e66326a05dd031001600940ad8efd05da02ec812873300e603540098fa10532103c11440bb80e6408481880131f42103c005802502b60bb406a81030bde3c3c8198f1112521d049ba903b0fc202ec2d64167a052004c039829f01e101ce818816700e6409414680131f4203a401281e9081e11d40c69027010e034c4529460831b01cc812807f08ea004c7d0840f02ce0a34074946080e701940b380e900263e84012903913021a0421280d308e201cc818872b2076068c2458489046640dc81982ed0102063480e830f10d640b20c6c4f1029630c400188010e9601ba039d039206217bc0098fa1084a059c074872b207612240394167a052059c81c406f881e01ba0b3c0131f4226040b385ef031a059c2fb903082cf07f447c81fd043e1b8c0328dc900c60c74818801302ce3e8210fc1fd00ca4094031901d043e235c815421f83fa0e5c0098fa100ca40940318223205a0a6475841fd83fa087c306821f03fa26040129495206237ac0098fa1082a26040058e271c4a09fc811929103d61b8c778902f046a00fc400874b00dd087e4c080131f42087c0c6d025031a3d24811903104ff004c2038fa0843f07f481d80131f420a6c11190310906105458441fd9302004c7d0802503fa034a039d03328ba20043a5807283fb1224819903128ba20043a58425044601ce759801383fa17bc009807304fe40a2039c01303fa17bc8188073207640e44c08061004a11d420680d30912087c819881704970ea461a401383fa01cc81d8013204a180c300903901de40a43409031081a11d42f79021004a) (q (ReplayFast.packedGroup 6 0x19409f8381214a43ec87490df266a03a43fc936f046e41141368bd6846f01040d58f1e820f07ac11885ef004a0b8c200842700f203cc1258475020e02140418237214a43ec87490e721be411499a80e90082096c0d583930ff1041e1e580bd252207ac1188601004a0b8c213807901e6092c0278e6d00c2231c39a8d4f020e01b44df4735846217bc23a840121f643a48738081266a03a4145934a85e3122c2cd40bd83d602f2171c07903d60b8c05ec22f03d602f411842e38756013c03081eb0b4a02247368489252209244218c3707aa31aa0a3c14709124872012c079252203bc0128273066a026c6a7839a849747bc86a90f922a6039c2d581dd0f124dbc11b80ef004a09d412b89c9213508de6819290829711e433d84a2828f0224244844916fa019209fc3cb010a231c08589be81e7109c948813f00f20bc205ecc6d00f301e407e80f3006200a40a3824b25220bb4213840103d6013c0308143263a1e2c05e91ef227e16ac4e688e5034a426c9ca80eb00a621ec1ea8218817b03cc17681430eee2004166804f03d611d411885ef07fa13a47c9810080f3092c94882ed084e10040f5806118a201e438187011efe01b44288475046217bc48d407980c207ac6289291009e39b43a789f91936052c05e808300f20214125929105da051c21380e705c608dc12b8734817b3d242f78083010a092c94882ed028e109c20080b7017a246c45d825705c5246e48d87fd246639949fc914092370ff499a84e923ed22ee05b8735a13647a489f845703524bc404c42e39e920214125929105da051c21389ed19ea0acc506812d0ce20b8c22e85ab1ed244fa171c083010a427c8fb914108ae06a445d414b80c2013c0f58e6d252227e464d8f4900f2021c0428c51028e092c17684270802291c171813510d22c044f68a0d1236039c11b8735051646fc8de913309d203e40a547358e6a469248dc08318ce426c8f4845712351cd60729131236603e439a423788ea08dc98b80f922812c06041802d010e083414286431829291e10982191ba6302c60d83751cb527e665192908e9f013c73681eb00c203046518c9a84974a440a3842708021d3c0ae89f906ee013c73681eb00c23a7c87c8c2708ea039c7a481690bde1b8c5e2857918a2077487d824b0f1527e60278e6d03d601840ae8e9f21f243c461390e908ea08c41888309160217bc822810118a23bc487d8085266a437c3fe878d11c904060808121148e08623a7d291028e10040278e6d03d6018407289f902ba3a7c87c90f108ea08c418883090bde32b407e810121be291c3a7807d087e43fc12b930a995b3a7c0728c511de243ec043933521ce4cf45fa49f982ba43e40b481472522109c0278e6d03d6018423a89f919471b8c7a449f986ee039474f8c27178a15e464d81dd00f2325c3c34147a522109c8aa915302ba43842748475009e39b40f5806104620bb477284010bde1b8c1fe87fd246627e40a3910f01e6021464dcef1118e0b7c10c4c6d917e31ae0f5804f1825318e1b683a09893455c8a985fb228d08ee11d806c987b0fd469f484190824062032c065006a08c411784c1148d30de2448231140a13043a74c358912112a4e1c0e90832270a617c08724490d4e0e483531c3518263048db086b30d8c1ac4c278b5643f2520c59f1481307e030804d1b51305e5c68ade982b01441f6495392a64682602c71d1b0d30060e6839a97f71af417381011de12fd603f828b2689202640d8808939f28544e78c3097db1a3c23580ed03710f7e1e083b907bd119e0e58487250600c490e41b988d606e423341278956060c0934be38e1a29b4139868e97c3150426c4bd9891228125e3c54504452afe29c815502ea2afc01784bd01fe13bc5b74bc394fe14845334bbb8062007c09e4abf82aa05d465d804d027929664908abe83cb2f8c52c81151921078e0f281e322f12ed69228e5a9433035c50c4b959f12220a5bfc5291ced2df635c82cd157d0a6614c829522e92d765b6871f16a1141625c8ead1926141259cc4d124fe1f42590d27f05b12c762c285b483ef1abc35386b50d7607da584c72315831c846bc4105820a0c02328c6510ad52a7e3928d30953b1c8c38d8d7c9523208c6d34a4b824604cc01a44ef8dc213ba11bc0e7046d28ce0738e5c914f1034453497d8d8625f230dc7030c35197e23c865e943b0dbc5f0473b8e061cea013c5d3004d285623d9112845711d411549ef84d628ca4f6c04f087d0c56044831490b34bb442c49eb8c76119a1bec2ad06f9274e01c8d4c936f14bc6cf49ab8dc231aa4bcc4e5186d25b60d38c2e82bf18f40af4939838e4aaa494c06117f524761b68be68e771c1c39d415f86da057a47cc6211d510a9e2b082a691cf016493848e581b236e246ec4611d1a49ac41648d980ae0eac23083e891af0e5438748c38ac248aa45bc6ad1dcd09fe13f840b16b909fe13f84170846400213fc27f23bd14b636e852c916318f46db48a5802e190c479489b84623d242e685e691330ac4747477d8c7a0ab43be815e91231b6c7bd9291174d21ae4358c0c9103190c708487f8c7a48e243cc6c30e1d21ae881882490cb1a1c430c48b17d120ce08a84d085971aec16482cb03362f1a40dc81b1bb2195c6ef481b8c96193c6ea48099bba37943248de2900f0cc4636813124e9) (ReplayFast.packedGroup 6 0x1f6441d85bf19f123ae4858d010b4223c44858ceb11d6247c4ba48eb9a023214495833b17de0c8c1b78c4506f62614475817d138126163808df704421a9420a839092eb242c6648c8512560cec5f7832319b225d42318b9492eb242c4788d0119d63214495833b17de0c8c1b78c4506f6043c0df817d11d637dc4288d971e960df24a4c63b18a524ae61f839103a216d248dc71b27e9242e38d8b1a91630dd405581c08dfb1c7c67143b1847e0ec226fc055043112de16a87bf10721bf429b43b1886a12ac0c18cb50ab9082e4588016821b04341d88034819f0dc426f80cf096e12d410582050069241615c894891e32c5c3908b1891d7321419593768c274a0469c432b86562fba1b3c3750c250b7616e8366865708045c940b381da02ca00ac0150655053600a814c91cf005461740f3802a03ca09fc015027d237e00a88e691ab005452548c7802a29620bbc01502ed0b2e00a82ca860b00541824327802a0c9a330c0150cc1134e00a84d28b5b00542d64013802a004a45dc0151de122b600a8c50915300544df48a7802a385244ac015147d21f600a8bf68b4b00542d24125802a049243dc01516690b1e00a82c690870054421486b802a24aa167c015059d204600a8810901f00544634807802a2bc2400c01524a51ece00a92268f3b005443d4777802a484a069c01501a500d600a80348e9f088401342258c86089239ac29710991bf632381968cf3190c43e462386de2e6a309c64301560a1a301c6131625180666487b319d5173e51e8cc88af30e941e144d5841a190449344c18c7e3912174c36f0741033e2bc82e8802b033c00a88f511d501861df85bd10d5005600a832300c2033e482871b1215018e048826680c315347c5401580c2033c39188f109aa0184067871b002a2612030c8f50682130403180610a9e05e2260c34100c60184260854d02f1130600a88f112ea237a067c4c1019e152c61444c18982033a2bcc6bb09bd139e3208db689bb0dd40558643051113562a584c180c210b225fc63d04490f4635e83571a590e0658c8b590c2a2d7a09ac33b026a0e3c1c0854508ba0dac93a899d0a5e0f4222ec36b1ec90f4608283a10f2a05c21c9c6b90d5e1ad435d89ff0c150e0609a899d0d76136a1b3c05d18ed0d864cb88a72019087e2a2821e86571b0c2bc84d511cd002e8ea91cb0902472c8a590ed00163fea18dc04d00ed0c3638d836684a320b41289394861327846e58d9d1bbd09261c6839a831f05540ba41498292063c4548b5682932da444a8b188217370472b8d4a820f0cd467440798b6e3f6a012c02503d61e54117807905c2008a03cc1eb045e404c03c40bd90660454590407980c2013c0f58e6d004a08bc03b80c11e92041c3008795018e092410c80bd06561b8c03c8c6105fe0c241cf40798636018402781eb1cda0094117807701823d2408386010f2a031c1248219017a0cac371830d042601e448083cf108600d460f89bf01e6052476e810b06c205bc2488a1a86c305d42b485b50aa10c6e02781eb004a1e541098c6300c2013c0f58e6d004a08bc03b80c11e92041c3008795018e092410c80bd06561b8c18685e30426095c03c82ed120205a45a082ff02de3bc435e8c6102163b74745849106360d84515862314590d8687e9155213e32ac86b432b87a226ea18dcbe3176101e60128795009e01dc063810704923d2430081eb045e39b403c8213043202f42f19238861b0c340aa80f3070101e628786e301820184160833101e6052435e86fd00f1041e0f5804f004a08bc03b8f490182018408343078f0e077203cd20502fe15a42db400d9c4200341b04025804a01e421442e3a292422c0d4913480f305ac0f58231004a07ac03c833b0179025e2398457093a4f7c04b423780fe01ec0409084829b481426f4149969a22b20a3c71d1b9d01e601281eb009e02f403c82c1045d04fe52584dc82031c6c3908d3281e71c0435e84c1097e00d205ec04f04321724676407981e60b9c38688fe80cb01040d68b2a804b07ac11880bd1302109c0f5804f00c24a440a683cb07aa231c11b8213004a20b408f810100ca01e2080c11f0689009602781eb00c200944c09291020e05343008e6d027e19f4080413f827e1cec4aa410180c2013c0f592911302041c0a685e307960f540a38843118e1b8c17685ef017a01d4213840105c60c6c0ba8af102021e7433c83070656115c24f8817267a4c7499a81491d290cae76c8e971f0611747ba43079c5638cc726845d1c910b8e19a92908497145428f8b36846f0dac403414d80c2013c4c09291020e180437182ed0bde02f403a8427080239b40f5843f0432304c1b882df0662244c1958bfb06360e8c1e483ab075a1c044aa8af100a623543ce814d02923a1474c8e9b1d0e3a547158ec509ca06a4540414d8eee4c74400878b07f23b5c7bc8e491d6a06a44e64149a7f2052475c84e71d75041e37181eb117e181421f82190b9e0dc440340bd930207ac027806102ba02f494840f383d610fc10c837105cd02f6609814d118d01e673681eb182605d42f085e307aa2df4463830702161af438089fd00d901965a0809a804b01e402781eb2522304c05e929103d608c430085ef0c0600941718401084e01e4079824b08ea013c73680610796178c1ea8107010e50445be88c7101e))) (q (ReplayFast.packedGroup 6 0x5840b683a113564d8c00582e312ca33fc2ba8cd0949f1c7c67f42bd939219b2151ca4f14c62a145518a5514f60af41514aed810602242344ab9a39a46342fb91d88c0720243014a5f867615cc22e48c991de0bac4d593631415187e4b2800a8c3333ec38f8ce080c3018430f86191b8d01863928d771a9236cc0308daa91570efc5048c0c90db36ec38f8de08c23232467d446d87420e6c3ce839087bf18442de83de8217395c0858cc687bb1c04146414d915611b41ee863f157211bc02a814d14be02b406387372495065e42b886d12c62bb40cb48a99e1a134c45444b98b0a12e47a248c599062312590c63d010e393a58ec38702812c5e6a985151afd2c062df8cc295e30f747334ab393f21ddc40844c7898e258a546c2d50d2a1bca4bec5c912f9180e33391d28703180c1c0414b81d2052a330c02b0cc1292e0738a4a8d8f037c363481193f2204238ac30d0e2927e62e589f883ef0d440fb4105861604121e6c4b507992a06383804b009a0712193c32704310b2e16682ca94cb0ddc6474661803a198252cc0e5192d0f1621283c4949711d455941378582313a092c125026d23ae054805b08dd1606475844b01a23a9c2c04a4780b60fb251fc6e90e363f9c28a8d8482171ba40854a3d8e3628ee51d8cd50a2a332a51dc51b0a4234f2515d1b323a20a0c8cf4a23977203f469c49e7825e0d120c8c0c5032127260e883908c1309d4774457382f215cc18042f7886a0bda2b9c17b01f605e2105c70304150df62b98608850b0db431e828506f913561b884d487271a9c1c949bb9a76359c6e69100901f203c856486590ca11024d5c3530392231675382e6912b30041cd81d10a191e9e637851f18b104de1b98c7305d604dc16345cf8d2e17721a4c363069116a638d8bde8b171b847bd43d387a610a200ac0150e361566391838716a5106608a85a8802b00542ac43e391d639c2114c71b190100563b983fb002906866f3840d0832400200ac6350b9e08b400a8639135629b200aca6d04521b0c31c89711e6626cc37481410b92272411680150d0e19941f181a10b151bbe42c839c8b1708b4506871b15be28bc5838b67164a2d1c56386ef16790686361897109661cf432840158d8618e44b889b317aa29b44c085c90dc223147068b7f112a00540d0858b0d6a123c5bb444782fa022c69c42298ee6111c1fd8cd70b9e1e9c11685cf0c7229b411489ab841208bc7bd86a91c89242e4f38b1a8453111c114850f0a3e16e438d8ce68453173c2e4863914da4a244dd89b30d0e19941db86e9028208a448582af1455111e22381728ddf0adc1d844d18dd23ada223c5cf14da07fc3748141045a148437784d11b461c6c59e8af7145e2b7c15b837a87170e2c22344d189a21e9c2e7458985720dea268c5210b9e29b40ff89b3076e08b42c48209045e3dec3578e8f053e0cec720810f09a220941da871b158e2d9c1308b068b1308b42e786390dd205044d983b714da28342e492890b1226ec5f68dfd1216118433282af1a551bbe1fd89aa84531ba438d87230dde0d7c5588229194d27fe15c80bc9357173c2e486e1112a29b44d9805d0dd226040a086c1045a18d4511820913fe03cc51583e7252226aa515c639079e1cdc5f64a238c724a244dd8bed163a1cda2c4ca1b064a162250dcadf0e3e2b4a506c71b15ed27fe362839282db05b41cd49f9879e2ff24f6c05500b207124f0c7c3176527261ee8bfc92eb1ba47f348f7861e05c2116c22d0ee71c843b948c78c82231a3cec0c50565092e125879c8b131c6c2c4410b8a46042a421c531085916b613083b5104908b631a83870459162656f8b33145e08a4583422d8c6a247c11642af8b1216d2116c635045a16b42ac89750c72172447b8e8f12ea22fc5368981055e09cc42189c1900e16d2421c06d051916b615689c4845b1ba44ba81410ab21b044c086e3136629b402e822d00620f3c1d683ab251222d47bd88bf0b5a0094332870700da21641cb838d10d508b64d98a6d00ba172437186390d82260430589bb108608b46fe89c517da03cc3329363183126fe19a838d02a20c5a4ddc639215a2a342f342859fe60a1245dc6c11302229c45d90ac91ab173446a45598e36156458d49999bfa18ec4cc8bec8e9f1c0c3a748b39bfa18ec4598bec9333191c4cc499d8066007c10b4997803602c24c2c71b16b523e61b78a3a8c1318246c445818b02121c475419186de0644481460391f2180c47c8b1092eb18d41c385ce8a87150c670490b930237f44e28665100123ae259865101fa15aa44ac6650c0920ee0628b788efb0db43be45cf8e36173a3ecd11f10b11e76593851916511886384868e89bf0a0426f82848b9f2c6c3108b5a834303f40d045a18916034a164c2c90712390c766430387120c0a25fc2cd17b512de2c385b486f7129c08a8b2109990cc61b882c118220cc43ce82e4869321ec44a432b91e2242c6808c4511d616846428d0119d6247c53282bd06f633241a48bef0b9e12dc5c9832b05b21ee43ea8a23047e33e225bc4b70646420225bc7d919b20db4380863d0e1e1a941a48bef057a0dec4a287b90faa4e94511817d047215ac1be843103fe12dc67c43498fb2336438082bd06f6391425f8d09172633e411f85bf1af60d243ed8647076a31c413147d9857a1b4c0c184a9274a) (q (ReplayFast.packedGroup 6 0x3bda001c3b9065a000c01c87c925ce10944c19045277a426a1b0c00b067624f4809836b0736420416f805924864dcc33780b711b609a2194c91b11a10c7e9df8b64861301640f886bd11be172c10b42e3962a2ad45868b0b15f22c642d68d40858b2c6c38d8b18850725fc4b98959122e22e44b4897684ef2554722415786d606ba005c33b00160dac2608157001501862658d811aba144c67c400b801601841b5833b1dd60fca005c00b12690186030862d0d5e0cec00586f9126901860058061126909a651c83ea80c301841b5833b04d2187c2a690130df21ab43578ecb02420ad41d0846d05660e2c921883b14610186134800b041a0f9413b80610a2d09de184844d0449018619d820d0016153449e806084d3002c49a800b0a9a02dc30c406180c221b2131c33b00460b0467281610639080e23787b483c71c8438d8bd0835f13040abc33b040503ce19d836080d30bb4920830f1455002e3b9800b06460dac07982eb129e1ae4134813102ae174c26a85e9124e18fc45a81af0646253c35786c50d6a1e5c35d8d2d0646253c162836b189a0e4c117806882af002c19180f306d60bac0988157035f01dc1b5928a82af002c079826906d60c8c626879706560bac087814914be143c0d78b3081e709a4005832306d6055c26a8209042209dc2ce83a108ba3e749b1864b24820acc16f81210182031406380d5114e078c7a4866901e605842dc40f386d60c8c32586c51012098c24786e701e5098e191836b05a60bb41818329118a1f243e687cf25ce1e2c3a381dd05c6286483441e384d2002c191815709aa0dac1d0845d056603047ce864b02422acc087829f03c615cc2878b6916622cec1318a2c84ef09a47ed41e389aa0acc64388be82af09a40a4800b06460dac169820303c60e8422e8f490c96055c087805904ee297c17688090cce46d414191a284ef09a40a48277042e00cc1f582bd816e23c213bc50f089a08941f280b719fa33246798ceb07be32f2101c36b1f39078e005832306d6078c1d041af835e2d620f1c2690292002c0f1929104060acc643860c84071134362820283c7052422683230d8a0b4c176834f05821b8c194815714e61f3c4d7874703c6117413b8179057a267c3064277889a0b04362834f0dc6008c0b0831d087e080e13b923883c705fc2a891e714ea4052034c2d3065a1f3c3a387cd0f161f2c3c98323129e1e5c1b581e30b3a11744d58105086e01a450c803d208e41ac836831f2081078e0bf85511012199c8b9901703c600f410144c185d60134945807687e705e46008cee84d30dac005832309821be435782e505ce016449e8667054604841d0936304d2242c05b82b502ae0fcc206900f0ce62d8a15ac649115909a602c866705a6242c13492410566180c15a89e50c930eac10483ea84d30b4c10682690c060fac1d582b48c07192430144c186d63e7426040f381e6155a32dd3f90cb5192e173810502e10d861b583a082db252c0b641a181be077205bc1a106c101a619687c90f9e4be43a3945b00d2286405b9059207e2a2c82d43b9865a1f3c3a3945b14320ee221bc32d0f924b9c171843701b20772324c7470f9e0cb230fc05b00ba0baa301ca190836109484a44c18f6e05ac17544379f463ea45388fa4856b109420782b487e740447f5862b20350ee6207906485c73f047e98a711f910ad68fa91e90c5646ba130c76108061d8a0fec9651ff6103c8e541af877e0ee44b5416d99e233fa005c00b05460984478845d06d60cec1d082bd054605b40d781fd1806144c6c38a870c9623247aa813109822a6c685908d056a02445d641fd86760dac1d0845d054605b40d782bd053e3d3c8e984c10c96300c5578d871192043c15a8262835f3f9c0d78513180905b622e836b06760e8415e82a31556360c6b08de51192129c28986d1021e3d3c30184cd104a207c40e83b50faa05b40fe8dce857b35a42db426180160a8c478800b04c2143c15181af19ee143c151845d06d60cec1d0829f1192043c0b5875d0982300c15a8c0504c7129c2668825076a098c3cb81ff0e3a34d40318bd284c7133441283b50e3a34d45e989a30122098a0d7cfe7057a06bc44e42bd894e3012130c50f054611741b5833b074233f45558d831ac22324253810f02d613343ae8825103e20741da87d51bca1b4415e816d1b9e07f46b485b483fb0dac19d83a11bca0a7c15a8bcf03fa317c18181ff04c232ca0fecbcf067631fc0fe8cb30f2e4a4430642b586d60a320b6c3bf02da3c8415a81ff0c590af66c18cfd1012199c6ec83f523990a8e1b5833b07420ce42a686fb0f2a297a005c00b1fb505b62df8abc8017002c19d92208017404c19d893d001605b454a871d153105b6336866700160cec1b5816d0f3e0b0c3cb816b02c20e8445e93631b2e0b8c151914d1ffa10dc846416d8a1e0cec15e816d0546475c24c8a5d0aea299a151c64926a905b654282a30aea2ab2005c33b127a199c005890f06760dac37c86af0c5a0b9c0b583a1229a3ff49b180df211a077401c8d2080170cec1b5800b0f3e0b0c3cb816b02c205b41d088bd1b2e1c94171ca4f0cce0b8c1f9861e85c725944da400b94aa19b415e866706760dac4d586f90d5e18b4173816b02c20e849b1800b05c625944a5883094ab0af419d836b07e21abc31682e702d6) (ReplayFast.packedGroup 6 0x5417d83b714d10e3e3498e310de50bee17d888f0de61a54364841914990bee4108833142d06de17285a9026f0bec1728eab05ca0bec42e82e505f61b341148639002a1b041c786f3111e20841c58acd159629e41dd8acf036e25c409b438f85ca14841c5873e85f70bec3668015071e1bcc44787bb128a2ac21c7c51f03450bee1148327002a0bec38d86cd0de6223c3dd8945145d0bee17d838b0e362f0a1c5ca6d0c72219217dc5150a1e0adc36689450f721c6c53686390cb21a1c2dd873909522fa42458cc11caa35c2114c72104520c9c4ba82e50e420fbc390871b1bc21c8439589dd002a1c6c36689450f86225c379850f022a1f044138d41056e0bec1c58ddb1b4a170c254869c8717143c73b8d8485f729bc1db82fb0d1a12e46c243738e420c1217dc11505f625121b5c723069b29145694349923e1caa193c91f0c690c260fd832514190c165798ada85d7045452842e78e461c84584851b19c506de0db883315a10b9662f82c385ba0b0c31642e18a4206da16ec71b05ba18ca16fcd0501222e8a16ec00308ba272422042b58c3a2daa151c3b30ca2066c068844a852728b45918091158904c63908d1a82430484098803484d30dcc096833b071e0e840e280550c110536578814c84c70484104c209042d08de1258b51167614445984217914e203a102ca9f1a39080e00e80ac81e703cc300406f807a01ba0fec41501a507c62898a7c82af213c6774125824a355c6aa413997ae0712092cd6319a6357a079c0f3024a354209bc5350b0a1412092c3bb077e3492079c3bd077e341205fd3f31b29016641184c3152215c46c340038676000a005c04d243d000e0ab800b1226000a005c00306760164005820d0c89002e00588f500061b3c02c8003026a04b476e82a280b30cec1b583a10726000c19d8059024a007c018836b156604b432286090389016600189a100b20dac16f82dd0d5e0b0c19d86f905c10166001833b0c89000e00193430015000e00588f500b20cec00180bf21021c0c1b586b505ca3ccc3aa838b0c9a346437b81a9089a08b45538a37047e295a05fc05906d60cec00186b505ca1c04359800b086e08341c58135069a055442c838d02f223842cb85d4816f1c04382806d16ee080a02cc36b0676000c35a82e505ce002c05f838b11c61aa4359805901e6121c05b86ee817f002c47a836b0676000c35a82e5017e1c0c23640bf841a10da02cc06d0eda216494880be8007002c47a805918be04dc10682050006002c37282c1069e1b1409a8a7315da2e0c16086c509760c9a09bc00b00b2317c5c1805900160d3c62f8fdb026e26041824137887e0c62094c63516b9016619d836b074204d40948fdb0676002c1b5805911de0b9c35d86af016e4dcc1cd40b7912a200202cc1351fb6000c0948121067618ec62982ad056204dc02c9363156618ec4ce872d04d21a1c05b8469065612241a4413780160dac3cb82eb129e1aec35780f3073622549b985968253006401688690ada24641f582e08007002c47a800281e703cc286400380063f6a079c1610a05000e00588f50676002c36280f3055a000c62f8023069e0b04372812918c204dc3728c5f19761eb41828262826f00ac10b89b3026d04a637282c10d8a12c409481f10612085c065863912fa2fa2001c33b06d60e6c19d80f300161284068839111de0fc4161836b091e0cec07982ad094203441c888ef07e204e46da847101660b4c920800302c2214c1624003858a08dc0fe8003002a2d442498b2280070a4c31a800282730cec079800b055a0e4c25080d1072223bc1f880591b6a04d41b584310912048415a84c1027202dc3188b11162a2c4c58d88ed1631130637084d30c1d128607982b1055a0e4c09a833b06d60e6c43d813905470a8c195448f81a216342ab88bc886f05242264425900e1a2a1f9cd3f1f6a10246a1800907e606a485743f3a17e1024860427780620faa005c00b067609dc1b58f9d05d5002e096800a87e3317c3cb839084ef002c0968276801704d400543df93fa01b497692951fe50ee61718fe0872721a42b6438ba6c60e821b0c71f163505b60b6861080d301a465f432d865a17d42fb91cc865b460c2f9918c86271dcc188c73316d10b8e207918285c302dc19541af80b60faa034c71b1979002e1b5833b035e0cec005836b0d8a01a462f894f0f2e1abc1f886b90cb20cac35a8afd05470f9405b406980d209de19d836b0c960e6a034c2df0242016419d800b06d64204170839b04ee05e41f982a300d248842dc817e80d30c4c91082d30ee201a41c0820911750a8e15885b9061e18343328c3b10a6262213bc00b05c20dac19d908105be043c0ff832d06c21a1413b92430622002c151829f06764204171431180160b841b5833b0736420409083610d0a0c4402c80b7056a447c722436180160cb419d908105460164343863904d202dc162431185620b7c02c86c525223d2421f8311071a18e44d982b517da31845f593ef005a5252196c1610aa2242c00582e1067624f47a4936305620dac1cd90812482048402c8361010a072406984710dd219c416981fd016e09a415a85d311b608dc403800305260e2c19687d30fea1fac31285f71fb2401c7d7900b08ae039c2d384a0871710347f142939fca3fac7ef8fb31f8e210414980d905e6))))) (q (q (q (ReplayFast.packedGroup 6 0x215c2da863b1f020dbc0138ad91256065c4b18df30c8e0edc0e5868b064a27aa04fc09f0ee50bee0e585b4824f02cc0939280813f18d417d82ad03ca030c04885d306de2c844f6877d013e270429b42fb8ba6085404841e583ca1c6c2ac800283cb1c6c16e81e4858741f42fd909a83cb00540f2420b870e3f6a0f2c71b0c6607ec38d8633123e082c0f286e905f63adc38d839305862ac217dceab041705cc1bf81e50e3628bc38d820b05870adc36685bf128a0bec3df87b9103a131c39c41e583ca0b0c32183cd0d864f1491c43cd8e362b649d5871b1abe2aa423182fa872729443d382fb18b10b0e4c5891f05850e2e10089228587262c38d837f18fa2f343668799111e0b0a105cc5904160e1c623437f8e362a242318c090de6223c4a6838717e10d261b68643036f0ab40db4325890e20020f2c5d303c90c5e38f8b4e83cb079431a42e1877e0b820f2c1e503f70e1c00141318e4604c20f2c1e5033604041fd821483cb07940cd81fb0429079638d82dd0e360c5c319819b03ca1dcc10a836d055a164c31e88790d660f7c5f041e5833607fc0f28b32862f066c10a86e907f6028a17bc3c1099d066e0cd863485472b341928ae283371dcc08589850216066c0488323123e0a8c8409343050e0e1c318871b145e2c1c5c68a3b13fe2cca151c2a303350bae4398ad483370244191819b06110b7656f832515ed066e3cb82dc82a7054c0cd410d879a0432172c70d03890b4e2b78a40857b4ebc1e842b581ce3cc2142c2ad050909fe0e280fd10a1082e29082fa81770adc15c8ae08123042c04880bb03f71c6c13f40bb8c6a07ec38d80910e4202ec5b541fb8e3602440fd820b160e1dcc517836d0c7a057c43c8593105a34640c18b4684171b0c393877283f7082c38d81fb164a28bc5998b67022a1ea42ec89e110bd079616983c10bbe217c3e1911103ca0bac16d420b81221c6c085872107f637420fecf81096e07f20fdc20b0dd23f6c04885d103f5082e10581fa84ff0fec15a8b5a8417000c19d845d0a960fc40e885b6836f14dc3238b9881773e0431e8df70b6a287440385368123042c0db8c5f045a09fc38d80bb05ca2e340488b9f0f32223c3918d1f057a217c3e182d505b61a5408786f3070e0bda048c71b04fe0b940db8c5f017608b4374831717821c8c7ed80910416329c4828dbe81230b9413f81b7045a1c6c5c6831717821c8c54c80910692217c3d587c31f764ecc2aa43498dd22e34193d0a90ac50c5e0db8c5f04fe1c6c48f80ba85ef143c26d84b509c20fa40288d0e85cb06dc151cc5f03f502ee1168adf171a02ec15182bd10be1f0c9d98a5b19150af68548d2e854702ec56f8b8d045a0a8c26887230782107c52d8ca6854702ec56f8b8d045a0af43cc888f0546217c3e182d50d2a0b0e23186f2857b08b45d283c1083e296c5c540bb95be08b415e8d0714ee0bec2908515197e02ec68642bd845a2e340f287bf103a0a8e2ef83c1166507969d982db03ca0a1e19a830284ff1c6c0858b5a836f005431a82c30216247c38d8b33158e2d6c5928af715be0f040db89db21d5076e1e085de836f2b1c5ad8a4315bd066e2c78fa6831f14d42d9417b8d5612fc453409781ba025a0adcca50a8504fe258852f027d04de2558c22821704dc0ad8395021606dc395415b82160faa034c9af1d9a3d6c034413782161ba409b8a6d1fb504de08586e9026e0cd47ed8659172e08c40ad41798e4228fa085c00b07161dca05dc335157d017e1f18e711d4a0eac2c0400b80be02ec09b800b136e0f7205dc91f0017017c28781370dd2002c0bf815514021c8432c810a8017017c09b80bb147a0cd40054127932e0a0a059c36f1205017e374805f02821dca02fc34900bd002e0aa818f0a6a002c0bc405f864e017a034ce39062d017e09b805f0c820db40ed82871c52368476386ab1469017e02f86e91fb60fcc02f8393024e02ec05981370dd218e45cb85eb04621ae46128b6f19261544558849102ba09fc48d405f826e02ec093839300d20e3402f86e920a223841bf82bc80d30e6c38685ec80bf0e4c09382e507e602ec05981370d8218e45cb85eb04621adc35c86ab0b9626fc25f831d03360a8c227806902c2059402f40698dd216dc2b7871b02f612440ae827f00d2332c66d8cfb05ee2fc20bdca6714ee2e3c53f4127824e1ba47ed8393024e0b945da80bb026e1ba41588e1302f605c40aa8550824f1dcc1c98a4905ca2ed41f980bb016604dc1188127072a0c5c64985b50b7213f438d8b61145e2c6c61e8b3c824f04dc38d86c10c7236340c786590b761a1c3238a2f160e2cf45b38b25024e2d1a1f9c137135e093c52485cd0bd10d26536877281773a3c1a480ba827305ac09c41db83b617b21f5ce8f0e550a0e5118612817704dc1f580bb0bd9017e02f803505061c6c1f988ce817704dc05d83ef86de4bda05dc13701760cd463140bb826e02ec1f5c70d25ed02ee00a871b14921b044b88253116a02ec56342a39b1a0d8c151418f8a6a063a1eec71b07771c8c48d851b1af90ece1b78d8c87270cd409b438f87f63f6a09bc1370ee508a61ba83dc826f04dc1b781b78c721b0438786b10cb104de506813705ca0c940fd4137826e0c9c0b94137836e147c290813704521c6c623838b03450bee08a838e836f06dc09b822914da) (q (ReplayFast.packedGroup 6 0x9e00e802705d5070e0e1823903e505b6289908282cf1ac4054864113f236842f283d502ce4d8c4808e8f0eb211343408263081a1d8a0b3c70702ce386497541678e021ac4354844d02ce1cdc3b18489081a1a1c302816d0ef5059e03687d925222d0409dc01d0eb902a6054808902cd033e09d80ce82bf0dbc0af89ed0ef90a1e36085eb0e0a1af213bd37513a5099e272840512f21ff43f3852683a7158463441ab8356010407b807d09060a440e98ac30efe4dbc0c480950aa6114c224423f80fe2e1a117c85b0e31079e339849e833f154c2c840b7864a2dea034c21516aa3c02019c9ed042500b61c4833500d1008600f802d00661c0c01080b7033e079c338822f0e5e09dc036876d223e4a5412a80810eb2000c7dc861b2512095c11f88070ef203a423e8e3e847f1c1434441e784ce1d7c133819f003e02dc018803303ce08fc88f41e7803e02dc133872f0ef60a6c0cf870300661d6413b876d04aa11fc00187550c3603a40f3862b2512095c3e34277803e00c4019823e84cf00cc117423f8b4a09820cfc01f016e00cc0cf82630d621aa4117875f0ef6181c4a5419f8e062be400f80b70066099c117872f0d621aa4a14819f0eaa1d8c30585f7055a4f1411f8b9084cf007c22680b78e06240403b80c7252602da131c20f11e108ee19b8302841f0d049108cff0a9a1bf2103c5c90db64a443054035841e081c01a4233941638f2118c2310e3e0b745574231869a2a5a038c0df00e1089638f8b3c8437020423d934481f703ec44288de817f016409680bf06fa35fa108c5bd0bfd07f622d921b046907a651d8bca83c711cc22a887682f7100c3d04151a5ce4b9427884811c2e4ef205fc37d017d051e00d8276810b460c2409188803b00741918eaf115e2422030d1070052006409e80cb0cde020c042893f1422269440d8c8d119500760f18151003a05ec030821104c6051c10581e3800600720bdcc5f0039054600e8323058239020a3c3330039018600e8003070e007403083330e290076133838702a20db40a3864104ce1b046c6832307360e341d082ab050e1674176801d034a07f492682d1120209d437b845127d2076488f85830f160c3c98e865a803b05441b681470c82099c3608d8d06460e6c1c682870742247c968817b0dc6172400e8ba70bca1e547bd8bb511ed00761b686410d82363410d847107420aac14390810b3a007414680770b6a258437b8185090e08ec22181dd13de1e1c39a875482f71904360836d07420aac1cd891f1136078c0f4892102f601dc6d08275044a39445da8e0f02e21f645294225882208ca0a3c26706460544840833900c2051a0f4c92104620892054c9f903d202a2168c3750c8602ac4e5414796b626140a342258c8217942e5822484670f3c1f0823284cf054419190810695089632085e50bda1aac107822483c724841b68641041e17b42f3823100ae1aac0f18be68153248401a820f10210076320801d041e02a448e4233806a08c425f421b86da0e6c1d0838d10f90566372815882a308cc1c3837f04ce0f3408582330dd20e2c58e83230c72247c3f0821b05a21e540a882b107250b4647e82d0879b08cc1bf838b0436099c3748b1d11650e2e3b9826686ff099c030898484cf099c1c5821b06fd0e2e1bf823304ce0e2c1e689bf07250f3631c889a872716d431c87b285a30b4462d438b84ce0dfc31c82b111f90dfe809831085a310942da426780c20c8c7578b58849318e4615821f17aa2352119c37f03461c8c1bf421b8dc626cc5368f7b00ba3222093c5a508d5018603081fb07150186809821b1212086c8098add2026086c191806121020c42030c38b2026086c191812704920e1c9a182d1050e174c48f80610b7e099c4cc80f30bba215442f87d50f561f0c119426790de21d43de87ab0fbe08ca124d01304360c42093c28705d230fc1b78249053e0ddc13385b5056221ac40385871bfa049a030c061195e2a9c6c085891ab908ce1198a2c8717086c1bfd01316b908ce5628b0504662d92164d209174101a603486e305910d2e8098fda864f045459843259746045451b43098a9e000a166c71f166509a618487250e3a2d4a133c36f01464a14134820105720b343e8810f177206fc045817d04ce38141a542cd8f7e1ee41da87d504ce111c9e04269996e1c746594159859a0562124c36f0491027e1b7809e84370c940018387064a317c011813504d21bc411681ff021e1ba4391821b1d6e220c412881d064d09a619282690ba6317c6728319004608b4374837f12923f6a1bfc1ff021e04d438d86e90e463adc6be8d1f1a820f04504432584d218d41c3891f268608b438d8adf171a2c6c59988ab167907f614189cb0d4a07f2184c31716d509a61fd8772844b12fc01a41e581a219ba0a8c15102e1078e1c48fb0825b0794013812d04d1065e0558643044a1cec237412d8ba60794013836f025a0cec322809f1dba31e2013c0150612009c31a40a78d52381a04fc12b014d009e0f2809f004e02ac32185b5088602ac69c86430ac211aa013c463004e065c013824c832f0dfc447879903c5009e0f2809f0b7216d42878325032e0dfc44788570f761e64013838b21524ecc5c4438b8e362e321bfc71b0de61b341c58b84864b02ac6fb87190a6d065e0f2809f0b72143c54486f3111e) (ReplayFast.packedGroup 6 0x456486680ff125100360d6810c80034514033800701aa460c23a827701da45f4006937517ea45d40fc8001010201f48c291190212004a000c00700ce45148c1827701da45f423a80d5001a4dd45fa9175000207dc8bf400180ce45148c1827701da45f423a800114b21e1c03781a0808b001c060825704be096c8ac917503de01741678252806f001c35c86af0d763c2412b825b013100062718001230200dc7f08a750e824b941159182806f460c000918101d641ec022845b09c608ac3fc865d26de0662000c0370001026615e9174801b0c0c038400189c6000404c918709fa438c0068fe101b64512006d183000e0c0c06a80c701de45f40068291051646348ba81f906a2094c1fd866a8133000404c850f000e1abc35d8509228a03ac83d805109c6001c18180c10616460c0ae90cd035a0104595918507560b3c949409989c63f848a2918313e21e342d580d503b900068a2917f00023f84077839e8003000483d830301aa00e406d8099230d000618180d501d603b47f0917d228a036c8c380990002038206dc361230502662d58d10800f001c01bc4752305001e0d5907b01b6461c0038fe1228a16ac076917d006e026445140378316138c1879181228a001c7f0803701823c24785803b007a43348ac91830d8e438c28084ff01f5062e8c18475035641ec06d9187000e3f848a280ed22fa00dc181831d124a0004070818b22fd038652c80e0863b036c8c391450b560df20c5c0c70b72062a187c0db230e001c7f091450b5629d43a382d18f1a0682154c473230906ae8a280071fc200e406d9187006e0c0c2d589250e861d1c3a5936f0f1a1fd4472911903564604154845308ae0dfa154c30301aa031417a8095093a4334239830e8357001c7f080db230e00e418189250e961fd43a1936f0b5600dc062845b0e8a078c17a8324821b0aa48664007a30603ac83d914501b6461c01b80d5021a4604003845308ae46141d58d2703a6154c88c81a905a225b40c490cd01f206aa168c5ab047a4b32003c475228a03ac83d80db230e00dc1818a4b102e205499e865d26de0bd48668199000e0fdc155c4e903570574871419981d641ec8a282f5219a0354062809506ee06940d485530297155c88c410da28a03ac83d845b1496205c99e87f3186630b4871815d2199036e01b9183029641ec1c680db2302116c8a280ef22fa0c0c086918d0332197a086c47508b606ac8bf830301aa043450985690b3a138c24e9219045506ae8a280ef22fa01ec52c874d05a1043622d83030aa6043488c8561230a273c271831c821b116c8a2840701ee0aaa06dc38d01de45f40a5907b230600dc06a80c700a2109c06d845308ae46141d581d307ce446426b90cd03560e2c8c640db871a03bc8be814b20f6460c23a830301aa04348ac80db0eae1fd404c849e821b0e340a5907b230600dc18180c7018a03047848f0b021a0c768a284750606035441d859d093a066640a936f05a10436213805109f613f427c8941110a0c7449486bd0bc229cc1f487e90a5204345d5859703320caa1c6c0372306052c8a28277a0f63f8423a830301aa09dc3c58817068e46042d7849d11ca114c22b911906ff34a48c2437781aa031417a8095142a0c921a3c47508b640f20a5c30301d603b47f0917d068e00dc8c180eb1fc245141b080ed22fa11d418180d5018e1d243a593110fea052c251859d1352062c8bf436189c613f41aac6c721c5052e076814a856b0ddc1cf425581d63f848c183b701da45f423a8303231610ac64f874b0fea0d843cd41e788f2079a037c59d107500de8c480370b4e451201bd189230601bc83d914500f611dc18180d5006e0ad49a282771fc203bc0a5d17d01331a048c54037806e11dc181814b1fc203bc8be828f051645fc8ba837f102e205499e865d26de02648c283a908ae30c42fe843b09e244642a990e306aa24e204cc0d50716036c8ac81ed2482095412b8355071a02621c5c45308b630d41d59180829711dc18180d5018e09dc40b884b093a128c229845708b646148c08a050aa619fa01bc477060603548c6814b22fa03bc7f0803703fb461422b838b093900de8c6814b22fa03bc7f09145060600dc0fe8871071709dc40b41fd829645f40778fe108ee0c0c06a80c70ca619540fe918104ee205c425849d0afe114c2a98a0484ef0c0c13b40379fc2451403d8303006e1d044e9414b80f60c0c148867b056a4512037d18323120c0c076917d228a052c8c2808100de4634148867b056901be8c4918501024514076917d01d63f84181806f22ea0a2c40282b50bde19c476f406fa28a03ac1be806f04da4902037cfe100de45621bec0d52909052e076917d08ee0c0c06a837d0e821d2c97287f5072612740a583a308a630d48c6437d81da45f423b830307160df21e6c00712490e4e18180ed22fa052c8c6847701aa128c33880eb1fc2218c2f78ede871745140758fe10606035440b933d071603b48be80eb1fc2031c148918d0726112c1d1932910c50e4e0758fe108c229d48c0438d835244621c5c81710264dd401b800100d50dfe181837d8f36462a1a5d187067310848c54325a19a0c3e15491848607460c206918a85d7059487142d185ea0aae0b590cc855306940d4911901fa2222070c78701c20aa211cce811cfe1c3a0f9c4332765))) (q (ReplayFast.packedGroup 6 0x16e401b405b9e123c2c21c4045806e05ac7f0859d2306019c1dc847501c601148c084d700b6114c24e8099102d016e022918101c6016c01b859d000235ac5f5907b075607f2033c54b006d011602d80370b3a011453a946710ed016e01b859d034a451402d918101ce075c3c5937514ea019c7f0405b806e035c02d8fe081af035c83d9145006e16740d280e703ae1e2c9ba81bb00023c2478582e3282a4564232870e81db114c23082a90939035e01b81a50b3a019c7f091450772035606b89d30e8e03163c681d680cf00dc02dc16b0b7101364e980d7175100de026918701aa01348c3803708024514073805b02ba460c87184e908ea0c1c008d2e525ce0fdc008814480b70134216803680a70b4440c404da30645140b090e302d63f8407380370a72100423a86c709e24624026805b1302014c88c807d01321e2c9a2807122fa019c83d85af11c901c600080f1051e4634403917e80cf05ac7f0914502c2438c07380370a721b1c2789189009a016c029911900fa100407c918b076e13b4279854f0a1e019c0008f091e1601c43a092e525ce4fe44459159007a03148c284610756349c2af8cdd13bd03161d48d13184217c415f90bb1d6d02667448fe080a7462c7f0803708020a9c0e591851d12260423a8001102e086c069848b231a079c11f829108a6115c8ba917d1e7241ea026c16b085600da022c00108a6116c029907a806f45140268037018a00040b58fe1008a4604785809901da264c33c805281db460453a874b0fea037c83d8347230500de0268045230202640d2816b006d0316194804d008a02648c0404d808a46048c380c51fc210741948045230200040268f6b063616442a98fe114ea1d043f6849b230a121c4278598809b46243749187228a01148c085a304ce460a022c00100b6460c02280ed230e03bc8c484e5009903be0768067008a461c0bf918308162c3415589d702ad03b6077845300ce01148a2816121c605ac7f080df0aa2460c1dc84750d8e13c48c480ed035e0eb41d783ab0a7646142a9856b142a072c3f685991026122c24f918d1d82252a076c0ed0aa103be0b58fe100ce01148a2816121c615448c183e507721b1c278918901db0384107918b0ce635a48c640e18c72236c245893d17d101168c184e3008a05ac7f0816106aa4512022c4e32306461c0708fe1008a114c8a284750826292c40b933d26ea0f341fb4045a306104c033800117d60eac8c28045186241ec3fe8d6b0f1a45140d289cc81c3016c0008076809b2c34209804c81b703548c340c580020c6a033d18300ce461c06280d501c1031606d84b100ce461c20580c50a121b7419440e181b6138c033918708161314292815d0fce27c47f040db80ce461c20580c51e123c2c58684e509d246248718133024604bc0e78aa1228a16ac4bd85911d4a12cc16588a919be1664673848b231a195c67040d58b564512062c06701aa00040978ae900a641ec06e8f6b0962462c2009187098a460c214842d08ea0f640ae914521c613bc2d586171a2e19c441a80c481ab019c8c39183085a05748a290e30b5613a459b40c5902e128a033c0c508a6019a062c4d723020264262816b1fc200fc53a87430fca15e48c14099883605ac7f040978f1a01be2d781d680cf460c26b9181098a000420183a5025e05ac0298fe120f600fc53a845b13e61d0a026c0771fc101162098d3713a500368c18c3107fa4614275832c800f095c04b400581ba38ec04a4001800a41ec0758fe1000246248a285a7060603541134005800246248a285a708ee0c0c06a8007093a20643c681d7001a43348a28005018a06940d4814a800f116c0039180801b00048c491450b4e11dc18180d5008206b40339181000e227c04a4007800a031c2298457140a4612002c001000e1aec2a98567000e00140d2835322fe00048c480d5228a169c02281dc800b4514000918908ee001c06a85a7009a45fc00690e3000a00048c484f12305019e22d889f0e89013600091890b4e03540eb8045800246242d3847706061e1c3c888470fea15fc43887170ce2321c8c6400d820a138c002c57d0ff61e440eb4001860645140009181000a3f8401f8887001a41ec0008255230100360009181000a3f8453a87410fda01148a28007018a06a40069119230a04240ce8553093500160228001228a001c06280eb20f600140d481ad223243340848c83033a013409e816b1d49011600091810606069402280ef01d645f483d845b0e8a1d5c3fa865f231a08bc1cf4045834a00048c09145060600de7f0803f110d00160009181228a0354075907b25e21d12000d14501aa00047f080ef01d601448be907b00f600148c3918308ea0114033816b219a06f4020803701261d3415a884d22fe0a4438c918c80cf45140008fe100a203ac83d8005230e011421380070d721abc181918b0c162984734832c808b001c06281a5035206b488c90cd1906135c137400580023f84075907b01de45f400391450606035406285ab008a06940d4800d2232461401b8e1b08e6025c1a18357000a1dbc8ba404580023f84075907b228a27343c887f5008a019c1d59183230a115c5254045a28a27343c4936f0b5600047f080eb20f603bc8be80d513ee0254022845707564612033c0eb20f6001c35786bb01823c2478580430082) (q (ReplayFast.packedGroup 6 0x2a9402ad235054901068c18095006e01547f0882d17ae01041a2405588ea00348c083a500aa02542b7914501ce00dc8668047086229d464e874125ca08f411586d5015a1674153911900fa03dc0d387670312061c394920109560ae42e2925a815b00348c08a750e8e1e3404a914501ce0224000806701a502568a280e72312169c0ee8085a30600348c0878b26ea29d47f0933d2312016e06b822a80ab00348c084032305004e416822117ad00462298f38801b00dc866800d012a41ea006c3ab000e118402b800d002215141f64011800211847ab89210026004402b800108c202bc243819313f9004623083d6801b015c0008461015e3d5c1d58f0b07ce139c46c4007818a41ec003804b00aa46248c38037219a00048c184e5001a02bc2298461230208ac5978c2c801b01548c49187230613940428037219a004488c80f7018a41ec0d280ef23020034230859f1092154c8c58bd9065a18342d88d74800f01548c48431000d015606a80c520f600dc866918708c246042648047082e114c008911901ee01548ac805b122a1dac3f8918b0bae0f1a02dc037219a069c8a24055818a41ec02d8037219a031483d80d508c2460427084530022446407b800100aa02e40564055806e43348c384c9008e105c02580551fc2456453a87430fca4adc1e3811d04022ada06ac037219a333c8c0848700224464062907b230e035400f804b08923f842a9841d177e451206acccf2302031483d8001015e02e60d29145006e43348c38011223203dc3134011818a41ec0089189228a15842438c652302461c05c84531186105c01b90cd0992011c1d183c323061fcc40b8a4a817300448c480418ac22dc2008c0c520f6461c2188037219a167c02091450172039c0eb878b0f224c743fa8c4321c6071c06a918108c20ce4438801108950356073859f03ae1e443fa80890862000420b88710022034a020c0c520f610c400391870b3e11dc0d2882d08a611848c0841701aa127440b933d008103560739144800f3f8407180068173168c01b90cd07460eac8c091830992101427280b8818b00dc8668095809a4512037c037219a01360d68004800f461c8c28037219a3f8401d84230b3e11dc03588a30e824b940088007230201064bc91828023461424486772319001e8c3859f1fc2108c23b8037219a00ec035874b0fea12742298a050aa63f848c38423006e433401d806b0e82211c2cf84771146460c272871d0af5001607c806f012a017401b90cd009a03d487180f72232071c00280410002462c03b8401084e45148c385ab002219cc340918d22fa0c548c28007056500460378001012a017403b9183084e00448c34095800a00048ac809504ae097c159917c812b00dc866804100de0254028800100ee109c8a291870b5627da04ac00501aa3f841dc8866809b01bc0028037219a0104062918701fe0eac19c80951fc201344e9886708a61d0c95b811b098a035402e842d07cd035612b80010566035204ac06f018a461c07f8339006e43340209183012a114c06d811b0eca1dac11e87f701ba4624272859f0a4903761d58037219a074c07d40db812a114c8c1806f018a461c07f83ab01b61394549918881b7031407f806f075602542298051098a0f9c06d918b006e022c06e86730d0246348be8bd9062a054c1578bb9150503768c18475018a461c19c80dd0946205c41a86ed0a4d02568c180c5230e037401b90cd008202543ab87f51496451207fc0c5230e01bc06e8037219a0104000918508ae02543a88769023603fc7f081030802384a081c037219a01048c3918508ae037404a87570fea11cc24e85111656460a07fc4230099031606280f99fc20ee4a049144818b143c03783b701ba00dc8668051084e45140b290e3230603148c283ab01f20104089871108a609ea07cc00501ba03e4249849704c503e601b90cd00824bc404a40c588ea0374020807b08ae0ea404a89950ea21d343b4931d0e621fb408c82a5057610f427684f30b8e42ea037c0dd23021d143a9878d00de4512002c005230e19c48c18011a28a03742d58a33018a2062002d1830ce200dc866804108ea00448c0845b08060012008c0110002109c70940118ce2037401b90cd00823f844d891810772274c02687410e96114c22b823d0fea4614008918308ea128c2ce80f923120a9c07dcd272232154c4b6914481f321c48a240d59fc2456416b917c801b003401b8e4b0002015c23083ab07da02246b58f5701aa040c3208193006a229c2f340d5800211847ab83ab1ad600dc0e98344801b00342978e8c801b460c02b8461000235ac7ab83ab09c600dc8668401084e14ac7f0918b07da00ec0718475124201ac009874125ca03ec00690e309fa064a008c4e300221004213918301aa3f82008c0f91fc214bc00840f981f2460c27180d581f6438c27e9189228a00dc86681ad0b4e035207dc6c722890046746907b01f20eac8c1847509c600dc866805107ce114c0089187228a0bd49ef8a4a802300dc8668165228a438c17a80110e9903e61d584e3230600dc866840108160ee48c3805111ba14bc1f3907b228a059422982f521c61d4498e82a481e303940ea40ef92f22b2448a40d789ca13c4175918680cf00dc86681cb228a44640d381d6808b29d4a3381e2807f00fc4924037808a) (ReplayFast.packedGroup 6 0x1acc35886b502ce0a1c12c8028806f004453688b30e0e1b0443f40118b6a3a8c31c803708d6110c24382af002100de31c93630d1d00d61398167051900be60b8b5a805318ec2358b750371004640089c4801f0dd405581c306cd00363ff8002800f2b145b28b0516aa1ebc56e400185420004331810b06220004534865907b6109c5008007029e229a003c0010cc6042c1508908800300942c5800d1c1600340008639000e00942c5804f05421b0445388c7042e0824856880303de07b421388991d1e003c00883870c8e079433787b3062a142c0ae80292596235a014cbd706b20e6c1b78245192a00a41b58b5f046234fc4dd8bc91ec617e45a282ef18822f7463d82b917c900a65eb8232802318e40b188610a15003e19a8176801b236c000c0250b16013c150853910160f64000800f06da08346e98399001a364c0aa88b6801b1bfc38986bb0d5e14240ae8f7300c1000640585e307960f641ea8007004a162c15086c1006a1ddc01784010a7201d40088015004a3cb4006850b1ec216dc4a9816305a60d34000400d9eae00946678d45005200740064029804a333c6a280151eae138c0008169005100467ab804f004a004409e873b249900464048b5f09c600446a28ccf00f100460088b2308ae42742fb907e805f00942c58666801f00ac109886906321bfa003c6c1000e178c1ec800e8053004416184570201004662491f521b20194850400f884e12f40188029005e053c6c98fa718ba1abc007816901fa047c09087e106da0e6c1d088bd1391003600a830505ba0a8c3278457214100060068000801f109c0a78c5d0d52003c19d92390e79003e0a7842702e900366258ab8800f053c018802f005204fc29c8025000e05642c5804f0542138c006873d07f6003c00a83730cce00048ec91d121da471c14d812508f2132486880fd229644dc0738bfe801f013c006873d07f60c42006c031005200bc16381211c81001e29c802f029e280419d8cec800b0db41464001a28a003c87180012306001c1dc840b0009001e003918507524dd499e80e7006e433456b800d13723f82000c0010b4e039c0fa400f8002169c0738ecf006e433407a8001277a460a006c0d7000100160b291868003001c8c28473001e4634006917f000a462401b800101ce004414c88e7039e05d2008c005230e001c7899184801f003c037907a801f00141a5800f230200348bf829d000a461c00391850102000407385ab1a8e4b6c3fa81a501da35aa007c007230a02040029187001a45fc14e80111fc200dc866800f007641ec06c845917f22b0a01dc4011201003e0029187001a45fc0738007230a020414e80111fc20e9c01b90cd0992011c9a28ac31ada1da43f993610f0e0f0c229845920f6012c4168bd7034a095c078891522fa003c79c824722e9004620e80df250e00fa006c005230e00048c4806f20f6020c403918d0696460c00391850752462c3398eff267a205c5194005a3120014006806f0772240483d400d806e43348c480411fc200ec06f806b0e961fd43a0823d25ce4dd40068007230a460c23d808100de41ec02b804521c603d40a1884d0022072c0e8911922fe0de40c34045a3120034037907b00ae460c01b90cd00823f8401d80df00d61d043a587f526ea073c008c083000e461423d83a925ca0fe40408001109a01c4069917d0916463411f865322ea004424f4041801a00140008e12801b001c8c2918308f60ea40209181008a003440a804907f202040738cb9158619c42f7865314d64632022d181000e46148c1847b006e43342ce80e708aa011424e8fe1102a20649b7878d05ea41eca1d8250809301040039185230611ec3fc933d102e00342ce80e708aa1272006c007230a19740064041a306001c8c2803700924332002d183000e461401b90cd080201042a580050093138c27e8c3100aa438a020c401000e46148c183a908f600dc8668001084e3f848c580e7007601ac4c080990e821e2c97283f9065a201c8bf8f0722ea239c2d78066801b067c24d4005a302001c8c2845501ce10048c1918b000a44640e5800d02f6205c40a933d0cba08d424d832d0aa62dca006c981000219cc2d0918c800b2604003918508aa039c01b90cd008e0ea423d8081000203dc0d3800520f601044e181e7001a45f48c69159100e01248bf87ef18ea1ca48ba81e104d6093a020c1a701ce025c40c400d800e461422a800102f6270c338917d04ea0aca003c037219a4514003804d20f5001e8c19145000e114c01b90cd001a460402d911900fa069c042809500a60104044800101a607448bf8299051e45f41358203049d025601b90cd228a016c88c81a700fa014c020800708a600348c0808900023f440df8369010a034c0e8917f25620a62042c40308ea039c3ad872525b5016e02080010112014c0e580d280a7001c0069181080611d48a280e708a646242d3849d102e014c99e805b1fc10106003800d2302100c23a914501ce114c01b90cd090e11148c480850b4e075c24e81a5034e204c88c81511c72438a003d145001a460401b90cd0002039c00380d108e2121c2449183231202148c684030b4e075c0d281a7105a02bc88c8fe1003629d464e8053033a1d044388553108e193c2bf4007801a46040038037219a025402084e309fa460c87184750806)))) (q (q (ReplayFast.packedGroup 6 0x102041c40f0081020636086c504ae0854040825700e201040418e5312021472041c07100821b0435f86c5002a2d5471a89010705020612b808101061b0436280699e0200bc034408380e21b04351869f0d7e0e0422f860a80a3010436086c30e12387c2018f6d07ca051c3308051024d020603880810106010470c840f1c0209746fc408181060204045870908de01c402084050812095c360870b0d7e1b0c079819b010a097477d81391bf102163858f2f02723802041cef504ba3ca2040cef304ba3c9203fc6bf0d8608da038c071070e1afc03f8b5080e301c4116801d066a3d4a03fc71f0d7e2db2034c6c10d7e1b14034407b805e2d52038c387025a1b0435f871480bf1c0c03d40298a4200a2029c7bb0e46017a026c2750121007e1b7827f1a7100661fd80010c7224ec809850f11ea0d044a887ff0df2000c00f86a90d56006432c85e5283207fc39e83b707ce188c0388ef906020d7403f8053017602f4026407192a20fec3ff800306821be435586590e7a18e42f286a90032007c1f386231cb63a3c0388170808b1d741cb8044803f007c9448bd513f206d2029c0010ce22b4c0298ace80ff0004594867100a62c9a038c7951c3217b2026ca25009a2882017c71b005d01be38d8c908053148c59440118dd200447ed80110e4208b400e891f26860d6c0bc86f2802318d400885350b7218d2008c723045a007438d80291afa1b2c00886f2805301c400e822d00fe1c6c01486f30d962ebc03781fb181d01be100806e80ff000438d8d7f0d961bcc58b851b0a7a2c42015c02b25b501f638f8b4680f70da44b3407988060102013c02715e900ee1938adc806f34e417d8282801f043c007402b80561c6c486402b80564994483402b805600dc03c893b061200ec38f89d0807724ec2a382710a9e0d0447a86bf00fa01ec01d88450f0a1f7c03f8dfb0102020c4cd8dff11e62302041c57109560d0447a893b0a9e151c01d883f105e143c49e88fb24ee1c7c4c3407f807620fc4178937125a01fc4994081807620fc417895b12ba255c03fc57102da24f447d403b80fa02046cc9203133500de015807d0102278c4de88f5135a12ac0068ad304e215744c7884515fe1f7c6fd402b80f200ac0068271131d00ae49d8309007600ac01d86bf006e09c41d9807f010e2b4a03fc07d00f637ec3ee87831bfe1c744664037927600dc392803b9276020c3d18309010201fc0428ad313d22bfc4ec8dfb0fb620e431b8de911f62754809803a810b021438f896e810f1c7c4a14085927601f403d871f128623346fd87dd0f06151c6ff89a681071e8c1b786bf1b1a09c4380862306de2c3c0c88333067a251a03cca0f0e3e278a03bc01d025901be116801d0de62a343488e2c80cb0194569406ba83e0a22033c75d25ae01da02fc2d515a5012e36a86d915dd00fe1128b3680630dbc92a402d900e0e72014c029123e0042014c0110dd21c6c1c381e88023092c008812d061a3e7c54e85190e421c6c01482491b8500a654e851b007d004638d83bb0a1e0f4c374856300d61c8c569801d0022043c097819b03fe0b6c3df881d002a42a401486e90e4601ac569801d0022043c097819b03fe0b6c3df881d002a42a401687b90faa1c84287805f15fe37ec02580311f3e0922018ca8f00623622025ca950062363a016c04b1a2a26341244029805a307418640118a1e01bc014806b0a1e005439186eb15a62bfc15c8079044613840a684db02b60edc008806680f300a43918aff00f2020c035871b03360eec10f8214810701ac3918ad305721c842878e710dd20b9c6bc8a951b76363c5de8bc70762012a03cc7230e361c846e18071866a4202014c50f1c120cd41b7802880df26bc1c4806f002e23e41358c5a80df39c4016406b826a092a033c53f162101969e18afe80c32b6400a90a880b727d40674057803a0cdc3ae40558e3a011a029c047009b153c38f86392026000c2878af715be0adc1a085470df20fec59986a90d5642b432c801903fe4a241bd83e70c4628ba023cb6b008e0c5a025c131040900d619a87b080671a844aa87050e0e1b7c01982751396072438093cf043200d45ce404982d23e72023d2650ee901163808021125d010616280410a9a242a020c93b058900fe7958001123500ee1038a6c806f151c5944031886a060c9e187bf0f721f0441c925f0faa1e0c903855b1bda06c434b84ad095e0904121808f011a18bc24292d480571c9457f4029859206fa008c4a5160100061c380010c7200440158029006e1b046c6803b0062007c5ea8651036a0d9439392888077000431c8011005600a42b2858717d229b44d9805d123e0f9a014c6391d2600a201bc6c10c720ecc000402b89663942014c011152616d2000c0010b6900663c785e6801705bc2d940018002002c9a1800105e214da005c1d11bed000646d93430ad20bc40f28a6d00020e1c2464001a6860bc40e581e500222dc40008569100e01b4059891f0c721a3c0e78a6d0c721b047228c390fc205c2000c01100522e0400081410182021c142800a80030004421400b803200ac001821300162422014c0cb0192166a008c5b90b6a3a8c31c86c10022236c07089c5067e122c37a866f1ef62e9c47f889116820bfc01a873d16ee0632008cb1d0b6a18e4360801114da00dc6c6870f014e) (q (ReplayFast.packedGroup 6 0x1844c8810f006609f40e2403983fe00ca015c02f00561acc6db80128067003c048402b825a004c09a800f00260244019822d0022223c42b81ff0bbe0edc1de80411cb2176c34c8052804b1eec0124013825a00ac0098011111e215c116800f005e1ba401981db03fe066c0028fda8067004c0078100805725d4009c3fb005d003e00787030025003e007802f0c861c04040400f806604b4008888f107a1f5c3dd888d05da114c0178015007a003c01c802b095616fc2e0871b1552060c9288ded278215742bb8295070a10f432e87e2807300e438d812d136e2cf201cc12d0022223c4108039008200541708172807b2c0c096803d045a0044447885712c60edc02184d90e46150457f40438d66004a01ec12d0022223c410803900820054170806e8027004c0174039807204b40088893045a00bc37483870692158a01cc6e9041500ce019802f025a190c01c90b9066100e6096822d0022223c42b802f00660dc462a81ff215202841b88c551226301c00183c9114100ce0968011112608b4017864315b200cc0db824c80670db4017c71b005e2f34017812d0022223c42b822d0ba618d4019800318be008c0ff8ec90bbe0edc6eb806b02ba10ba019c12d005e08b400e8011111e1e6456c402f825a00444478857045a174c85481ff18be00ba015c6cb026d00963c08060803f00141b787030e0a1c0400a801f004a137414083ef073a0e849b98d97140e1ed40df81690b290096156801f0e0200541b781a5006602ac1358025007a1bdc3aa80390ef216543da8d5b08e206143bd85a7052e00aa01ec36f004a06fc4f3801f00661c1438086b10d521c0c359800502d224040ae816b07361ffc2f3803d1392417405f82371f1d00f61b7801f0066240401281bf02d21ffc0b589e702ba001435486b3003a3d3c2848236804b0dbc00f803301561ac438286b3000a4e9c10e803d12021ffc49885e7004a007419a8eef013601c47a640258e021c0c9d6839b00da05bc012403d843a4e9c38086a90d6600e40b8877906460cd41a0804d008a417402c40338e0a1c0c5f386df0381007e35a836f1342007c13a80330381007e3808703000a0dbc0d283ef073a4dcc948801f140e02ac13687b5007a1bdc3ac87790eda03a49cf8f3d28a100f6381836f073a0fbc1d08169275a06fa01cc7010e062dc403683970276272201bc5491275001648f8387000a00f43188005070e247c01e83e5000649942ce825706de06940458149229e3dbc0ec80810f161e249ba936f006e2ee484a80d90126010c01c916b0092401201bcf6f120201f413c900522d603348dc4005870e010448f8641000a02a4114807f006e0294480806700420f9c1304067803a0cd4033407183fe02440388b588117022c0af89010ec1025e2898040811f023c5ac80958b72143c0468312811f0c8c00e892a807b065c01e40138c860202007d3b3278607fc007400b8016004a046c00b0e9d022e00582208113002c57e4087801637ba042c00b18710206005923880ff002c4b8407d801610e203ac00b114901ae160834f18be0cbc21f8f0480d337c42b6403d80160db4321803d1dba37bc05588b111d61b7c10c8be680af24ec02b8a81251900b61de802c80a31254020404f877e010201ec00b110100a61e085cf05ed005600a8029168900b629e8040805324ec2a6807d167d00964fe8428802b1c6c5a3400b807a01a4005850f0059002e00580510e121a2c040800b1f2a01447a08f910cea011a005c00b002a00f403487090e1605a40b7816304723e4474e8e471f31002e01e870900161b0402880250d461a7c35f868f0c16185a00ac03d00d21c24385800b0d821b1410a804f19420144035816301d6380c01280150d3e1a9c40383210051002e034803d02de002c03480510d821c2c35f87090d8a01d477d807f16aa041c140407f9e2a3e44351869f0d7e3ddc305808480eb01a401e802d8d3e1a940b185b90a1201fa00ac03d00a21c2c384802d002a2404144402d9b5e00f200ac03d120200f4034816902c605bc020800b0e161afc36181c5002a00b403a8ec31c6a3bec0d681f1022d01d600586c10d7e1b145aa402d80a23984735825f00110056020869f0d7e1b0c36286a5174602dc73c85130a122eb2005c00b010e0052014c03d00ea014438585070059005600a802900820224034803d02de3e42044c51b022d00a6034803d0d860224020816f02d239e42dc80288113002c043c03d00a21c2c03a8981005902060408068801701a401e816f0016021c64c86c316521454028869f0e121a9434785031581021e02886c10e123d04501868f1f221a04116812d1b5902060b7803c801701a4005803c80d301444fd405d9a462cea01ec03d00a2188201ec05d007a1a8c34f860a80bb014436086bf0c2e3d1c3418774807b0144360870b0d7e1c24362803d0c2e3d6c02e8f0105021dcc5aa405d80a21b0438587090d8a07ac040403d810e00f436086c5042a01a201ec0871c3e021c7be8089010e17bc028870b0e121474020842b00ba0a247808b2d007a271c7c38b4328b9022604380511e8d021e33e808680bb017473640878d7e1dd2042c5f716bd020626f821480e32cc41e08b2280a3014404080710d821afc0a482ad002a2b12028c08500e23df470f89010f2a0142042c071078a) (ReplayFast.packedGroup 5 0x941fd821500f60164001801f005601341e08009116a431a005c31300060004007800706c61c0c044801507f6002c0b4802c800f009c189836f000200941fd800f064600bc0df817d000d00bea18800e804f0e1c00dc313000200941fd800f042a01ec001801b0c7650c47318089010a331200dc313000200941fd821500f6000c02283e5218e02d4026906e801f0c4c019804902520c4c1fd802500f60164007801b005e007c17c80031672009c298804e8067143c013c5b90251003e01282f906260fec00f805d02520004001807b001e009c1c38096801f00041fd8abb05d20054007829f005e07cc18f4027894e0be401e84cd06f620a415b87c3004e0b6a014c4cd24fe0192011c0231fea020c8e2402380f201047fb401b8f4a0c4c00d863b00fd006e1898129006a008c1b1803b0056000455d800300b2006c1008029056e00e41e0805a8053016410080030b3a006c271802905b20444019803900a61efc3dc87c10da60ed43e2878304ca018c0d981b1053e039402181811222257c17e402987820b647f787c1104e00a2016c04d0011008e011802583f604a2011c703003600944698a1f06c6028c1af8003011200ec748802d176e2094406802321e9006e48f801a804710d418f401b8a5a04a200ac015002e025402c4015800a0e3a001c91f002a000c01b801b0006043c01186290a96117419d8391039a05d201dc06b031d000e48f80150006499400dc03b0079005600a9265062500561b7810f177216d400a83a101863e042dc801b013a201c933401b86de043c5dc8005037e16d400a80c30036022405880c700da143c0e58001011a019c02c853300dd01b61b7810f177200140df85b5002a0e84061801b011202c419a92928037072c000870525064ebc23383ff0c36216c345401586de06fc0e58f811002122c9f6836f037e16e428781cb1f02200400a82b1000200145dc80890162006c036808d0a9a0162024c001025100b6748800100b200b402440418836010203bc499008101c61fa804080df154c2cd406d8aa64a0200ac587002901ae2c2801480cf065400a40618e020052013c01d004d016e7f78bb70bba20a434c8e7a801f003c0474059801e2d6201dc00f0075001e007800680a7003c16f404d801e0a4a024c00f03bd011600780f28087003c532403d801e28b201cc00f18ad00ce0078d64805f003c582402b801e2c8a012c00f16f5007e0078b30802718540204011803e021a007c723001e068c4c280010ee5003e03b8013026a04b41168011111e215c007802b033607fc012402b825a00444478857045a004c0178375005600e42ef83b700b6))) (q (q (ReplayFast.packedGroup 4 0x1ffc0058005003e24ec287800f00122b9457b8aef142e012c2ba80711b1632a2004c001001208ec00e8005003e004438f8a2f17e62c1a008c00f059900260008005001e1ffc3e0882700220b34000801f1276143c00440118002499400a400d8002003c47a8005003e24ec2878a21164e2b9c08a801d04762bec9e187c1104e133400087ff003e24ec287869b08320edc0068079219d003600087ff127605ac011400b927a0002001c003000a007c00788e9165100269238ca9009e289a002c0110012006c00680050016011a008c0010022404c000401186de0024932801708d90036000901300020dbc00883a100121e749328075128d0026000836f0036002431180570062027c00683a0801300041b7901307f61be4357806924ca00c41d082b1002e4dcc61d800124ca404c018836f07420fec1588017004205c409580b100120702010c00106de00c4809801b127624040b5807305ca017c4a3400d80020d0449d870500424a34006401f8002001c9328a1a80371ffc0004015803209a2007c951000100360008395131e259c9b989c90012018490e8594801701dc0288b1e801307244a34007801a0006000891f0251000609483130002001c00a801b06c61c0c0448025001600245dd8a47085d0026003836306261c0c0448001002a) (ReplayFast.packedGroup 2 0x26000881f1056209441b84a70006001c36c87ff001624ec287871f16c201c427b82f30e4a011c00c8b5b00260842001c001000e003c932800b003e24ec2878b4b00062ca45a984a7099a207c36b8b4900320152003c001001e499449d850f000e0034004800316522bac253801d047600a2004c001001a)) (q (ReplayFast.packedGroup 1 0xfc0078003059a000c002801f000e32a470e40078002000c00386d90ffe002c002801f1276143c40f882910561f0c0048945145e28a42ba807109e9) (ReplayFast.packedGroup 0 0x20d0400088f524ca)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42000 : (runProg 6 (evenMask 217) (s42000,get4 s42000 0) p42000).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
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
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2895 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2896 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z3077 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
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
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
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
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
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
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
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
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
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
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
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
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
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
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h3 h15 h20 h40 h64 h76 h80 h84 h87 h96 h99 h104 h110 h116 h117 h127
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u32 := (R u96 Z1606 96)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s42000 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3651,(R Z6856 u99 99),(R u1 Z4 1)⟩,⟨Z882,Z4722,Z882,Z882⟩,⟨Z1818,Z5375,Z1818,Z1818⟩,⟨Z2652,Z5982,Z2652,Z2652⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3835,Z6972,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1124,Z5021,Z1124,Z1124⟩,⟨(R u7 Z1995 7),(R Z5507 u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u40 Z2897 40),(R Z6164 u116 116),(R u40 Z2897 40),(R u40 Z2897 40)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4179 u20 20) u84 84),(R Z7294 u80 80),(R u65 Z422 65)⟩,⟨Z1372,(R (R Z5110 u20 20) u84 84),Z1372,Z1372⟩,⟨Z2234,(R Z5707 u127 127),Z2234,Z2234⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6394 u116 116),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z606,Z4503,Z7589,Z606⟩,⟨(R (R Z1576 u15 15) u32 32),Z5215,(R (R Z1576 u15 15) u32 32),(R (R Z1576 u15 15) u32 32)⟩,⟨(R Z2426 u15 15),(R Z5812 u117 117),(R Z2426 u15 15),(R Z2426 u15 15)⟩,⟨Z3451,(R Z6652 u99 99),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3708,(R Z6886 u80 80),(R u65 Z24 65)⟩,⟨Z928,(R (R Z4912 u20 20) u84 84),Z928,Z928⟩,⟨(R u40 Z1835 40),Z5401,(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨Z2680,(R Z6024 u116 116),Z2680,Z2680⟩⟩,⟨⟨Z288,Z3883,(R Z7036 u116 116),Z288⟩,⟨(R (R Z1203 u20 20) u32 32),(R Z5047 u117 117),(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨(R u40 Z2054 40),Z5563,(R u40 Z2054 40),(R u40 Z2054 40)⟩,⟨(R u121 Z2950 121),Z6232,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u76 Z469 76),(R Z4239 u117 117),Z7332,(R u76 Z469 76)⟩,⟨Z1393,(R (R Z5142 u20 20) u84 84),Z1393,Z1393⟩,⟨Z2256,Z5738,Z2256,Z2256⟩,⟨(R u64 (R u62 Z3275 62) 64),Z6456,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨Z650,Z4579,(R Z7630 u116 116),Z650⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),Z5270,(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,⟨(R u64 Z2460 64),(R (R Z5834 u117 117) u127 127),(R u64 Z2460 64),(R u64 Z2460 64)⟩,⟨Z3524,Z6713,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3738,Z6903,(R u1 Z40 1)⟩,⟨Z1038,Z4942,Z1038,Z1038⟩,⟨Z1897,Z5429,Z1897,Z1897⟩,⟨(R u126 Z2816 126),Z6064,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z318 71),Z4087,(R (R Z7075 u80 80) u99 99),(R u71 Z318 71)⟩,⟨(R u121 Z1265 121),(R (R (R Z5069 u20 20) u84 84) u117 117),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2128 121),Z5663,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6292,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z509,(R Z4310 u127 127),(R Z7393 u116 116),Z509⟩,⟨(R u96 (R u76 Z1439 76) 96),(R (R (R Z5168 u20 20) u84 84) u117 117),(R u96 (R u76 Z1439 76) 96),(R u96 (R u76 Z1439 76) 96)⟩,⟨(R u76 Z2281 76),Z5765,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3351,Z6518,Z3351,Z3351⟩⟩,⟨⟨(R (R Z702 u80 80) u110 110),Z4630,Z7738,(R (R Z702 u80 80) u110 110)⟩,⟨Z1729,(R Z5297 u127 127),Z1729,Z1729⟩,⟨(R u57 Z2515 57),Z5850,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3569,(R Z6749 u80 80),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3786,(R Z6937 u80 80),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1098 u30 30) u54 54),Z4997,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1957,(R Z5480 u127 127),Z1957,Z1957⟩,⟨Z2846,Z6114,Z2846,Z2846⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4144 u20 20) u84 84),(R (R Z7200 u80 80) u116 116),(R u7 Z340 7)⟩,⟨Z1328,(R (R Z5088 u20 20) u84 84),Z1328,Z1328⟩,⟨(R Z2188 u110 110),(R Z5689 u117 117),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u121 Z3058 121),(R Z6340 u80 80),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u76 Z576 76),Z4395,(R Z7510 u116 116),(R u76 Z576 76)⟩,⟨Z1499,(R (R (R Z5186 u20 20) u84 84) u127 127),Z1499,Z1499⟩,⟨Z2336,Z5786,Z2336,Z2336⟩,⟨Z3388,Z6592,Z3388,Z3388⟩⟩,⟨⟨Z811,Z4666,(R Z7800 u99 99),Z811⟩,⟨Z1757,Z5333,Z1757,Z1757⟩,⟨Z2596,(R (R Z5870 u117 117) u127 127),Z2596,Z2596⟩,⟨Z3606,Z6808,Z3606,Z3606⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3671,(R Z6865 u99 99),(R u1 Z12 1)⟩,⟨Z899,(R Z4727 u127 127),Z899,Z899⟩,⟨Z1822,(R Z5381 u127 127),Z1822,Z1822⟩,⟨(R (R Z2662 u99 99) u116 116),Z5992,(R (R Z2662 u99 99) u116 116),(R (R Z2662 u99 99) u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3841,(R Z6990 u116 116),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1128,Z5031,Z1128,Z1128⟩,⟨(R u71 Z2019 71),(R Z5538 u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z2926 u116 116) u128 128),Z6180,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4184 u20 20) u84 84),(R Z7299 u80 80),(R u65 Z430 65)⟩,⟨Z1378,(R (R Z5127 u20 20) u84 84),Z1378,Z1378⟩,⟨(R Z2239 u99 99),Z5719,(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨(R u126 Z3204 126),Z6410,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R Z621 u15 15),(R Z4512 u127 127),Z7594,(R Z621 u15 15)⟩,⟨(R u96 Z1580 96),(R Z5231 u117 117),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2431,Z5817,Z2431,Z2431⟩,⟨Z3470,(R Z6668 u116 116),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3715,Z6890,(R u65 Z28 65)⟩,⟨(R (R Z942 u3 3) u20 20),(R (R Z4916 u20 20) u84 84),(R (R Z942 u3 3) u20 20),(R (R Z942 u3 3) u20 20)⟩,⟨(R (R (R Z1865 u99 99) u104 104) u116 116),(R Z5407 u127 127),(R (R (R Z1865 u99 99) u104 104) u116 116),(R (R (R Z1865 u99 99) u104 104) u116 116)⟩,⟨(R Z2691 u20 20),Z6034,(R Z2691 u20 20),(R Z2691 u20 20)⟩⟩,⟨⟨Z292,Z3947,Z7056,Z292⟩,⟨(R (R Z1208 u20 20) u32 32),(R (R Z5053 u117 117) u127 127),(R (R Z1208 u20 20) u32 32),(R (R Z1208 u20 20) u32 32)⟩,⟨(R u57 Z2089 57),(R Z5577 u117 117),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2954 121),Z6244,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z476,(R Z4251 u127 127),(R Z7336 u99 99),Z476⟩,⟨(R (R Z1417 u12 12) u32 32),(R (R Z5150 u20 20) u84 84),(R (R Z1417 u12 12) u32 32),(R (R Z1417 u12 12) u32 32)⟩,⟨Z2269,Z5745,Z2269,Z2269⟩,⟨Z3317,(R Z6466 u99 99),Z3317,Z3317⟩⟩,⟨⟨Z654,Z4590,(R Z7650 u116 116),Z654⟩,⟨(R u1 Z1672 1),Z5278,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u64 Z2464 64),Z5838,(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3533,Z6718,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3752,Z6919,(R u1 Z45 1)⟩,⟨Z1047,(R Z4951 u127 127),Z1047,Z1047⟩,⟨Z1919,Z5457,Z1919,Z1919⟩,⟨Z2826,(R Z6076 u99 99),Z2826,Z2826⟩⟩,⟨⟨(R u71 Z324 71),Z4114,(R Z7088 u99 99),(R u71 Z324 71)⟩,⟨(R u121 Z1274 121),(R (R Z5073 u20 20) u84 84),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2151,Z5670,Z2151,Z2151⟩,⟨(R u57 Z3020 57),(R Z6300 u80 80),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R (R Z518 u3 3) u12 12) u15 15),Z4340,(R Z7450 u80 80),(R (R (R Z518 u3 3) u12 12) u15 15)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5172 u20 20) u84 84),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2285,(R Z5770 u117 117),Z2285,Z2285⟩,⟨Z3357,Z6532,Z3357,Z3357⟩⟩,⟨⟨(R u71 Z745 71),Z4639,(R Z7751 u99 99),(R u71 Z745 71)⟩,⟨Z1739,Z5305,Z1739,Z1739⟩,⟨(R u121 Z2535 121),(R Z5857 u117 117),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3581,(R Z6764 u80 80),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u3 3) u12 12) u20 20),Z3800,(R Z6945 u80 80),(R (R (R Z162 u3 3) u12 12) u20 20)⟩,⟨Z1103,Z5003,Z1103,Z1103⟩,⟨(R (R Z1972 u104 104) u110 110),Z5488,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R (R Z2874 u87 87) u117 117),Z6124,(R (R Z2874 u87 87) u117 117),(R (R Z2874 u87 87) u117 117)⟩⟩,⟨⟨(R u40 (R u7 Z344 7) 40),(R (R Z4152 u20 20) u84 84),(R Z7246 u116 116),(R u40 (R u7 Z344 7) 40)⟩,⟨Z1339,(R (R Z5094 u20 20) u84 84),Z1339,Z1339⟩,⟨Z2198,(R Z5694 u117 117),Z2198,Z2198⟩,⟨Z3071,Z6352,Z3071,Z3071⟩⟩,⟨⟨(R u76 Z586 76),(R Z4408 u117 117),Z7543,(R u76 Z586 76)⟩,⟨(R u126 Z1536 126),(R (R Z5190 u20 20) u84 84),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R Z2345 u110 110),Z5790,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3415,(R Z6604 u99 99),Z3415,Z3415⟩⟩,⟨⟨(R u1 Z827 1),(R Z4671 u127 127),(R (R Z7821 u99 99) u116 116),(R u1 Z827 1)⟩,⟨Z1761,Z5356,Z1761,Z1761⟩,⟨(R Z2610 u116 116),Z5956,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3611,(R Z6822 u99 99),Z3611,Z3611⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3679,(R Z6872 u116 116),(R u1 Z16 1)⟩,⟨Z910,(R Z4732 u127 127),Z910,Z910⟩,⟨Z1826,Z5390,Z1826,Z1826⟩,⟨Z2667,Z6000,Z2667,Z2667⟩⟩,⟨⟨Z267,Z3861,Z7012,Z267⟩,⟨(R u7 Z1139 7),Z5037,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u40 Z2036 40),(R Z5550 u127 127),(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨(R u57 Z2939 57),Z6200,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z450,Z4196,Z7308,Z450⟩,⟨Z1385,(R (R Z5132 u20 20) u84 84),Z1385,Z1385⟩,⟨Z2243,Z5730,Z2243,Z2243⟩,⟨(R u64 Z3219 64),(R Z6424 u99 99),(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨Z629,Z4542,(R Z7603 u116 116),Z629⟩,⟨(R (R Z1605 u87 87) u127 127),Z5253,(R (R Z1605 u87 87) u127 127),(R (R Z1605 u87 87) u127 127)⟩,⟨(R Z2448 u127 127),Z5821,(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3475,(R Z6694 u116 116),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3722,(R Z6894 u99 99),(R u65 Z32 65)⟩,⟨(R (R Z966 u84 84) u87 87),Z4929,(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨Z1871,(R (R Z5414 u117 117) u127 127),Z1871,Z1871⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6042 u80 80),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z296,Z4056,(R Z7061 u99 99),Z296⟩,⟨(R u96 Z1228 96),(R (R Z5057 u20 20) u84 84),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u121 Z2112 121),(R (R Z5583 u117 117) u127 127),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2958 121),Z6260,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u76 Z480 76),Z4274,(R Z7341 u116 116),(R u76 Z480 76)⟩,⟨(R u76 Z1423 76),(R (R Z5155 u20 20) u84 84),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2273,Z5750,Z2273,Z2273⟩,⟨Z3321,Z6480,Z3321,Z3321⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4607 u117 117),(R Z7676 u116 116),(R (R Z677 u30 30) u46 46)⟩,⟨(R u65 Z1703 65),Z5285,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R (R Z2501 u104 104) u110 110) u128 128),(R Z5842 u127 127),(R (R (R Z2501 u104 104) u110 110) u128 128),(R (R (R Z2501 u104 104) u110 110) u128 128)⟩,⟨Z3547,Z6728,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3757,Z6923,(R u65 Z65 65)⟩,⟨(R (R Z1073 u87 87) u117 117),(R Z4965 u127 127),(R (R Z1073 u87 87) u117 117),(R (R Z1073 u87 87) u117 117)⟩,⟨(R Z1923 u117 117),Z5462,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2831,Z6092,Z2831,Z2831⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4123 u20 20) u84 84),(R Z7135 u116 116),(R u71 Z331 71)⟩,⟨(R u121 Z1280 121),(R (R Z5080 u20 20) u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2162 u46 46) u58 58),Z5677,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u57 Z3030 57),(R Z6314 u80 80),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u76 Z525 76),Z4364,(R (R Z7471 u80 80) u99 99),(R u76 Z525 76)⟩,⟨Z1484,(R (R Z5176 u20 20) u84 84),Z1484,Z1484⟩,⟨Z2289,Z5777,Z2289,Z2289⟩,⟨Z3375,Z6560,Z3375,Z3375⟩⟩,⟨⟨(R u71 Z751 71),(R Z4647 u127 127),(R Z7764 u116 116),(R u71 Z751 71)⟩,⟨Z1746,(R Z5311 u127 127),Z1746,Z1746⟩,⟨(R u121 Z2548 121),(R Z5861 u127 127),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3586,(R Z6777 u116 116),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R (R (R Z166 u3 3) u12 12) u20 20),Z3806,(R Z6952 u99 99),(R (R (R Z166 u3 3) u12 12) u20 20)⟩,⟨Z1112,Z5007,Z1112,Z1112⟩,⟨Z1977,(R Z5498 u127 127),Z1977,Z1977⟩,⟨Z2878,Z6136,Z2878,Z2878⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),(R (R Z4162 u20 20) u84 84),(R Z7263 u116 116),(R (R Z386 u80 80) u104 104)⟩,⟨Z1347,(R (R (R Z5098 u20 20) u84 84) u117 117),Z1347,Z1347⟩,⟨Z2207,Z5699,Z2207,Z2207⟩,⟨(R u64 Z3090 64),Z6368,(R u64 Z3090 64),(R u64 Z3090 64)⟩⟩,⟨⟨(R (R u76 Z593 76) u80 80),(R Z4420 u127 127),Z7554,(R (R u76 Z593 76) u80 80)⟩,⟨(R u126 Z1544 126),Z5197,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2402,(R Z5795 u127 127),Z2402,Z2402⟩,⟨Z3425,Z6626,Z3425,Z3425⟩⟩,⟨⟨(R u65 Z847 65),(R Z4691 u127 127),(R (R Z7830 u99 99) u116 116),(R u65 Z847 65)⟩,⟨Z1767,(R Z5362 u127 127),Z1767,Z1767⟩,⟨Z2616,Z5964,Z2616,Z2616⟩,⟨Z3633,Z6833,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3692,(R Z6881 u116 116),(R u65 Z20 65)⟩,⟨(R Z914 u84 84),(R (R Z4907 u20 20) u84 84),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R u40 Z1830 40),Z5397,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨Z2672,Z6016,Z2672,Z2672⟩⟩,⟨⟨Z271,Z3866,(R Z7019 u99 99),Z271⟩,⟨(R u7 Z1146 7),(R Z5041 u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u40 Z2047 40),(R Z5558 u127 127),(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨(R u57 Z2946 57),Z6220,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z461 u12 12),Z4211,Z7322,(R Z461 u12 12)⟩,⟨Z1389,(R (R Z5136 u20 20) u84 84),Z1389,Z1389⟩,⟨Z2248,(R Z5734 u117 117),Z2248,Z2248⟩,⟨(R Z3237 u61 61),Z6440,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨Z644,(R Z4552 u127 127),(R (R Z7616 u99 99) u116 116),Z644⟩,⟨(R u96 Z1643 96),Z5262,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R Z2452 u127 127),Z5829,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3503,(R Z6702 u116 116),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3732,(R Z6899 u116 116),(R u1 Z36 1)⟩,⟨Z1023,(R Z4936 u127 127),Z1023,Z1023⟩,⟨Z1888,Z5420,Z1888,Z1888⟩,⟨(R u126 Z2809 126),Z6050,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u7 Z306 7),Z4076,(R Z7070 u80 80),(R u7 Z306 7)⟩,⟨(R u57 Z1242 57),(R (R Z5064 u20 20) u84 84),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2121 121),Z5656,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2962 121),Z6280,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z484,Z4290,(R Z7370 u99 99),Z484⟩,⟨(R u76 Z1430 76),(R (R Z5159 u20 20) u84 84),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u76 Z2277 76),(R Z5757 u117 117),(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨Z3327,Z6500,Z3327,Z3327⟩⟩,⟨⟨Z686,(R Z4618 u127 127),(R Z7710 u116 116),Z686⟩,⟨Z1714,Z5292,Z1714,Z1714⟩,⟨(R (R (R (R Z2506 u80 80) u104 104) u110 110) u128 128),(R Z5846 u127 127),(R (R (R (R Z2506 u80 80) u104 104) u110 110) u128 128),(R (R (R (R Z2506 u80 80) u104 104) u110 110) u128 128)⟩,⟨Z3563,Z6738,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3778,(R Z6932 u80 80),(R u65 Z69 65)⟩,⟨Z1077,(R Z4978 u127 127),Z1077,Z1077⟩,⟨Z1931,(R Z5472 u127 127),Z1931,Z1931⟩,⟨Z2837,Z6106,Z2837,Z2837⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4131 u20 20) u84 84),(R Z7172 u116 116),(R u7 Z336 7)⟩,⟨(R (R Z1313 u30 30) u58 58),(R (R (R Z5084 u20 20) u84 84) u117 117),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R Z2183 u110 110),Z5685,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u57 Z3034 57),(R Z6328 u80 80),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z535,Z4376,Z7491,Z535⟩,⟨Z1495,(R (R Z5181 u20 20) u84 84),Z1495,Z1495⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5782 u127 127),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3382,(R Z6576 u99 99),Z3382,Z3382⟩⟩,⟨⟨(R (R (R Z781 u12 12) u15 15) u32 32),(R Z4659 u117 117),(R Z7768 u116 116),(R (R (R Z781 u12 12) u15 15) u32 32)⟩,⟨Z1752,Z5321,Z1752,Z1752⟩,⟨(R (R Z2581 u54 54) u58 58),Z5866,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3593,(R (R Z6786 u80 80) u99 99),Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z194,Z3823,Z6958,Z194⟩,⟨Z1118,Z5014,Z1118,Z1118⟩,⟨(R u40 (R u7 Z1987 7) 40),(R Z5503 u117 117),(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,⟨(R u64 Z2887 64),Z6154,(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4170 u20 20) u84 84),(R (R Z7276 u99 99) u116 116),(R u1 Z398 1)⟩,⟨Z1361,(R (R Z5103 u20 20) u84 84),Z1361,Z1361⟩,⟨Z2216,(R Z5703 u117 117),Z2216,Z2216⟩,⟨(R (R Z3119 u116 116) u128 128),Z6380,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R (R u76 Z597 76) u80 80),Z4486,Z7574,(R (R u76 Z597 76) u80 80)⟩,⟨Z1564,Z5203,Z1564,Z1564⟩,⟨Z2413,Z5799,Z2413,Z2413⟩,⟨Z3441,(R Z6640 u99 99),Z3441,Z3441⟩⟩,⟨⟨(R u65 Z854 65),(R Z4712 u117 117),(R Z7840 u116 116),(R u65 Z854 65)⟩,⟨(R Z1788 u3 3),Z5368,(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨Z2629,Z5974,Z2629,Z2629⟩,⟨Z3644,Z6842,Z3644,Z3644⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3661,Z6859,(R u1 Z5 1)⟩,⟨(R Z888 u20 20),Z4723,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u40 Z1819 40),Z5376,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨Z2657,Z5984,Z2657,Z2657⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3837,Z6973,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1125,Z5022,Z1125,Z1125⟩,⟨(R u7 Z1996 7),Z5524,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u64 (R u40 Z2898 40) 64),Z6168,(R u64 (R u40 Z2898 40) 64),(R u64 (R u40 Z2898 40) 64)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4180 u20 20) u84 84),(R Z7295 u80 80),(R u65 Z424 65)⟩,⟨Z1373,(R (R (R Z5111 u20 20) u84 84) u117 117),Z1373,Z1373⟩,⟨(R Z2236 u99 99),Z5710,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6400,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z609,Z4506,(R Z7590 u99 99),Z609⟩,⟨(R (R Z1577 u15 15) u32 32),Z5220,(R (R Z1577 u15 15) u32 32),(R (R Z1577 u15 15) u32 32)⟩,⟨(R Z2427 u15 15),Z5814,(R Z2427 u15 15),(R Z2427 u15 15)⟩,⟨Z3456,Z6660,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3710,Z6887,(R u65 Z25 65)⟩,⟨(R (R Z938 u3 3) u20 20),(R (R Z4913 u20 20) u84 84),(R (R Z938 u3 3) u20 20),(R (R Z938 u3 3) u20 20)⟩,⟨(R u40 Z1836 40),(R Z5402 u127 127),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨Z2683,Z6028,Z2683,Z2683⟩⟩,⟨⟨Z289,Z3887,(R Z7046 u99 99),Z289⟩,⟨(R Z1205 u20 20),Z5048,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u40 Z2055 40),(R Z5565 u127 127),(R u40 Z2055 40),(R u40 Z2055 40)⟩,⟨(R u121 Z2951 121),(R Z6234 u80 80),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u76 Z470 76),(R Z4240 u117 117),Z7333,(R u76 Z470 76)⟩,⟨Z1394,(R (R Z5146 u20 20) u84 84),Z1394,Z1394⟩,⟨Z2259,(R Z5739 u117 117),Z2259,Z2259⟩,⟨(R u64 (R u62 Z3276 62) 64),Z6460,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨Z651,Z4582,(R Z7632 u116 116),Z651⟩,⟨Z1659,Z5275,Z1659,Z1659⟩,⟨Z2461,Z5835,Z2461,Z2461⟩,⟨Z3527,Z6714,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3739,Z6905,(R u1 Z41 1)⟩,⟨Z1041,Z4946,Z1041,Z1041⟩,⟨Z1898,Z5443,Z1898,Z1898⟩,⟨(R u126 Z2818 126),Z6066,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z319 71),Z4092,(R Z7078 u80 80),(R u71 Z319 71)⟩,⟨(R u121 Z1268 121),(R (R Z5070 u20 20) u84 84),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2131,Z5665,Z2131,Z2131⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6294 u80 80),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R (R (R Z514 u3 3) u12 12) u15 15),(R Z4311 u127 127),(R Z7399 u80 80),(R (R (R Z514 u3 3) u12 12) u15 15)⟩,⟨Z1447,(R (R Z5169 u20 20) u84 84),Z1447,Z1447⟩,⟨Z2282,Z5766,Z2282,Z2282⟩,⟨Z3352,Z6520,Z3352,Z3352⟩⟩,⟨⟨(R Z703 u110 110),Z4632,Z7740,(R Z703 u110 110)⟩,⟨Z1734,Z5298,Z1734,Z1734⟩,⟨(R u57 Z2518 57),(R Z5851 u127 127),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3570,Z6754,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3789,(R Z6938 u80 80),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1100 u30 30) u54 54),Z4999,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1960,Z5481,Z1960,Z1960⟩,⟨Z2850,Z6116,Z2850,Z2850⟩⟩,⟨⟨(R u40 (R u7 Z341 7) 40),(R (R Z4147 u20 20) u84 84),Z7217,(R u40 (R u7 Z341 7) 40)⟩,⟨Z1331,(R (R Z5091 u20 20) u84 84),Z1331,Z1331⟩,⟨Z2189,Z5690,Z2189,Z2189⟩,⟨(R u121 Z3059 121),(R (R Z6342 u80 80) u116 116),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u76 Z580 76),Z4396,(R Z7520 u116 116),(R u76 Z580 76)⟩,⟨(R u126 (R u96 Z1530 96) 126),(R (R (R Z5187 u20 20) u84 84) u117 117),(R u126 (R u96 Z1530 96) 126),(R u126 (R u96 Z1530 96) 126)⟩,⟨Z2339,(R Z5787 u127 127),Z2339,Z2339⟩,⟨Z3390,(R Z6596 u116 116),Z3390,Z3390⟩⟩,⟨⟨(R u1 Z814 1),Z4667,(R (R Z7801 u99 99) u116 116),(R u1 Z814 1)⟩,⟨Z1758,(R Z5339 u127 127),Z1758,Z1758⟩,⟨Z2605,(R (R Z5871 u117 117) u127 127),Z2605,Z2605⟩,⟨Z3608,(R Z6811 u99 99),Z3608,Z3608⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3674,(R Z6866 u99 99),(R u1 Z13 1)⟩,⟨Z907,(R Z4728 u127 127),Z907,Z907⟩,⟨(R u40 Z1823 40),Z5383,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R (R Z2663 u99 99) u116 116),Z5994,(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩⟩,⟨⟨Z247,Z3854,Z6998,Z247⟩,⟨(R u7 Z1132 7),Z5034,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2023 71),(R Z5541 u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z2928 u104 104) u128 128),Z6184,(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4186 u20 20) u84 84) u127 127),(R (R Z7300 u80 80) u99 99),(R u65 Z431 65)⟩,⟨Z1379,(R (R Z5128 u20 20) u84 84),Z1379,Z1379⟩,⟨(R Z2240 u99 99),Z5723,(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨(R u126 Z3206 126),Z6412,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R Z623 u15 15),Z4524,(R Z7595 u116 116),(R Z623 u15 15)⟩,⟨(R u96 Z1582 96),(R Z5234 u127 127),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨Z2434,Z5818,Z2434,Z2434⟩,⟨Z3471,Z6672,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3716,Z6891,(R u65 Z29 65)⟩,⟨(R Z943 u3 3),(R (R Z4918 u20 20) u84 84),(R Z943 u3 3),(R Z943 u3 3)⟩,⟨(R (R (R Z1867 u99 99) u104 104) u116 116),Z5410,(R (R (R Z1867 u99 99) u104 104) u116 116),(R (R (R Z1867 u99 99) u104 104) u116 116)⟩,⟨Z2735,Z6036,Z2735,Z2735⟩⟩,⟨⟨Z293,Z3963,Z7058,Z293⟩,⟨(R u96 Z1222 96),Z5054,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u57 Z2095 57),Z5578,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2955 121),Z6248,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u76 Z477 76),(R Z4252 u127 127),Z7337,(R u76 Z477 76)⟩,⟨(R (R (R Z1419 u12 12) u20 20) u32 32),(R (R Z5151 u20 20) u84 84),(R (R (R Z1419 u12 12) u20 20) u32 32),(R (R (R Z1419 u12 12) u20 20) u32 32)⟩,⟨Z2270,(R Z5746 u127 127),Z2270,Z2270⟩,⟨Z3318,(R Z6468 u99 99),Z3318,Z3318⟩⟩,⟨⟨Z657,Z4594,Z7659,Z657⟩,⟨(R u65 Z1692 65),Z5279,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u40 Z2472 40),(R Z5839 u117 117),(R u40 Z2472 40),(R u40 Z2472 40)⟩,⟨Z3534,Z6720,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3753,Z6920,(R u65 Z62 65)⟩,⟨Z1049,Z4955,Z1049,Z1049⟩,⟨(R Z1920 u117 117),Z5458,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2827,Z6080,Z2827,Z2827⟩⟩,⟨⟨(R u71 Z326 71),Z4116,Z7092,(R u71 Z326 71)⟩,⟨(R u121 Z1276 121),(R (R Z5076 u20 20) u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5671 u127 127),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u57 Z3021 57),(R Z6304 u80 80),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R (R Z519 u3 3) u15 15),Z4342,(R (R Z7451 u80 80) u116 116),(R (R Z519 u3 3) u15 15)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5173 u20 20) u84 84),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u76 Z2286 76),Z5771,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3359,Z6536,Z3359,Z3359⟩⟩,⟨⟨(R u71 Z746 71),Z4640,(R (R Z7752 u99 99) u116 116),(R u71 Z746 71)⟩,⟨Z1741,(R Z5308 u117 117),Z1741,Z1741⟩,⟨(R u121 Z2541 121),(R Z5858 u117 117),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3582,Z6769,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u12 12),Z3801,Z6946,(R (R Z163 u3 3) u12 12)⟩,⟨Z1105,Z5004,Z1105,Z1105⟩,⟨(R (R Z1974 u104 104) u110 110),Z5491,(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R (R (R Z2875 u87 87) u117 117) u127 127),Z6126,(R (R (R Z2875 u87 87) u117 117) u127 127),(R (R (R Z2875 u87 87) u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4154 u20 20) u84 84),Z7254,(R u71 Z361 71)⟩,⟨Z1340,(R (R Z5095 u20 20) u84 84),Z1340,Z1340⟩,⟨Z2200,Z5696,Z2200,Z2200⟩,⟨(R u64 Z3077 64),Z6356,(R u64 Z3077 64),(R u64 Z3077 64)⟩⟩,⟨⟨(R u76 Z587 76),Z4412,(R Z7544 u116 116),(R u76 Z587 76)⟩,⟨(R u126 (R u96 Z1539 96) 126),(R (R (R Z5191 u20 20) u84 84) u127 127),(R u126 (R u96 Z1539 96) 126),(R u126 (R u96 Z1539 96) 126)⟩,⟨(R Z2346 u110 110),Z5791,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3420,Z6620,Z3420,Z3420⟩⟩,⟨⟨(R u65 Z840 65),(R Z4672 u127 127),(R Z7822 u99 99),(R u65 Z840 65)⟩,⟨Z1762,Z5357,Z1762,Z1762⟩,⟨Z2611,Z5958,Z2611,Z2611⟩,⟨Z3613,(R Z6827 u116 116),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3689,Z6878,(R u1 Z17 1)⟩,⟨(R Z911 u84 84),(R (R Z4904 u20 20) u84 84),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1827,Z5392,Z1827,Z1827⟩,⟨Z2668,(R Z6002 u99 99),Z2668,Z2668⟩⟩,⟨⟨Z268,Z3862,Z7013,Z268⟩,⟨(R u7 Z1141 7),(R Z5038 u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u40 Z2041 40),Z5551,(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨(R u57 Z2940 57),Z6204,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z458,Z4199,Z7309,Z458⟩,⟨Z1386,(R (R Z5133 u20 20) u84 84),Z1386,Z1386⟩,⟨Z2244,(R Z5731 u127 127),Z2244,Z2244⟩,⟨(R u64 Z3220 64),Z6428,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨Z632,Z4543,Z7604,Z632⟩,⟨(R u96 Z1633 96),Z5256,(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨Z2449,(R Z5822 u127 127),Z2449,Z2449⟩,⟨Z3489,(R Z6696 u116 116),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3725,Z6895,(R u65 Z33 65)⟩,⟨(R Z967 u84 84),Z4931,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1876,Z5415,Z1876,Z1876⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6044 u80 80),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z297,Z4062,Z7064,Z297⟩,⟨(R (R Z1231 u84 84) u87 87),(R (R Z5058 u20 20) u84 84),(R (R Z1231 u84 84) u87 87),(R (R Z1231 u84 84) u87 87)⟩,⟨(R u121 Z2115 121),Z5584,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2959 121),Z6264,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u76 Z481 76),Z4275,(R Z7351 u116 116),(R u76 Z481 76)⟩,⟨Z1424,(R (R (R Z5156 u20 20) u84 84) u127 127),Z1424,Z1424⟩,⟨Z2274,(R Z5751 u127 127),Z2274,Z2274⟩,⟨Z3322,Z6484,Z3322,Z3322⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4608 u117 117),(R Z7683 u116 116),(R (R Z678 u30 30) u46 46)⟩,⟨(R u65 Z1704 65),(R Z5288 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R (R Z2503 u80 80) u110 110) u128 128),(R Z5843 u117 117),(R (R (R Z2503 u80 80) u110 110) u128 128),(R (R (R Z2503 u80 80) u110 110) u128 128)⟩,⟨Z3548,(R Z6729 u116 116),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3763,Z6924,(R u65 Z66 65)⟩,⟨(R Z1074 u117 117),Z4971,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1924,(R Z5463 u127 127),Z1924,Z1924⟩,⟨Z2832,(R Z6094 u116 116),Z2832,Z2832⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R (R Z4127 u20 20) u84 84),(R Z7145 u99 99),(R (R u71 Z333 71) u87 87)⟩,⟨Z1288,(R (R Z5081 u20 20) u84 84),Z1288,Z1288⟩,⟨Z2164,Z5678,Z2164,Z2164⟩,⟨(R u57 Z3031 57),(R Z6316 u80 80),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u76 Z526 76),(R Z4366 u127 127),(R (R (R Z7472 u80 80) u99 99) u116 116),(R u76 Z526 76)⟩,⟨Z1485,(R (R (R Z5177 u20 20) u84 84) u127 127),Z1485,Z1485⟩,⟨Z2295,(R Z5778 u127 127),Z2295,Z2295⟩,⟨Z3376,(R Z6562 u116 116),Z3376,Z3376⟩⟩,⟨⟨(R Z754 u80 80),(R Z4648 u127 127),Z7765,(R Z754 u80 80)⟩,⟨Z1749,(R Z5312 u127 127),Z1749,Z1749⟩,⟨Z2560,(R Z5862 u127 127),Z2560,Z2560⟩,⟨Z3587,(R Z6780 u80 80),Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3808,Z6953,(R u76 Z182 76)⟩,⟨Z1113,(R Z5008 u117 117),Z1113,Z1113⟩,⟨(R u40 (R u7 Z1981 7) 40),(R Z5499 u117 117),(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,⟨(R u40 Z2884 40),(R Z6142 u99 99),(R u40 Z2884 40),(R u40 Z2884 40)⟩⟩,⟨⟨Z387,(R (R Z4164 u20 20) u84 84),Z7264,Z387⟩,⟨Z1349,(R (R Z5099 u20 20) u84 84),Z1349,Z1349⟩,⟨Z2209,Z5700,Z2209,Z2209⟩,⟨(R Z3095 u58 58),Z6370,(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨(R (R u76 Z594 76) u80 80),Z4472,Z7563,(R (R u76 Z594 76) u80 80)⟩,⟨(R u126 Z1545 126),Z5198,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2404,Z5796,Z2404,Z2404⟩,⟨Z3427,Z6628,Z3427,Z3427⟩⟩,⟨⟨(R u65 Z849 65),(R Z4706 u127 127),(R Z7831 u99 99),(R u65 Z849 65)⟩,⟨Z1770,Z5363,Z1770,Z1770⟩,⟨Z2619,Z5968,Z2619,Z2619⟩,⟨Z3635,Z6839,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3694,(R Z6883 u116 116),(R u65 Z21 65)⟩,⟨Z915,(R (R Z4909 u20 20) u84 84),Z915,Z915⟩,⟨(R u40 Z1831 40),Z5398,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨Z2674,Z6018,Z2674,Z2674⟩⟩,⟨⟨Z272,Z3868,(R (R Z7020 u99 99) u116 116),Z272⟩,⟨(R u7 Z1148 7),Z5044,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u40 Z2048 40),Z5559,(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨(R u57 Z2947 57),Z6224,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z462 u12 12),Z4212,(R Z7325 u99 99),(R Z462 u12 12)⟩,⟨Z1390,(R (R (R Z5137 u20 20) u84 84) u127 127),Z1390,Z1390⟩,⟨Z2250,Z5735,Z2250,Z2250⟩,⟨(R u64 (R u62 Z3265 62) 64),(R Z6444 u116 116),(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨Z646,Z4555,(R Z7621 u116 116),Z646⟩,⟨(R (R u96 (R Z1655 u80 80) 96) u128 128),Z5263,(R (R u96 (R Z1655 u80 80) 96) u128 128),(R (R u96 (R Z1655 u80 80) 96) u128 128)⟩,⟨(R Z2453 u127 127),(R Z5831 u127 127),(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3505,(R Z6704 u116 116),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3733,Z6900,(R u1 Z37 1)⟩,⟨Z1025,Z4937,Z1025,Z1025⟩,⟨Z1893,Z5423,Z1893,Z1893⟩,⟨(R u126 Z2812 126),Z6052,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u7 Z309 7),Z4080,(R Z7072 u80 80),(R u7 Z309 7)⟩,⟨(R u57 Z1244 57),(R (R Z5065 u20 20) u84 84),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u121 Z2123 121),Z5658,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2963 121),Z6284,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z485,(R Z4298 u117 117),(R Z7377 u99 99),Z485⟩,⟨(R u96 (R u76 Z1432 76) 96),(R (R Z5163 u20 20) u84 84),(R u96 (R u76 Z1432 76) 96),(R u96 (R u76 Z1432 76) 96)⟩,⟨(R u76 Z2278 76),Z5759,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3328,Z6502,Z3328,Z3328⟩⟩,⟨⟨Z695,(R Z4620 u127 127),(R (R Z7716 u99 99) u116 116),Z695⟩,⟨Z1723,(R Z5294 u117 117),Z1723,Z1723⟩,⟨Z2507,(R Z5847 u117 117),Z2507,Z2507⟩,⟨Z3564,Z6740,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3780,(R Z6933 u80 80),(R u65 Z70 65)⟩,⟨Z1079,Z4991,Z1079,Z1079⟩,⟨(R u40 Z1937 40),Z5473,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨Z2839,Z6108,Z2839,Z2839⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4132 u20 20) u84 84),Z7176,(R u7 Z337 7)⟩,⟨(R (R Z1314 u30 30) u58 58),(R (R Z5085 u20 20) u84 84),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R Z2185 u110 110),(R Z5686 u127 127),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u121 Z3046 121),(R Z6334 u80 80),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z545,Z4383,Z7493,Z545⟩,⟨Z1496,(R (R (R Z5182 u20 20) u84 84) u127 127),Z1496,Z1496⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5783 u117 117),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3384,Z6580,Z3384,Z3384⟩⟩,⟨⟨(R (R Z782 u15 15) u32 32),(R Z4660 u117 117),(R (R Z7780 u99 99) u116 116),(R (R Z782 u15 15) u32 32)⟩,⟨Z1754,Z5322,Z1754,Z1754⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z5867 u127 127),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3594,(R Z6787 u80 80),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3824,Z6961,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1119,Z5018,Z1119,Z1119⟩,⟨(R u7 Z1990 7),(R Z5504 u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u40 Z2888 40),Z6158,(R u40 Z2888 40),(R u40 Z2888 40)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4171 u20 20) u84 84),(R Z7281 u116 116),(R u65 Z415 65)⟩,⟨Z1363,(R (R Z5106 u20 20) u84 84),Z1363,Z1363⟩,⟨Z2221,(R (R Z5704 u117 117) u127 127),Z2221,Z2221⟩,⟨(R Z3120 u128 128),Z6386,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R (R u76 Z598 76) u80 80),Z4488,(R Z7576 u116 116),(R (R u76 Z598 76) u80 80)⟩,⟨Z1566,Z5206,Z1566,Z1566⟩,⟨Z2422,Z5800,Z2422,Z2422⟩,⟨Z3443,(R Z6644 u99 99),Z3443,Z3443⟩⟩,⟨⟨(R u65 Z856 65),(R Z4715 u117 117),(R Z7842 u116 116),(R u65 Z856 65)⟩,⟨(R Z1789 u3 3),(R Z5369 u117 117),(R Z1789 u3 3),(R Z1789 u3 3)⟩,⟨Z2632,Z5976,Z2632,Z2632⟩,⟨Z3645,(R Z6846 u116 116),Z3645,Z3645⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3663,(R Z6861 u116 116),(R u1 Z6 1)⟩,⟨Z895,Z4724,Z895,Z895⟩,⟨Z1820,(R Z5378 u117 117),Z1820,Z1820⟩,⟨(R (R Z2660 u99 99) u116 116),Z5988,(R (R Z2660 u99 99) u116 116),(R (R Z2660 u99 99) u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3839,Z6976,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1126,Z5026,Z1126,Z1126⟩,⟨(R u7 Z1997 7),Z5530,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2908,Z6172,Z2908,Z2908⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4182 u20 20) u84 84),(R Z7297 u80 80),(R u65 Z427 65)⟩,⟨Z1375,(R (R Z5113 u20 20) u84 84),Z1375,Z1375⟩,⟨(R Z2237 u99 99),Z5715,(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨(R u126 Z3197 126),Z6404,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z618,(R Z4510 u127 127),Z7591,Z618⟩,⟨(R (R Z1578 u15 15) u32 32),(R Z5221 u127 127),(R (R Z1578 u15 15) u32 32),(R (R Z1578 u15 15) u32 32)⟩,⟨Z2428,(R Z5815 u127 127),Z2428,Z2428⟩,⟨Z3458,Z6664,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3712,Z6888,(R u65 Z26 65)⟩,⟨(R (R Z940 u3 3) u20 20),(R (R Z4914 u20 20) u84 84),(R (R Z940 u3 3) u20 20),(R (R Z940 u3 3) u20 20)⟩,⟨(R u40 Z1837 40),Z5403,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R Z2688 u20 20),Z6030,(R Z2688 u20 20),(R Z2688 u20 20)⟩⟩,⟨⟨Z290,(R (R Z3903 u20 20) u84 84),(R Z7051 u116 116),Z290⟩,⟨(R Z1206 u32 32),(R Z5050 u127 127),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2083,Z5569,Z2083,Z2083⟩,⟨(R u121 Z2952 121),(R Z6236 u80 80),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z472,Z4243,Z7334,Z472⟩,⟨Z1398,(R (R (R Z5147 u20 20) u84 84) u127 127),Z1398,Z1398⟩,⟨(R Z2264 u12 12),Z5741,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u64 (R u62 Z3278 62) 64),Z6462,(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨Z652,Z4584,(R Z7641 u116 116),Z652⟩,⟨(R u1 Z1663 1),(R Z5276 u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u64 (R u40 Z2462 40) 64),(R Z5836 u127 127),(R u64 (R u40 Z2462 40) 64),(R u64 (R u40 Z2462 40) 64)⟩,⟨Z3530,Z6715,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3741,(R Z6915 u116 116),(R u1 Z42 1)⟩,⟨Z1044,Z4947,Z1044,Z1044⟩,⟨Z1899,Z5452,Z1899,Z1899⟩,⟨(R Z2821 u117 117),Z6068,(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨(R u71 Z320 71),Z4096,(R Z7081 u80 80),(R u71 Z320 71)⟩,⟨(R u121 Z1270 121),(R (R Z5071 u20 20) u84 84),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2136,(R Z5668 u117 117),Z2136,Z2136⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6296 u80 80),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R (R (R Z515 u3 3) u12 12) u15 15),Z4328,(R Z7413 u80 80),(R (R (R Z515 u3 3) u12 12) u15 15)⟩,⟨Z1458,(R (R Z5170 u20 20) u84 84),Z1458,Z1458⟩,⟨(R u76 Z2283 76),(R Z5767 u127 127),(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3353,Z6524,Z3353,Z3353⟩⟩,⟨⟨(R (R Z704 u80 80) u110 110),(R Z4635 u117 117),(R Z7741 u99 99),(R (R Z704 u80 80) u110 110)⟩,⟨Z1735,Z5301,Z1735,Z1735⟩,⟨(R u57 Z2522 57),(R Z5852 u127 127),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3572,(R Z6757 u99 99),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3793,(R (R Z6939 u80 80) u99 99),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5000,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1969,Z5483,Z1969,Z1969⟩,⟨Z2857,Z6118,Z2857,Z2857⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4148 u20 20) u84 84),Z7229,(R u7 Z342 7)⟩,⟨Z1336,(R (R Z5092 u20 20) u84 84),Z1336,Z1336⟩,⟨Z2194,Z5691,Z2194,Z2194⟩,⟨(R u121 Z3060 121),(R (R Z6344 u80 80) u116 116),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u76 Z581 76),Z4399,(R Z7539 u99 99),(R u76 Z581 76)⟩,⟨(R u126 Z1533 126),(R (R (R Z5188 u20 20) u84 84) u117 117),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R Z2342 u110 110),(R Z5788 u127 127),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3412,Z6600,Z3412,Z3412⟩⟩,⟨⟨(R u1 Z817 1),Z4668,Z7804,(R u1 Z817 1)⟩,⟨Z1759,Z5352,Z1759,Z1759⟩,⟨(R Z2607 u116 116),(R Z5872 u127 127),(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3609,(R Z6816 u116 116),Z3609,Z3609⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3675,(R (R Z6867 u99 99) u116 116),(R u1 Z14 1)⟩,⟨Z908,(R Z4730 u127 127),Z908,Z908⟩,⟨(R u40 Z1824 40),Z5388,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R (R Z2664 u99 99) u116 116),Z5996,(R (R Z2664 u99 99) u116 116),(R (R Z2664 u99 99) u116 116)⟩⟩,⟨⟨Z262,Z3858,Z7000,Z262⟩,⟨(R u7 Z1135 7),(R Z5035 u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2024 u99 99) u104 104),Z5548,(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,⟨(R (R (R Z2929 u104 104) u116 116) u128 128),Z6188,(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R (R Z2929 u104 104) u116 116) u128 128)⟩⟩,⟨⟨Z436,(R (R (R Z4187 u20 20) u84 84) u127 127),(R Z7303 u80 80),Z436⟩,⟨Z1381,(R (R Z5129 u20 20) u84 84),Z1381,Z1381⟩,⟨(R Z2241 u99 99),(R Z5724 u127 127),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R u126 Z3208 126),Z6416,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R Z625 u15 15),Z4528,Z7596,(R Z625 u15 15)⟩,⟨(R u96 Z1585 96),Z5247,(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨Z2438,(R Z5819 u117 117),Z2438,Z2438⟩,⟨Z3472,Z6690,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3718,Z6892,(R u65 Z30 65)⟩,⟨Z958,(R (R Z4919 u20 20) u84 84),Z958,Z958⟩,⟨(R (R (R Z1869 u99 99) u104 104) u116 116),(R Z5411 u127 127),(R (R (R Z1869 u99 99) u104 104) u116 116),(R (R (R Z1869 u99 99) u104 104) u116 116)⟩,⟨Z2738,Z6038,Z2738,Z2738⟩⟩,⟨⟨Z294,Z3967,Z7059,Z294⟩,⟨(R u96 Z1223 96),(R Z5055 u127 127),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u57 Z2100 57),(R Z5580 u127 127),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2956 121),Z6252,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u76 Z478 76),Z4267,Z7339,(R u76 Z478 76)⟩,⟨(R (R (R Z1420 u12 12) u20 20) u32 32),(R (R Z5152 u20 20) u84 84),(R (R (R Z1420 u12 12) u20 20) u32 32),(R (R (R Z1420 u12 12) u20 20) u32 32)⟩,⟨Z2271,(R Z5748 u117 117),Z2271,Z2271⟩,⟨Z3319,Z6472,Z3319,Z3319⟩⟩,⟨⟨Z663,Z4595,Z7666,Z663⟩,⟨(R u65 Z1694 65),Z5283,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u64 Z2473 64),Z5840,(R u64 Z2473 64),(R u64 Z2473 64)⟩,⟨Z3545,Z6721,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3754,Z6921,(R u65 Z63 65)⟩,⟨Z1054,Z4961,Z1054,Z1054⟩,⟨(R Z1921 u117 117),Z5459,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨Z2828,Z6088,Z2828,Z2828⟩⟩,⟨⟨(R u71 Z327 71),(R Z4119 u127 127),Z7097,(R u71 Z327 71)⟩,⟨(R u121 Z1277 121),(R (R Z5077 u20 20) u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2159 u46 46) u58 58),Z5673,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u57 Z3022 57),(R Z6308 u80 80),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u76 Z522 76),Z4344,(R Z7452 u80 80),(R u76 Z522 76)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R (R Z5174 u20 20) u84 84) u117 117),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u76 Z2287 76),Z5772,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3372,Z6540,Z3372,Z3372⟩⟩,⟨⟨(R u71 Z748 71),Z4644,(R Z7753 u99 99),(R u71 Z748 71)⟩,⟨Z1743,(R (R Z5309 u117 117) u127 127),Z1743,Z1743⟩,⟨(R u121 Z2542 121),(R (R Z5859 u117 117) u127 127),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3583,(R Z6772 u99 99),Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),Z3803,Z6947,(R (R Z164 u3 3) u20 20)⟩,⟨Z1108,Z5005,Z1108,Z1108⟩,⟨(R Z1975 u110 110),Z5492,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R (R Z2876 u87 87) u127 127),Z6128,(R (R Z2876 u87 87) u127 127),(R (R Z2876 u87 87) u127 127)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4156 u20 20) u84 84),(R Z7255 u116 116),(R u71 Z363 71)⟩,⟨Z1341,(R (R Z5096 u20 20) u84 84),Z1341,Z1341⟩,⟨Z2204,(R Z5697 u127 127),Z2204,Z2204⟩,⟨(R u64 Z3088 64),Z6360,(R u64 Z3088 64),(R u64 Z3088 64)⟩⟩,⟨⟨(R u76 Z588 76),Z4416,Z7545,(R u76 Z588 76)⟩,⟨(R u126 (R u96 Z1541 96) 126),(R (R (R Z5192 u20 20) u84 84) u127 127),(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,⟨Z2347,(R Z5792 u117 117),Z2347,Z2347⟩,⟨Z3422,(R Z6622 u116 116),Z3422,Z3422⟩⟩,⟨⟨(R u65 Z843 65),(R Z4679 u117 117),(R Z7827 u99 99),(R u65 Z843 65)⟩,⟨Z1763,(R Z5359 u117 117),Z1763,Z1763⟩,⟨(R Z2612 u116 116),Z5960,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3620,Z6829,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z3690,(R Z6879 u116 116),(R (R u1 Z18 1) u3 3)⟩,⟨(R Z912 u84 84),(R (R Z4905 u20 20) u84 84),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1828,Z5395,Z1828,Z1828⟩,⟨Z2669,(R Z6004 u99 99),Z2669,Z2669⟩⟩,⟨⟨Z269,Z3863,(R Z7014 u116 116),Z269⟩,⟨(R u7 Z1143 7),Z5039,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u40 Z2042 40),Z5552,(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨(R u57 Z2941 57),(R Z6208 u99 99),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z459,Z4200,(R Z7313 u99 99),Z459⟩,⟨Z1387,(R (R (R Z5134 u20 20) u84 84) u117 117),Z1387,Z1387⟩,⟨Z2245,Z5732,Z2245,Z2245⟩,⟨(R u64 Z3221 64),Z6434,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨Z635,Z4546,(R Z7612 u99 99),Z635⟩,⟨(R u96 Z1634 96),(R Z5257 u127 127),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R Z2450 u127 127),(R Z5827 u127 127),(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3498,Z6698,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3727,Z6897,(R u65 Z34 65)⟩,⟨(R (R Z968 u84 84) u87 87),Z4932,(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨Z1879,(R Z5416 u127 127),Z1879,Z1879⟩,⟨(R (R Z2744 u54 54) u61 61),Z6046,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z298,Z4064,Z7067,Z298⟩,⟨Z1235,(R (R Z5061 u20 20) u84 84),Z1235,Z1235⟩,⟨(R u121 Z2117 121),(R Z5585 u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2960 121),(R Z6268 u99 99),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u76 Z482 76),Z4278,Z7359,(R u76 Z482 76)⟩,⟨(R u96 (R u76 Z1426 76) 96),(R (R Z5157 u20 20) u84 84),(R u96 (R u76 Z1426 76) 96),(R u96 (R u76 Z1426 76) 96)⟩,⟨(R u76 Z2275 76),(R Z5752 u127 127),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3324,(R Z6488 u116 116),Z3324,Z3324⟩⟩,⟨⟨Z683,Z4610,(R Z7687 u116 116),Z683⟩,⟨(R Z1706 u99 99),Z5290,(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R (R (R (R Z2504 u80 80) u104 104) u110 110) u128 128),Z5844,(R (R (R (R Z2504 u80 80) u104 104) u110 110) u128 128),(R (R (R (R Z2504 u80 80) u104 104) u110 110) u128 128)⟩,⟨Z3550,Z6732,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3775,(R Z6925 u99 99),(R u65 Z67 65)⟩,⟨(R (R Z1075 u87 87) u117 117),Z4976,(R (R Z1075 u87 87) u117 117),(R (R Z1075 u87 87) u117 117)⟩,⟨(R u40 Z1925 40),Z5466,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨Z2834,Z6100,Z2834,Z2834⟩⟩,⟨⟨Z334,(R (R Z4128 u20 20) u84 84),(R (R Z7156 u99 99) u116 116),Z334⟩,⟨(R (R Z1310 u30 30) u58 58),(R (R Z5082 u20 20) u84 84),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2171,(R Z5679 u127 127),Z2171,Z2171⟩,⟨(R u57 Z3032 57),(R Z6318 u80 80),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u76 Z529 76),(R Z4368 u127 127),(R (R Z7484 u80 80) u116 116),(R u76 Z529 76)⟩,⟨Z1487,(R (R Z5178 u20 20) u84 84),Z1487,Z1487⟩,⟨Z2310,(R Z5779 u117 117),Z2310,Z2310⟩,⟨Z3378,Z6568,Z3378,Z3378⟩⟩,⟨⟨(R (R (R Z779 u12 12) u15 15) u32 32),Z4651,(R Z7766 u116 116),(R (R (R Z779 u12 12) u15 15) u32 32)⟩,⟨Z1750,Z5316,Z1750,Z1750⟩,⟨Z2563,(R Z5864 u117 117),Z2563,Z2563⟩,⟨Z3589,(R Z6782 u80 80),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3809,Z6956,(R u76 Z185 76)⟩,⟨Z1114,Z5010,Z1114,Z1114⟩,⟨(R u40 (R u7 Z1984 7) 40),Z5500,(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,⟨Z2885,(R Z6144 u99 99),Z2885,Z2885⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4167 u20 20) u84 84),(R Z7265 u99 99),(R u1 Z389 1)⟩,⟨Z1355,(R (R Z5100 u20 20) u84 84),Z1355,Z1355⟩,⟨Z2210,(R Z5701 u127 127),Z2210,Z2210⟩,⟨Z3107,(R Z6374 u99 99),Z3107,Z3107⟩⟩,⟨⟨(R (R u76 Z595 76) u80 80),Z4478,Z7568,(R (R u76 Z595 76) u80 80)⟩,⟨(R u126 Z1546 126),Z5201,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2407,Z5797,Z2407,Z2407⟩,⟨Z3428,(R Z6632 u99 99),Z3428,Z3428⟩⟩,⟨⟨(R u65 Z851 65),(R Z4707 u127 127),(R (R Z7832 u99 99) u116 116),(R u65 Z851 65)⟩,⟨Z1773,Z5366,Z1773,Z1773⟩,⟨Z2620,(R Z5970 u80 80),Z2620,Z2620⟩,⟨Z3641,Z6840,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3696,Z6884,(R u65 Z22 65)⟩,⟨(R Z916 u84 84),(R (R Z4910 u20 20) u84 84),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1833,(R Z5399 u117 117),Z1833,Z1833⟩,⟨Z2677,Z6020,Z2677,Z2677⟩⟩,⟨⟨Z284,Z3875,(R Z7021 u99 99),Z284⟩,⟨(R u7 Z1149 7),Z5045,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u40 Z2052 40),Z5561,(R u40 Z2052 40),(R u40 Z2052 40)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6226 u116 116),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R Z464 u12 12),Z4224,Z7329,(R Z464 u12 12)⟩,⟨Z1391,(R (R Z5138 u20 20) u84 84),Z1391,Z1391⟩,⟨Z2253,Z5736,Z2253,Z2253⟩,⟨(R u64 (R u62 Z3266 62) 64),Z6448,(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨Z647,Z4563,Z7622,Z647⟩,⟨(R (R u96 (R Z1656 u80 80) 96) u128 128),Z5266,(R (R u96 (R Z1656 u80 80) 96) u128 128),(R (R u96 (R Z1656 u80 80) 96) u128 128)⟩,⟨Z2454,(R Z5832 u117 117),Z2454,Z2454⟩,⟨Z3519,Z6708,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3735,Z6901,(R u1 Z38 1)⟩,⟨Z1027,Z4938,Z1027,Z1027⟩,⟨Z1894,Z5426,Z1894,Z1894⟩,⟨(R u126 Z2813 126),Z6056,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 Z316 7),Z4082,(R Z7073 u80 80),(R u7 Z316 7)⟩,⟨(R u57 Z1248 57),(R (R Z5066 u20 20) u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2125 121),Z5661,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2964 121),(R Z6286 u116 116),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z491,Z4304,(R Z7380 u99 99),Z491⟩,⟨(R u96 Z1433 96),(R (R (R Z5164 u20 20) u84 84) u127 127),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2279,(R Z5760 u127 127),Z2279,Z2279⟩,⟨Z3331,(R Z6508 u99 99),Z3331,Z3331⟩⟩,⟨⟨(R (R Z700 u80 80) u110 110),Z4623,(R Z7721 u116 116),(R (R Z700 u80 80) u110 110)⟩,⟨Z1724,Z5295,Z1724,Z1724⟩,⟨(R u57 Z2509 57),(R Z5848 u117 117),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3566,(R Z6741 u99 99),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3782,(R Z6934 u80 80),(R u65 Z71 65)⟩,⟨Z1082,Z4993,Z1082,Z1082⟩,⟨(R (R Z1949 u46 46) u54 54),Z5474,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2840,(R Z6110 u80 80),Z2840,Z2840⟩⟩,⟨⟨(R u40 (R u7 Z338 7) 40),(R (R Z4136 u20 20) u84 84),Z7185,(R u40 (R u7 Z338 7) 40)⟩,⟨Z1316,(R (R Z5086 u20 20) u84 84),Z1316,Z1316⟩,⟨Z2186,Z5687,Z2186,Z2186⟩,⟨(R u121 Z3047 121),(R Z6336 u80 80),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u76 Z574 76),Z4387,Z7506,(R u76 Z574 76)⟩,⟨Z1497,(R (R Z5184 u20 20) u84 84),Z1497,Z1497⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5784 u117 117),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3385,Z6588,Z3385,Z3385⟩⟩,⟨⟨(R (R (R Z783 u12 12) u15 15) u32 32),Z4663,Z7795,(R (R (R Z783 u12 12) u15 15) u32 32)⟩,⟨Z1755,Z5325,Z1755,Z1755⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z5868 u127 127),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3595,(R Z6790 u80 80),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3830,(R Z6969 u116 116),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1121,Z5019,Z1121,Z1121⟩,⟨(R u7 Z1992 7),(R (R Z5505 u117 117) u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u64 (R u40 Z2895 40) 64),Z6160,(R u64 (R u40 Z2895 40) 64),(R u64 (R u40 Z2895 40) 64)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4172 u20 20) u84 84),(R Z7288 u116 116),(R u65 Z418 65)⟩,⟨Z1364,(R (R Z5107 u20 20) u84 84),Z1364,Z1364⟩,⟨Z2222,Z5705,Z2222,Z2222⟩,⟨(R Z3121 u116 116),Z6390,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨Z599,(R Z4499 u117 117),Z7578,Z599⟩,⟨Z1568,(R Z5207 u127 127),Z1568,Z1568⟩,⟨(R Z2423 u15 15),(R Z5801 u127 127),(R Z2423 u15 15),(R Z2423 u15 15)⟩,⟨Z3445,(R (R Z6646 u99 99) u116 116),Z3445,Z3445⟩⟩,⟨⟨Z859,(R Z4716 u117 117),(R Z7849 u116 116),Z859⟩,⟨(R Z1790 u3 3),Z5371,(R Z1790 u3 3),(R Z1790 u3 3)⟩,⟨Z2635,Z5978,Z2635,Z2635⟩,⟨Z3647,Z6847,Z3647,Z3647⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3670,(R Z6863 u99 99),(R u1 Z7 1)⟩,⟨Z897,(R Z4726 u127 127),Z897,Z897⟩,⟨Z1821,Z5380,Z1821,Z1821⟩,⟨(R Z2661 u116 116),Z5990,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3840,(R Z6980 u116 116),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1127,Z5027,Z1127,Z1127⟩,⟨(R u71 Z2018 71),Z5537,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R (R Z2925 u104 104) u116 116) u128 128),(R Z6176 u80 80),(R (R (R Z2925 u104 104) u116 116) u128 128),(R (R (R Z2925 u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4183 u20 20) u84 84),(R Z7298 u80 80),(R u65 Z428 65)⟩,⟨Z1376,(R (R (R Z5114 u20 20) u84 84) u127 127),Z1376,Z1376⟩,⟨Z2238,(R Z5716 u127 127),Z2238,Z2238⟩,⟨(R u126 Z3199 126),Z6408,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R Z620 u15 15),(R Z4511 u127 127),Z7593,(R Z620 u15 15)⟩,⟨(R Z1579 u15 15),Z5227,(R Z1579 u15 15),(R Z1579 u15 15)⟩,⟨Z2429,(R Z5816 u127 127),Z2429,Z2429⟩,⟨Z3469,(R Z6666 u116 116),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3713,Z6889,(R u65 Z27 65)⟩,⟨(R (R Z941 u3 3) u20 20),(R (R Z4915 u20 20) u84 84),(R (R Z941 u3 3) u20 20),(R (R Z941 u3 3) u20 20)⟩,⟨Z1859,Z5406,Z1859,Z1859⟩,⟨(R Z2689 u20 20),Z6032,(R Z2689 u20 20),(R Z2689 u20 20)⟩⟩,⟨⟨Z291,Z3931,Z7055,Z291⟩,⟨(R (R Z1207 u20 20) u32 32),(R Z5052 u117 117),(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨(R u57 Z2086 57),(R Z5571 u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2953 121),Z6240,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z473,Z4248,Z7335,Z473⟩,⟨(R (R (R Z1415 u12 12) u20 20) u32 32),(R (R Z5148 u20 20) u84 84),(R (R (R Z1415 u12 12) u20 20) u32 32),(R (R (R Z1415 u12 12) u20 20) u32 32)⟩,⟨(R Z2267 u12 12),(R Z5742 u127 127),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨(R u64 (R Z3289 u32 32) 64),Z6464,(R u64 (R Z3289 u32 32) 64),(R u64 (R Z3289 u32 32) 64)⟩⟩,⟨⟨Z653,(R Z4587 u127 127),Z7643,Z653⟩,⟨(R u1 Z1666 1),Z5277,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u40 Z2463 40),(R Z5837 u127 127),(R u40 Z2463 40),(R u40 Z2463 40)⟩,⟨Z3531,(R Z6716 u80 80),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3750,Z6918,(R u1 Z44 1)⟩,⟨Z1046,Z4950,Z1046,Z1046⟩,⟨Z1902,(R Z5453 u127 127),Z1902,Z1902⟩,⟨Z2825,(R Z6074 u99 99),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z322 71),(R Z4108 u117 117),Z7087,(R u71 Z322 71)⟩,⟨(R u121 Z1271 121),(R (R (R Z5072 u20 20) u84 84) u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2138,Z5669,Z2138,Z2138⟩,⟨(R u57 Z3019 57),(R Z6298 u80 80),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R (R Z517 u3 3) u12 12),Z4336,(R (R Z7421 u80 80) u116 116),(R (R Z517 u3 3) u12 12)⟩,⟨Z1461,(R (R (R Z5171 u20 20) u84 84) u127 127),Z1461,Z1461⟩,⟨(R u76 Z2284 76),Z5768,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3355,(R Z6526 u116 116),Z3355,Z3355⟩⟩,⟨⟨(R u71 Z742 71),(R Z4636 u117 117),(R Z7746 u116 116),(R u71 Z742 71)⟩,⟨Z1738,(R Z5302 u127 127),Z1738,Z1738⟩,⟨(R u57 Z2525 57),(R Z5853 u117 117),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3574,(R Z6762 u116 116),Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z141,Z3799,(R Z6942 u80 80),Z141⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5001 u127 127),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R (R Z1971 u104 104) u110 110),(R Z5487 u127 127),(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨(R (R (R Z2873 u87 87) u117 117) u127 127),Z6120,(R (R (R Z2873 u87 87) u117 117) u127 127),(R (R (R Z2873 u87 87) u117 117) u127 127)⟩⟩,⟨⟨(R u40 (R u7 Z343 7) 40),(R (R Z4150 u20 20) u84 84),(R Z7236 u116 116),(R u40 (R u7 Z343 7) 40)⟩,⟨Z1337,(R (R Z5093 u20 20) u84 84),Z1337,Z1337⟩,⟨Z2196,(R Z5692 u127 127),Z2196,Z2196⟩,⟨(R Z3069 u127 127),(R Z6348 u80 80),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u76 Z582 76),Z4404,Z7540,(R u76 Z582 76)⟩,⟨(R u126 Z1535 126),(R (R (R (R Z5189 u20 20) u84 84) u117 117) u127 127),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2344 u110 110),Z5789,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3413,(R Z6602 u99 99),Z3413,Z3413⟩⟩,⟨⟨(R u1 Z823 1),(R Z4670 u127 127),(R Z7813 u116 116),(R u1 Z823 1)⟩,⟨Z1760,Z5353,Z1760,Z1760⟩,⟨(R Z2608 u116 116),Z5954,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3610,Z6818,Z3610,Z3610⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3677,(R Z6868 u99 99),(R u1 Z15 1)⟩,⟨Z909,(R Z4731 u127 127),Z909,Z909⟩,⟨(R u40 Z1825 40),(R Z5389 u127 127),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R Z2665 u99 99),Z5998,(R Z2665 u99 99),(R Z2665 u99 99)⟩⟩,⟨⟨Z265,Z3859,(R Z7009 u99 99),Z265⟩,⟨(R u7 Z1137 7),Z5036,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u40 Z2035 40),Z5549,(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨(R (R (R Z2930 u104 104) u116 116) u128 128),Z6192,(R (R (R Z2930 u104 104) u116 116) u128 128),(R (R (R Z2930 u104 104) u116 116) u128 128)⟩⟩,⟨⟨Z440,(R (R (R Z4188 u20 20) u84 84) u127 127),(R (R Z7305 u80 80) u116 116),Z440⟩,⟨Z1384,(R (R Z5131 u20 20) u84 84),Z1384,Z1384⟩,⟨Z2242,Z5725,Z2242,Z2242⟩,⟨(R (R u126 (R Z3210 u110 110) 126) u128 128),Z6418,(R (R u126 (R Z3210 u110 110) 126) u128 128),(R (R u126 (R Z3210 u110 110) 126) u128 128)⟩⟩,⟨⟨Z628,(R Z4539 u117 117),Z7602,Z628⟩,⟨Z1591,Z5252,Z1591,Z1591⟩,⟨Z2440,Z5820,Z2440,Z2440⟩,⟨Z3473,Z6692,Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3719,Z6893,(R u65 Z31 65)⟩,⟨(R (R Z964 u84 84) u87 87),(R (R (R Z4920 u20 20) u84 84) u127 127),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨(R (R Z1870 u104 104) u116 116),(R Z5413 u117 117),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6040,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z295,(R (R Z4052 u20 20) u84 84),Z7060,Z295⟩,⟨Z1224,(R Z5056 u127 127),Z1224,Z1224⟩,⟨(R u57 Z2102 57),(R Z5582 u117 117),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2957 121),Z6256,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u76 Z479 76),Z4272,Z7340,(R u76 Z479 76)⟩,⟨(R u96 Z1421 96),(R (R Z5154 u20 20) u84 84),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R u76 Z2272 76),(R (R Z5749 u117 117) u127 127),(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3320,Z6478,Z3320,Z3320⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4596,(R (R Z7671 u99 99) u116 116),(R (R Z675 u30 30) u46 46)⟩,⟨(R u65 Z1695 65),(R Z5284 u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u64 (R u40 Z2474 40) 64),Z5841,(R u64 (R u40 Z2474 40) 64),(R u64 (R u40 Z2474 40) 64)⟩,⟨Z3546,(R Z6724 u99 99),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3756,Z6922,(R u65 Z64 65)⟩,⟨(R (R Z1072 u87 87) u117 117),Z4963,(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨(R Z1922 u117 117),(R Z5460 u117 117),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z2830,Z6090,Z2830,Z2830⟩⟩,⟨⟨(R u71 Z329 71),(R Z4120 u127 127),(R Z7130 u99 99),(R u71 Z329 71)⟩,⟨(R u121 Z1279 121),(R (R Z5079 u20 20) u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5676 u117 117),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u57 Z3029 57),(R Z6312 u80 80),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u76 Z523 76),(R Z4356 u117 117),(R (R Z7466 u80 80) u116 116),(R u76 Z523 76)⟩,⟨Z1475,(R (R Z5175 u20 20) u84 84),Z1475,Z1475⟩,⟨(R u76 Z2288 76),(R Z5773 u127 127),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3373,Z6556,Z3373,Z3373⟩⟩,⟨⟨(R u71 Z749 71),(R Z4646 u127 127),(R Z7757 u116 116),(R u71 Z749 71)⟩,⟨Z1744,Z5310,Z1744,Z1744⟩,⟨(R u121 Z2547 121),Z5860,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3585,Z6773,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R (R (R Z165 u3 3) u12 12) u20 20),Z3805,Z6951,(R (R (R Z165 u3 3) u12 12) u20 20)⟩,⟨Z1110,Z5006,Z1110,Z1110⟩,⟨(R (R Z1976 u104 104) u110 110),(R Z5493 u127 127),(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),Z6134,(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4160 u20 20) u84 84),Z7262,(R u71 Z366 71)⟩,⟨Z1346,(R (R Z5097 u20 20) u84 84),Z1346,Z1346⟩,⟨Z2206,(R Z5698 u117 117),Z2206,Z2206⟩,⟨(R u64 Z3089 64),Z6364,(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩,⟨⟨(R u76 Z592 76),(R Z4419 u127 127),(R (R Z7550 u99 99) u116 116),(R u76 Z592 76)⟩,⟨(R u126 (R u96 Z1542 96) 126),Z5196,(R u126 (R u96 Z1542 96) 126),(R u126 (R u96 Z1542 96) 126)⟩,⟨Z2401,Z5794,Z2401,Z2401⟩,⟨Z3424,(R Z6624 u116 116),Z3424,Z3424⟩⟩,⟨⟨(R u65 Z845 65),Z4683,(R (R Z7828 u99 99) u116 116),(R u65 Z845 65)⟩,⟨Z1764,Z5361,Z1764,Z1764⟩,⟨Z2613,Z5962,Z2613,Z2613⟩,⟨Z3632,(R Z6832 u99 99),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3691,Z6880,(R u65 Z19 65)⟩,⟨(R Z913 u84 84),(R (R Z4906 u20 20) u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u40 Z1829 40),(R Z5396 u127 127),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨Z2671,Z6008,Z2671,Z2671⟩⟩,⟨⟨Z270,Z3864,Z7015,Z270⟩,⟨(R u7 Z1145 7),Z5040,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u40 Z2044 40),(R Z5555 u117 117),(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨(R u57 Z2945 57),Z6212,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z460,Z4208,Z7320,Z460⟩,⟨Z1388,(R (R Z5135 u20 20) u84 84),Z1388,Z1388⟩,⟨Z2247,Z5733,Z2247,Z2247⟩,⟨Z3231,Z6436,Z3231,Z3231⟩⟩,⟨⟨Z641,Z4548,(R Z7615 u99 99),Z641⟩,⟨(R u96 Z1637 96),Z5261,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R Z2451 u127 127),(R Z5828 u117 117),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3501,Z6700,Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z35,Z3729,Z6898,Z35⟩,⟨(R Z969 u87 87),Z4935,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1885,(R Z5417 u127 127),Z1885,Z1885⟩,⟨(R Z2745 u61 61),Z6048,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u7 Z305 7),Z4068,(R Z7069 u80 80),(R u7 Z305 7)⟩,⟨(R u57 Z1239 57),(R (R Z5063 u20 20) u84 84),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2119 121),(R Z5586 u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2961 121),Z6272,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z483,Z4279,(R Z7360 u116 116),Z483⟩,⟨(R u96 Z1427 96),(R (R Z5158 u20 20) u84 84),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2276,Z5754,Z2276,Z2276⟩,⟨Z3326,Z6492,Z3326,Z3326⟩⟩,⟨⟨Z684,Z4614,(R Z7705 u99 99),Z684⟩,⟨Z1712,(R Z5291 u127 127),Z1712,Z1712⟩,⟨(R (R (R Z2505 u80 80) u104 104) u128 128),Z5845,(R (R (R Z2505 u80 80) u104 104) u128 128),(R (R (R Z2505 u80 80) u104 104) u128 128)⟩,⟨Z3551,(R Z6733 u80 80),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3776,Z6928,(R u65 Z68 65)⟩,⟨Z1076,Z4977,Z1076,Z1076⟩,⟨(R u40 Z1928 40),Z5471,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨Z2836,Z6104,Z2836,Z2836⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4130 u20 20) u84 84),(R Z7168 u116 116),(R u7 Z335 7)⟩,⟨(R (R Z1311 u30 30) u58 58),(R (R Z5083 u20 20) u84 84),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2177,(R Z5683 u117 117),Z2177,Z2177⟩,⟨(R u57 Z3033 57),(R (R Z6324 u80 80) u99 99),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z531,Z4375,(R (R Z7488 u80 80) u116 116),Z531⟩,⟨Z1490,(R (R Z5180 u20 20) u84 84),Z1490,Z1490⟩,⟨(R (R Z2316 u46 46) u61 61),Z5780,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3380,Z6572,Z3380,Z3380⟩⟩,⟨⟨(R (R Z780 u12 12) u15 15),Z4654,Z7767,(R (R Z780 u12 12) u15 15)⟩,⟨Z1751,Z5320,Z1751,Z1751⟩,⟨Z2576,(R (R Z5865 u117 117) u127 127),Z2576,Z2576⟩,⟨Z3591,(R Z6783 u80 80),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3818,(R Z6957 u116 116),(R Z190 u84 84)⟩,⟨Z1115,(R Z5011 u127 127),Z1115,Z1115⟩,⟨(R u40 (R u7 Z1986 7) 40),(R Z5502 u127 127),(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,⟨(R u64 (R u40 Z2886 40) 64),Z6148,(R u64 (R u40 Z2886 40) 64),(R u64 (R u40 Z2886 40) 64)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4168 u20 20) u84 84),(R Z7275 u99 99),(R u1 Z392 1)⟩,⟨Z1358,(R (R (R Z5101 u20 20) u84 84) u127 127),Z1358,Z1358⟩,⟨Z2213,(R Z5702 u117 117),Z2213,Z2213⟩,⟨(R (R Z3118 u116 116) u128 128),(R Z6376 u99 99),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R u76 Z596 76),Z4484,Z7569,(R u76 Z596 76)⟩,⟨Z1553,Z5202,Z1553,Z1553⟩,⟨Z2412,(R Z5798 u117 117),Z2412,Z2412⟩,⟨Z3430,(R Z6638 u99 99),Z3430,Z3430⟩⟩,⟨⟨(R u65 Z853 65),(R Z4711 u117 117),(R Z7838 u116 116),(R u65 Z853 65)⟩,⟨(R Z1787 u3 3),Z5367,(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨Z2623,(R Z5972 u80 80),Z2623,Z2623⟩,⟨Z3642,(R Z6841 u99 99),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3707,Z6885,(R u65 Z23 65)⟩,⟨Z917,(R (R Z4911 u20 20) u84 84),Z917,Z917⟩,⟨Z1834,Z5400,Z1834,Z1834⟩,⟨Z2678,(R Z6022 u116 116),Z2678,Z2678⟩⟩,⟨⟨Z287,Z3881,(R Z7032 u116 116),Z287⟩,⟨Z1182,(R Z5046 u127 127),Z1182,Z1182⟩,⟨(R u40 Z2053 40),(R Z5562 u117 117),(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨(R u121 Z2949 121),(R Z6228 u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u76 Z467 76),Z4236,(R Z7330 u116 116),(R u76 Z467 76)⟩,⟨Z1392,(R (R Z5141 u20 20) u84 84),Z1392,Z1392⟩,⟨Z2254,(R Z5737 u127 127),Z2254,Z2254⟩,⟨(R u64 (R u62 Z3267 62) 64),Z6452,(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨Z649,(R Z4575 u117 117),(R Z7628 u116 116),Z649⟩,⟨(R (R u96 (R Z1657 u80 80) 96) u128 128),(R Z5267 u127 127),(R (R u96 (R Z1657 u80 80) 96) u128 128),(R (R u96 (R Z1657 u80 80) 96) u128 128)⟩,⟨(R u40 Z2459 40),(R Z5833 u117 117),(R u40 Z2459 40),(R u40 Z2459 40)⟩,⟨Z3521,(R Z6712 u116 116),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3737,(R Z6902 u80 80),(R u1 Z39 1)⟩,⟨Z1032,Z4941,Z1032,Z1032⟩,⟨Z1895,(R Z5427 u117 117),Z1895,Z1895⟩,⟨(R u126 Z2815 126),Z6060,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R (R u7 (R Z317 u3 3) 7) u15 15),Z4086,(R Z7074 u80 80),(R (R u7 (R Z317 u3 3) 7) u15 15)⟩,⟨(R u57 Z1250 57),(R (R Z5068 u20 20) u84 84),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u121 Z2126 121),(R Z5662 u127 127),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6288 u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z493,Z4308,(R (R Z7381 u99 99) u116 116),Z493⟩,⟨(R u76 Z1436 76),(R (R Z5165 u20 20) u84 84),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨Z2280,Z5761,Z2280,Z2280⟩,⟨Z3341,Z6512,Z3341,Z3341⟩⟩,⟨⟨(R (R Z701 u80 80) u110 110),Z4624,(R Z7728 u116 116),(R (R Z701 u80 80) u110 110)⟩,⟨Z1726,Z5296,Z1726,Z1726⟩,⟨(R u57 Z2512 57),(R (R Z5849 u117 117) u127 127),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3568,(R Z6746 u116 116),Z3568,Z3568⟩⟩⟩,⟨⟨⟨Z87,Z3783,(R Z6936 u80 80),Z87⟩,⟨Z1088,Z4995,Z1088,Z1088⟩,⟨Z1956,Z5479,Z1956,Z1956⟩,⟨Z2842,(R Z6112 u80 80),Z2842,Z2842⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4142 u20 20) u84 84),(R Z7186 u116 116),(R u7 Z339 7)⟩,⟨Z1322,(R (R (R Z5087 u20 20) u84 84) u127 127),Z1322,Z1322⟩,⟨(R Z2187 u110 110),Z5688,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u121 Z3048 121),(R Z6338 u80 80),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u76 Z575 76),Z4392,Z7509,(R u76 Z575 76)⟩,⟨Z1498,(R (R Z5185 u20 20) u84 84),Z1498,Z1498⟩,⟨Z2332,(R (R Z5785 u117 117) u127 127),Z2332,Z2332⟩,⟨Z3386,Z6590,Z3386,Z3386⟩⟩,⟨⟨(R (R Z784 u12 12) u32 32),Z4664,(R Z7799 u99 99),(R (R Z784 u12 12) u32 32)⟩,⟨Z1756,(R Z5326 u127 127),Z1756,Z1756⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z5869 u117 117),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3596,(R (R Z6791 u80 80) u116 116),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3833,Z6970,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1123,(R Z5020 u127 127),Z1123,Z1123⟩,⟨(R u7 Z1993 7),Z5506,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u64 Z2896 64),(R Z6162 u116 116),(R u64 Z2896 64),(R u64 Z2896 64)⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4176 u20 20) u84 84) u117 117),(R Z7292 u116 116),(R u65 Z421 65)⟩,⟨Z1369,(R (R Z5108 u20 20) u84 84),Z1369,Z1369⟩,⟨Z2228,(R Z5706 u127 127),Z2228,Z2228⟩,⟨(R (R Z3123 u116 116) u128 128),Z6392,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨Z605,(R Z4500 u117 117),Z7588,Z605⟩,⟨(R (R Z1574 u15 15) u32 32),Z5214,(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨(R Z2425 u15 15),(R Z5806 u127 127),(R Z2425 u15 15),(R Z2425 u15 15)⟩,⟨Z3446,(R (R Z6648 u99 99) u116 116),Z3446,Z3446⟩⟩,⟨⟨Z864,(R (R Z4720 u117 117) u127 127),(R Z7852 u116 116),Z864⟩,⟨(R Z1791 u3 3),(R Z5372 u127 127),(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨Z2637,Z5980,Z2637,Z2637⟩,⟨Z3649,(R Z6849 u99 99),Z3649,Z3649⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42000 ok42000)
