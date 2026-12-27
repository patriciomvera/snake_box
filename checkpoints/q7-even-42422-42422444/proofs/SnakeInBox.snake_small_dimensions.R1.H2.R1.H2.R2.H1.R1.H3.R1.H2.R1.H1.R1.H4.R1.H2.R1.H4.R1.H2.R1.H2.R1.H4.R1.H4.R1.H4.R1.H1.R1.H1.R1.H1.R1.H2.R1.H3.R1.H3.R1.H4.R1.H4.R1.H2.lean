import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H4_R1_H4_R1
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
private def s27204 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 100064618266635) (lf 90117) (lf 90117)) (node (lf 7046750245) (lf 9371972904725949218860) (lf 7046750245) (lf 7046750245)) (node (lf 936859236700815496) (lf 720650714149552136) (lf 936859236700815496) (lf 936859236700815496)) (lf 66527500755017)) (node (node (lf 1663115) (lf 136348770959412) (lf 1663115) (lf 1663115)) (node (lf 16040452267) (lf 9150485880549023481910) (lf 16040452267) (lf 16040452267)) (node (lf 53331750395921) (lf 7231817308207136849932) (lf 53331750395921) (lf 53331750395921)) (lf 1108019663920054450)) (node (node (lf 434195) (lf 1026940571136852058) (lf 434195) (lf 434195)) (node (lf 105016045559963) (lf 9150611991234194735176) (lf 105016045559963) (lf 105016045559963)) (node (lf 15101141145) (lf 7231844337501482516506) (lf 15101141145) (lf 15101141145)) (lf 3227913)) (node (node (lf 10805829787) (lf 8043699234030272217112) (lf 10805829787) (lf 10805829787)) (node (lf 55530236715075) (lf 134700912672800) (lf 55530236715075) (lf 55530236715075)) (node (lf 9371954918371161129118) (lf 855774096133701668) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3490125))) (node (node (node (lf 1204363) (lf 954846692946640920) (lf 1204363) (lf 1204363)) (node (lf 11745468587) (lf 1008908577555300404) (lf 11745468587) (lf 11745468587)) (node (lf 1679437) (lf 7674593206973476683784) (lf 1679437) (lf 1679437)) (lf 7315693613)) (node (node (lf 385041) (lf 900822189384204346) (lf 385041) (lf 385041)) (node (lf 3557187619) (lf 9150566945342316298294) (lf 3557187619) (lf 3557187619)) (node (lf 14027432081) (lf 7231871351402665394188) (lf 14027432081) (lf 14027432081)) (lf 17114800375)) (node (node (lf 100615985488019) (lf 1117019159478976523) (lf 100615985488019) (lf 100615985488019)) (node (lf 69823216705583) (lf 8486529206778466173004) (lf 69823216705583) (lf 69823216705583)) (node (lf 120410684874907) (lf 765696606027989018) (lf 120410684874907) (lf 120410684874907)) (lf 3326231)) (node (node (lf 10805829785) (lf 9372062965723380514840) (lf 10805829785) (lf 10805829785)) (node (lf 112713432342661) (lf 134703329247300) (lf 112713432342661) (lf 112713432342661)) (node (lf 15101206689) (lf 1071957877524906022) (lf 15101206689) (lf 15101206689)) (lf 3244383))) (node (node (node (lf 11074084997) (lf 837764098019508268) (lf 11074084997) (lf 11074084997)) (node (lf 11068532857727317475340) (lf 1026932871938015284) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 121509793849485) (lf 936849886690279432) (lf 121509793849485) (lf 121509793849485)) (lf 17114718439)) (node (node (lf 1695903) (lf 918844284206678088) (lf 1695903) (lf 1695903)) (node (lf 11437512784544503578662) (lf 9150503897146556252218) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14698569875) (lf 855760901994168332) (lf 14698569875) (lf 14698569875)) (lf 136905708437688)) (node (node (lf 10805780617) (lf 900803493190074392) (lf 10805780617) (lf 10805780617)) (node (lf 140200551833759) (lf 9150621005030519259220) (lf 140200551833759) (lf 140200551833759)) (node (lf 761933) (lf 6494001599448057430048) (lf 761933) (lf 761933)) (lf 3211569)) (node (node (lf 15235080355) (lf 8043600165833586163756) (lf 15235080355) (lf 15235080355)) (node (lf 12027736546106405347334) (lf 828739306377019400) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 107598678076773038304280644) (lf 104465953521726) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3195245))) (node (node (node (lf 4899086345) (lf 102263909990452) (lf 4899086345) (lf 4899086345)) (node (lf 3288719403) (lf 1117015860944044084) (lf 3288719403) (lf 3288719403)) (node (lf 6375989319) (lf 909801898499457032) (lf 6375989319) (lf 6375989319)) (lf 1007699)) (node (node (lf 11879456909) (lf 1026932874555457612) (lf 11879456909) (lf 11879456909)) (node (lf 9076653869361651925142) (lf 8265060189303468556360) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1843413) (lf 720658410730946582) (lf 1843413) (lf 1843413)) (lf 140203773386943)) (node (node (lf 270363) (lf 7822257240352062128152) (lf 270363) (lf 270363)) (node (lf 103366442483872) (lf 1103478674856214536) (lf 103366442483872) (lf 103366442483872)) (node (lf 12913288357932668928030) (lf 6494001601647080685604) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3309887)) (node (node (lf 1026915284114751620) (lf 8043699245025388494892) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57729796874309) (lf 828747002958528520) (lf 57729796874309) (lf 57729796874309)) (node (lf 108203214782563847118798886) (lf 1071964470836527172) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3187075)))) (node (node (node (node (lf 548875) (lf 136348770959367) (lf 548875) (lf 548875)) (node (lf 3288637449) (lf 918834384642424884) (lf 3288637449) (lf 3288637449)) (node (lf 99739700883462732043010058) (lf 828752500516749320) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 8121032805)) (node (node (lf 5167751181) (lf 900819990360948790) (lf 5167751181) (lf 5167751181)) (node (lf 1450033) (lf 8265060179407863906358) (lf 1450033) (lf 1450033)) (node (lf 12396644407632502292496) (lf 828750301761896460) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 958549)) (node (node (lf 5704687641) (lf 1144034161448697946) (lf 5704687641) (lf 5704687641)) (node (lf 105015911211163) (lf 9372062992111659581512) (lf 105015911211163) (lf 105015911211163)) (node (lf 52232909840411) (lf 6493992588950267789338) (lf 52232909840411) (lf 52232909840411)) (lf 3326221)) (node (node (lf 10671579287) (lf 8265096191712208519192) (lf 10671579287) (lf 10671579287)) (node (lf 55531042054213) (lf 134701181108260) (lf 55531042054213) (lf 55531042054213)) (node (lf 1585320401457348640) (lf 6494019617145101828134) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3342673))) (node (node (node (lf 1597587) (lf 1008889888475185176) (lf 1597587) (lf 1597587)) (node (lf 12550791339) (lf 1144016568389681204) (lf 12550791339) (lf 12550791339)) (node (lf 42336231399437) (lf 7453250292487068925960) (lf 42336231399437) (lf 42336231399437)) (lf 69826438291535)) (node (node (lf 81605370723245044590002182) (lf 954865384912748602) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3959840787) (lf 9371972910223507357750) (lf 3959840787) (lf 3959840787)) (node (lf 8265082710607389065360) (lf 7305676342096147333132) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 17114783975)) (node (node (lf 6715326495144419672198) (lf 1144050653250650123) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12819325111) (lf 9372062994310682837068) (lf 12819325111) (lf 12819325111)) (node (lf 990912328639266970) (lf 999900282681540634) (lf 990912328639266970) (lf 990912328639266970)) (lf 3522845)) (node (node (lf 15100813457) (lf 918828887084269612) (lf 15100813457) (lf 15100813457)) (node (lf 117111747289221) (lf 1103490773510832196) (lf 117111747289221) (lf 117111747289221)) (node (lf 15504023779) (lf 936839988938145830) (lf 15504023779) (lf 15504023779)) (lf 3375457))) (node (node (node (lf 13221798021) (lf 954857688331354156) (lf 13221798021) (lf 13221798021)) (node (lf 103915460059301) (lf 981901273039798324) (lf 103915460059301) (lf 103915460059301)) (node (lf 121509793800333) (lf 7674701293364533772296) (lf 121509793800333) (lf 121509793800333)) (lf 16040730801)) (node (node (lf 1140957193) (lf 1026930675263766600) (lf 1140957193) (lf 1140957193)) (node (lf 101717107957927) (lf 8412670162993851039802) (lf 101717107957927) (lf 101717107957927)) (node (lf 14832804037) (lf 7674737324360576057356) (lf 14832804037) (lf 14832804037)) (lf 1007725)) (node (node (lf 1269787) (lf 1008889885857579032) (lf 1269787) (lf 1269787)) (node (lf 12819341473) (lf 9150593986731289870426) (lf 12819341473) (lf 12819341473)) (node (lf 15101305045) (lf 747685506053357600) (lf 15101305045) (lf 15101305045)) (lf 3473717)) (node (node (lf 3557072931) (lf 7527109346167288709164) (lf 3557072931) (lf 3557072931)) (node (lf 15503794375) (lf 7674476113383164837896) (lf 15503794375) (lf 15503794375)) (node (lf 107598678076773038304034852) (lf 107764488405060) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3342703))) (node (node (node (lf 7379382255801213173892) (lf 116553870114827) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 3154468903) (lf 1144039658134208564) (lf 3154468903) (lf 3154468903)) (node (lf 14027448519) (lf 6051207673089068548108) (lf 14027448519) (lf 14027448519)) (lf 679987)) (node (node (lf 14026940553) (lf 981901276328181844) (lf 14026940553) (lf 14026940553)) (node (lf 12416639129) (lf 8043735289215570313288) (lf 12416639129) (lf 12416639129)) (node (lf 1843401) (lf 936849887629803542) (lf 1843401) (lf 1843401)) (lf 140203706269886)) (node (node (lf 1279072873855795212) (lf 8486340027006813945880) (lf 1279072873855795212) (lf 1279072873855795212)) (node (lf 5570617411) (lf 1103490769484300296) (lf 5570617411) (lf 5570617411)) (node (lf 123710025195679) (lf 6494019616045590200356) (lf 123710025195679) (lf 123710025195679)) (lf 3162439)) (node (node (lf 3691307043) (lf 8043735273822407524396) (lf 3691307043) (lf 3691307043)) (node (lf 12101532530700077023240) (lf 7674539163777948139528) (lf 12101532530700077023240) (lf 12101532530700077023240)) (lf 127008828350631) (lf 3416479)))) (node (node (node (node (lf 1106053) (lf 83572212269080) (lf 1106053) (lf 1106053)) (node (lf 1333122667527847972) (lf 1026920777309929524) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 120410416455883) (lf 738665112659066888) (lf 120410416455883) (lf 120410416455883)) (lf 16040878251)) (node (node (lf 112711552868493) (lf 981884783653765174) (lf 112711552868493) (lf 112711552868493)) (node (lf 1450159) (lf 9371864823832450269238) (lf 1450159) (lf 1450159)) (node (lf 14027448525) (lf 7453205258689818394636) (lf 14027448525) (lf 14027448525)) (lf 2007253)) (node (node (lf 84022336846697872777953286) (lf 1035953267681312868) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 855787295844155546) (lf 9150539935839179931724) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 104576584816600607743361050) (lf 738675008263716890) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3260687)) (node (node (lf 14966579351) (lf 8412697165899917639704) (lf 14966579351) (lf 14966579351)) (node (lf 97926681079912863791333380) (lf 134701315325990) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 123710025212113) (lf 792724800862027814) (lf 123710025212113) (lf 123710025212113)) (lf 3490133))) (node (node (node (lf 73733) (lf 1035911484024225803) (lf 73733) (lf 73733)) (node (lf 26941055131685) (lf 1008916274136809524) (lf 26941055131685) (lf 26941055131685)) (node (lf 100344827939109294114947084) (lf 7231916385199915925512) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 2089199)) (node (node (lf 1433745) (lf 1026922976333217803) (lf 1433745) (lf 1433745)) (node (lf 12550824099) (lf 8043681238323460374586) (lf 12550824099) (lf 12550824099)) (node (lf 1745107) (lf 792710507210866700) (lf 1745107) (lf 1745107)) (lf 16577781943)) (node (node (lf 18143619768329) (lf 7379472332187444281368) (lf 18143619768329) (lf 18143619768329)) (node (lf 12819292335) (lf 9371927890719907987540) (lf 12819292335) (lf 12819292335)) (node (lf 6241869909) (lf 7674737332057157451802) (lf 6241869909) (lf 6241869909)) (lf 3457321)) (node (node (lf 2885984291) (lf 1026915279751774252) (lf 2885984291) (lf 2885984291)) (node (lf 7822338331541218279556) (lf 134703462809670) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892579) (lf 936849889374634032) (lf 1892579) (lf 1892579)) (lf 3514795))) (node (node (node (lf 188423) (lf 1035922479140667403) (lf 188423) (lf 188423)) (node (lf 97318390243469) (lf 1144030862041055284) (lf 97318390243469) (lf 97318390243469)) (node (lf 990906280989720716) (lf 7674728314962298044424) (lf 990906280989720716) (lf 990906280989720716)) (lf 15973613744)) (node (node (lf 2214731785) (lf 1117002668079775816) (lf 2214731785) (lf 2214731785)) (node (lf 135802505339063) (lf 9150566947541339553850) (lf 135802505339063) (lf 135802505339063)) (node (lf 1728663) (lf 936825695286984716) (lf 1728663) (lf 1728663)) (lf 2007229)) (node (node (lf 50031738707987) (lf 1143997876691959832) (lf 50031738707987) (lf 50031738707987)) (node (lf 12685090993) (lf 9150621008329054142554) (lf 12685090993) (lf 12685090993)) (node (lf 1826911) (lf 101165808025632) (lf 1826911) (lf 1826911)) (lf 3424567)) (node (node (lf 6778429477) (lf 9371783753541599313964) (lf 6778429477) (lf 6778429477)) (node (lf 8486430125394151096454) (lf 5903633718300100444168) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1099004218327990436) (lf 936859785516154954) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3252619))) (node (node (node (lf 1138699) (lf 123151745187847) (lf 1138699) (lf 1138699)) (node (lf 7449468967) (lf 7379535399074901999670) (lf 7449468967) (lf 7449468967)) (node (lf 14966972619) (lf 7674521151578461880332) (lf 14966972619) (lf 14966972619)) (lf 2007251)) (node (node (lf 188435) (lf 1026937272601968724) (lf 188435) (lf 188435)) (node (lf 136351858475160) (lf 9150539933640156676168) (lf 136351858475160) (lf 136351858475160)) (node (lf 1646745) (lf 882787997316579350) (lf 1646745) (lf 1646745)) (lf 3260675)) (node (node (lf 4228128799) (lf 7822320290746845429784) (lf 4228128799) (lf 4228128799)) (node (lf 14161584323) (lf 134702523580428) (lf 14161584323) (lf 14161584323)) (node (lf 140202833862815) (lf 828759099465662500) (lf 140202833862815) (lf 140202833862815)) (lf 3342663)) (node (node (lf 127005875364007) (lf 9150539918246993887276) (lf 127005875364007) (lf 127005875364007)) (node (lf 110514274869385) (lf 6272613635771236352008) (lf 110514274869385) (lf 110514274869385)) (lf 1108016365720846534) (lf 3539325)))) (node (node (node (node (lf 1597573) (lf 837753102903230488) (lf 1597573) (lf 1597573)) (node (lf 32438613270563) (lf 900822184887795764) (lf 32438613270563) (lf 32438613270563)) (node (lf 14698520779) (lf 7010510420318724866056) (lf 14698520779) (lf 14698520779)) (lf 15973761194)) (node (node (lf 7527046280383705464964) (lf 1035927976698888203) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1450129) (lf 9150539923744552026166) (lf 1450129) (lf 1450129)) (node (lf 14027432137) (lf 7010501415318493364236) (lf 14027432137) (lf 14027432137)) (lf 8121147447)) (node (node (lf 10256632915856606773254) (lf 1117018061242564708) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12685107373) (lf 9150566957436944203852) (lf 12685107373) (lf 12685107373)) (node (lf 122610379350171) (lf 747682207518474266) (lf 122610379350171) (lf 122610379350171)) (lf 3211543)) (node (node (lf 6509830175) (lf 9150593950447406153752) (lf 6509830175) (lf 6509830175)) (node (lf 125907840311491) (lf 1103489672657010736) (lf 125907840311491) (lf 125907840311491)) (node (lf 123710025113761) (lf 909828290939273254) (lf 123710025113761) (lf 123710025113761)) (lf 3440987))) (node (node (node (lf 4630618117) (lf 94561490010123) (lf 4630618117) (lf 4630618117)) (node (lf 59926403964941) (lf 1144024264971190324) (lf 59926403964941) (lf 59926403964941)) (node (lf 121510062301387) (lf 855785093397463048) (lf 121510062301387) (lf 121510062301387)) (lf 16040911055)) (node (node (lf 1695883) (lf 1116994970222805003) (lf 1695883) (lf 1695883)) (node (lf 1499191) (lf 9371846811632964010042) (lf 1499191) (lf 1499191)) (node (lf 1794259) (lf 909828289194442764) (lf 1794259) (lf 1794259)) (lf 1693419988264583272)) (node (node (lf 10805780631) (lf 8412490000317058220056) (lf 10805780631) (lf 10805780631)) (node (lf 17114325151) (lf 9371954912317672259668) (lf 17114325151) (lf 17114325151)) (node (lf 6510321741) (lf 6272631663363885400096) (lf 6510321741) (lf 6510321741)) (lf 3326251)) (node (node (lf 12013838499) (lf 6863008545114027376684) (lf 12013838499) (lf 12013838499)) (node (lf 8412670172896167501956) (lf 5903588682303826657288) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1859747) (lf 7453376415266868084784) (lf 1859747) (lf 1859747)) (lf 3457381))) (node (node (node (lf 1237127) (lf 1144008872681259052) (lf 1237127) (lf 1237127)) (node (lf 846773498580123788) (lf 1117012562409111604) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 7449747535) (lf 7674737322161552801800) (lf 7449747535) (lf 7449747535)) (lf 974947)) (node (node (lf 5436088337) (lf 954875280517398604) (lf 5436088337) (lf 5436088337)) (node (lf 105015642841239) (lf 9371972912422530613306) (lf 105015642841239) (lf 105015642841239)) (node (lf 2023623) (lf 828747003898052630) (lf 2023623) (lf 2023623)) (lf 69826438225983)) (node (node (lf 837756402512576650) (lf 8412535036313332006936) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 104466222612656) (lf 1103464381204840456) (lf 104466222612656) (lf 104466222612656)) (node (lf 69825498701855) (lf 7674737335355692335136) (lf 69825498701855) (lf 69825498701855)) (lf 3440955)) (node (node (lf 94569074278532) (lf 8486403088396713525292) (lf 94569074278532) (lf 94569074278532)) (node (lf 40136939708425) (lf 7674521149379438624776) (lf 40136939708425) (lf 40136939708425)) (node (lf 61029942616103) (lf 891820485338775620) (lf 61029942616103) (lf 61029942616103)) (lf 3449251))) (node (node (node (lf 614411) (lf 125353654517812) (lf 614411) (lf 614411)) (node (lf 12819243183) (lf 7822320307239519846454) (lf 12819243183) (lf 12819243183)) (node (lf 16040845519) (lf 6272586616372495335436) (lf 16040845519) (lf 16040845519)) (lf 2023603)) (node (node (lf 12013723795) (lf 1117009265149542484) (lf 12013723795) (lf 12013723795)) (node (lf 11585104751532957909018) (lf 9371927884122838220872) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15101239449) (lf 6125039693076896153626) (lf 15101239449) (lf 15101239449)) (lf 3514795)) (node (node (lf 6375596059) (lf 8486403077401597247512) (lf 6375596059) (lf 6375596059)) (node (lf 14161633475) (lf 134700241584150) (lf 14161633475) (lf 14161633475)) (node (lf 140202699612367) (lf 855785095276511268) (lf 140202699612367) (lf 140202699612367)) (lf 3293515)) (node (node (lf 1035927981531652230) (lf 9150566939844758159404) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14027399365) (lf 7231844327605877866504) (lf 14027399365) (lf 14027399365)) (lf 9076870067985174806694) (lf 3441023))))) (node (node (node (node (node (lf 155653) (lf 112159246352395) (lf 155653) (lf 155653)) (node (lf 3288653833) (lf 9371981911925203976236) (lf 3288653833) (lf 3288653833)) (node (lf 1663051) (lf 8781370829800298774536) (lf 1663051) (lf 1663051)) (lf 8121032807)) (node (node (lf 1155085) (lf 139646432870411) (lf 1155085) (lf 1155085)) (node (lf 12819226791) (lf 9371846809433940754486) (lf 12819226791) (lf 12819226791)) (node (lf 53331750363153) (lf 7305604284502109274124) (lf 53331750363153) (lf 53331750363153)) (lf 2007157)) (node (node (lf 696339) (lf 1035947767908483083) (lf 696339) (lf 696339)) (node (lf 103916399583387) (lf 9371972920119112007752) (lf 103916399583387) (lf 103916399583387)) (node (lf 16711950489) (lf 7305631313796454940698) (lf 16711950489) (lf 16711950489)) (lf 3260681)) (node (node (lf 10805829783) (lf 8412634115505134338072) (lf 10805829783) (lf 10805829783)) (node (lf 55531042021443) (lf 134702523777060) (lf 55531042021443) (lf 55531042021443)) (node (lf 1843297) (lf 7674737337554715590692) (lf 1843297) (lf 1843297)) (lf 3178833))) (node (node (node (lf 1335435) (lf 954846689523597323) (lf 1335435) (lf 1335435)) (node (lf 102815948431523) (lf 1026922976333217844) (lf 102815948431523) (lf 102815948431523)) (node (lf 44535388921925) (lf 747672311913824264) (lf 44535388921925) (lf 44535388921925)) (lf 7315497005)) (node (node (lf 647185) (lf 918836583665713163) (lf 647185) (lf 647185)) (node (lf 3557187603) (lf 9371927874227233570870) (lf 3557187603) (lf 3557187603)) (node (lf 15101206729) (lf 7305658327697637818380) (lf 15101206729) (lf 15101206729)) (lf 16712130791)) (node (node (lf 10671546515) (lf 1117019160754192486) (lf 10671546515) (lf 10671546515)) (node (lf 69823216672815) (lf 9150611993433217990732) (lf 69823216672815) (lf 69823216672815)) (node (lf 999920078253867210) (lf 828759098794573850) (lf 999920078253867210) (lf 999920078253867210)) (lf 3375389)) (node (node (lf 15100813471) (lf 819749693805723692) (lf 15100813471) (lf 15100813471)) (node (lf 125908377215173) (lf 134703463465030) (lf 125908377215173) (lf 125908377215173)) (node (lf 1013431976714698912) (lf 882796793409601574) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3277151))) (node (node (node (lf 13221568645) (lf 918828891312324652) (lf 13221568645) (lf 13221568645)) (node (lf 11068532859376786243596) (lf 1035940071326974004) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 121510062301381) (lf 101164197412872) (lf 121510062301381) (lf 121510062301381)) (lf 16040911055)) (node (node (lf 1695919) (lf 918844284475113544) (lf 1695919) (lf 1695919)) (node (lf 11437512784544503578646) (lf 9371864826031473524794) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 5704933445) (lf 7674728317161321299980) (lf 5704933445) (lf 5704933445)) (lf 1040507)) (node (node (lf 12416458905) (lf 918817891967991832) (lf 12416458905) (lf 12416458905)) (node (lf 9371806279240076607646) (lf 9371981933915436531796) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 15101305051) (lf 828753601639006240) (lf 15101305051) (lf 15101305051)) (lf 3375413)) (node (node (lf 12013887651) (lf 8412535047308448284716) (lf 12013887651) (lf 12013887651)) (node (lf 12027736546106338197510) (lf 7231754255613330292744) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 107598678076773038304280612) (lf 891820490707484740) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3309933))) (node (node (node (lf 4899151881) (lf 109960223064116) (lf 4899151881) (lf 4899151881)) (node (lf 3288719399) (lf 1144037459110920244) (lf 3288719399) (lf 3288719399)) (node (lf 7449731143) (lf 936823496263729160) (lf 7449731143) (lf 7449731143)) (lf 1007667)) (node (node (lf 14026940557) (lf 1035940071326973963) (lf 14026940557) (lf 14026940557)) (node (lf 9076626847213796245654) (lf 8486421118188385828936) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1745097) (lf 6272631657866327261206) (lf 1745097) (lf 1745097)) (lf 140204243271902)) (node (node (lf 2214813709) (lf 8043618169236979400728) (lf 2214813709) (lf 2214813709)) (node (lf 4765294659) (lf 134702523547656) (lf 4765294659) (lf 4765294659)) (node (lf 15101321435) (lf 828753601907441700) (lf 15101321435) (lf 15101321435)) (lf 3350935)) (node (node (lf 125355869642884) (lf 8412634126500250615852) (lf 125355869642884) (lf 125355869642884)) (node (lf 44535120437257) (lf 7231817306008113594376) (lf 44535120437257) (lf 44535120437257)) (node (lf 108203214755541699262988326) (lf 909835983359918150) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3219847)))) (node (node (node (node (lf 548883) (lf 774702707851493400) (lf 548883) (lf 548883)) (node (lf 7046832165) (lf 954863182198259764) (lf 7046832165) (lf 7046832165)) (node (lf 12175202411205714526218) (lf 7305649318299359805448) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 7047258185)) (node (node (lf 81000834017446539126980612) (lf 918834388870463542) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3288719405) (lf 8412634131997808754742) (lf 3288719405) (lf 3288719405)) (node (lf 12396644407632502259728) (lf 7010483400919983849484) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 958517)) (node (node (lf 696325) (lf 1026943869671735392) (lf 696325) (lf 696325)) (node (lf 102816351084699) (lf 8265096220299510841420) (lf 102816351084699) (lf 102816351084699)) (node (lf 104576584825608357357961290) (lf 828752501724708890) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3162383)) (node (node (lf 12819095707) (lf 8412670144302153367576) (lf 12819095707) (lf 12819095707)) (node (lf 55530236715013) (lf 90168208719908) (lf 55530236715013) (lf 55530236715013)) (node (lf 12986944728738600452128) (lf 828755801064947750) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3391829))) (node (node (node (lf 1597603) (lf 1008889885857349643) (lf 1597603) (lf 1597603)) (node (lf 12550758563) (lf 918844280247222324) (lf 12550758563) (lf 12550758563)) (node (lf 44535388872717) (lf 7674611221371986198536) (lf 44535388872717) (lf 44535388872717)) (lf 69826438291503)) (node (node (lf 1187979) (lf 981886979388424203) (lf 1187979) (lf 1187979)) (node (lf 12550856883) (lf 9371981917422762115126) (lf 12550856883) (lf 12550856883)) (node (lf 1728595) (lf 765688909446594572) (lf 1728595) (lf 1728595)) (lf 2089207)) (node (node (lf 1253401) (lf 1144050654123114616) (lf 1253401) (lf 1253401)) (node (lf 12819325103) (lf 8265123246295321624660) (lf 12819325103) (lf 12819325103)) (node (lf 999919527894007962) (lf 101165405372442) (lf 999919527894007962) (lf 999919527894007962)) (lf 3178785)) (node (node (lf 1008894837821472912) (lf 954857684640104492) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 125907840311429) (lf 1103496271069052996) (lf 125907840311429) (lf 125907840311429)) (node (lf 1876195) (lf 7305703380186586021930) (lf 1876195) (lf 1876195)) (lf 3408225))) (node (node (node (lf 882795696314450053) (lf 981879286095626284) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 95119232770189) (lf 1008922871206674484) (lf 95119232770189) (lf 95119232770189)) (node (lf 990906280989769924) (lf 855758702970912776) (lf 990906280989769924) (lf 990906280989769924)) (lf 1949904)) (node (node (lf 2214731789) (lf 1026930675532202056) (lf 2214731789) (lf 2214731789)) (node (lf 101717107957911) (lf 9150539925943575281722) (lf 101717107957911) (lf 101717107957911)) (node (lf 1098999269653364932) (lf 891789699013197836) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 893021)) (node (node (lf 3959644179) (lf 1026904284635496472) (lf 3959644179) (lf 3959644179)) (node (lf 12819308721) (lf 8486529214475047567450) (lf 12819308721) (lf 12819308721)) (node (lf 15101305037) (lf 7305703374689027883040) (lf 15101305037) (lf 15101305037)) (lf 3522869)) (node (node (lf 3557138469) (lf 7822257251347178405932) (lf 3557138469) (lf 3557138469)) (node (lf 13893165251) (lf 8190984947447971807240) (lf 13893165251) (lf 13893165251)) (node (lf 125909316706469) (lf 936857586492899398) (lf 125909316706469) (lf 125909316706469)) (lf 3482023))) (node (node (node (lf 900799099506311300) (lf 116557561364532) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 4228243499) (lf 1117019159478976564) (lf 4228243499) (lf 4228243499)) (node (lf 14966989007) (lf 828744804203675660) (lf 14966989007) (lf 14966989007)) (lf 111830139851395718072385586)) (node (node (lf 11879587985) (lf 1008922874092453972) (lf 11879587985) (lf 11879587985)) (node (lf 16711622839) (lf 8265096218100487585864) (lf 16711622839) (lf 16711622839)) (node (lf 2040033) (lf 101165136936982) (lf 2040033) (lf 2040033)) (lf 3195139)) (node (node (lf 1302559) (lf 9150422813661565763608) (lf 1302559) (lf 1302559)) (node (lf 6644359235) (lf 1103503963624030216) (lf 6644359235) (lf 6644359235)) (node (lf 17114603743) (lf 828755800930730020) (lf 17114603743) (lf 17114603743)) (lf 3211591)) (node (node (lf 3691372583) (lf 8265096202707324796972) (lf 3691372583) (lf 3691372583)) (node (lf 12101532530700077006856) (lf 693629116385280008) (lf 12101532530700077006856) (lf 12101532530700077006856)) (lf 135805726941383) (lf 3441021)))) (node (node (node (node (lf 1138821) (lf 819738698689216523) (lf 1138821) (lf 1138821)) (node (lf 1333122666856742920) (lf 1035927976698888244) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 13893214411) (lf 6272640657369000624136) (lf 13893214411) (lf 13893214411)) (lf 16040681643)) (node (node (lf 112711552835717) (lf 1008906381418037302) (lf 112711552835717) (lf 112711552835717)) (node (lf 11879686289) (lf 8043735279319965663286) (lf 11879686289) (lf 11879686289)) (node (lf 14027448521) (lf 6125057699778824273932) (lf 14027448521) (lf 14027448521)) (lf 2023543)) (node (node (lf 10256524826167014998022) (lf 1035953265466703883) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 846779546229620890) (lf 9371900864724097204300) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 104576584825607806998102042) (lf 6272640667264605274138) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3293455)) (node (node (lf 14966841503) (lf 9150566928849641881624) (lf 14966841503) (lf 14966841503)) (node (lf 112713432342723) (lf 1103478677137915946) (lf 112713432342723) (lf 112713432342723)) (node (lf 123710025212065) (lf 855785095410728998) (lf 123710025212065) (lf 123710025212065)) (lf 3539285))) (node (node (node (lf 4630585349) (lf 1116976279532273688) (lf 4630585349) (lf 4630585349)) (node (lf 26941055131661) (lf 1026930672914726964) (lf 26941055131661) (lf 26941055131661)) (node (lf 100344827939107644646129676) (lf 7305703361494888349704) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 1958095)) (node (node (lf 1695889) (lf 1026922978950807610) (lf 1695889) (lf 1695889)) (node (lf 12550824083) (lf 8265042167208377647162) (lf 12550824083) (lf 12550824083)) (node (lf 14698586323) (lf 855785093665898508) (lf 14698586323) (lf 14698586323)) (lf 2023607)) (node (node (lf 2214797321) (lf 7527046284777389129752) (lf 2214797321) (lf 2214797321)) (node (lf 12819292319) (lf 8412724220483030745172) (lf 12819292319) (lf 12819292319)) (node (lf 6241869901) (lf 891797395594592282) (lf 6241869901) (lf 6241869901)) (lf 3195179)) (node (node (lf 2886000675) (lf 1035922479140732972) (lf 2886000675) (lf 2886000675)) (node (lf 8412634141899923931268) (lf 134705073422430) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15504007363) (lf 101166881767472) (lf 15504007363) (lf 15504007363)) (lf 3375461))) (node (node (node (lf 319495) (lf 1035922481624170540) (lf 319495) (lf 319495)) (node (lf 103915728511117) (lf 1008926169741606964) (lf 103915728511117) (lf 103915728511117)) (node (lf 5436465227) (lf 8191237149027105013768) (lf 5436465227) (lf 5436465227)) (lf 1704112)) (node (node (lf 3288473609) (lf 1144024264971190283) (lf 3288473609) (lf 3288473609)) (node (lf 101717107859607) (lf 9371927876426256826426) (lf 101717107859607) (lf 101717107859607)) (node (lf 1827015) (lf 1071933684510949388) (lf 1827015) (lf 1827015)) (lf 1810621)) (node (node (lf 120407194820755) (lf 6863008534118911098904) (lf 120407194820755) (lf 120407194820755)) (node (lf 12685090977) (lf 9372063002007264231514) (lf 12685090977) (lf 12685090977)) (node (lf 53332690034767) (lf 7305766425083811184672) (lf 53332690034767) (lf 53332690034767)) (lf 3522871)) (node (node (lf 55528894341157) (lf 7527172396562072010796) (lf 55528894341157) (lf 55528894341157)) (node (lf 1646665) (lf 828744803935240200) (lf 1646665) (lf 1646665)) (node (lf 134155788124324) (lf 111063023288394) (lf 134155788124324) (lf 134155788124324)) (lf 3375481))) (node (node (node (lf 106507) (lf 123151745187851) (lf 106507) (lf 106507)) (node (lf 7449600047) (lf 7527109351664846848054) (lf 7449600047) (lf 7449600047)) (node (lf 16040714443) (lf 675616916899020812) (lf 16040714443) (lf 16040714443)) (lf 2007219)) (node (node (lf 221203) (lf 1035944471588290644) (lf 221203) (lf 221203)) (node (lf 1531963) (lf 9371900862525073948744) (lf 1531963) (lf 1531963)) (node (lf 2039961) (lf 891795196571336726) (lf 2039961) (lf 2039961)) (lf 3293443)) (node (node (lf 6375612447) (lf 8043681219631762702360) (lf 6375612447) (lf 6375612447)) (node (lf 15235326147) (lf 1103490769752735756) (lf 15235326147) (lf 15235326147)) (node (lf 14967070927) (lf 7010555471708161441828) (lf 14967070927) (lf 14967070927)) (lf 3457353)) (node (node (lf 819750800901554310) (lf 9371900847131911159852) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14027399367) (lf 6493974564656153624584) (lf 14027399367) (lf 14027399367)) (lf 1108016365720846502) (lf 3359103)))) (node (node (node (node (lf 1204359) (lf 900803497418096664) (lf 1204359) (lf 1204359)) (node (lf 90067113590792198824411146) (lf 918836583665713204) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14698537163) (lf 7231871349203642138632) (lf 14698537163) (lf 14698537163)) (lf 15973564586)) (node (node (lf 918828891648401546) (lf 1035927979182309430) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1466419) (lf 9371900852629469298742) (lf 1466419) (lf 1466419)) (node (lf 114912724066449) (lf 738667311682322444) (lf 114912724066449) (lf 114912724066449)) (lf 8523800679)) (node (node (lf 100615985504407) (lf 1144039658134208523) (lf 100615985504407) (lf 100615985504407)) (node (lf 1548461) (lf 9371927886321861476428) (lf 1548461) (lf 1548461)) (node (lf 121510733373595) (lf 6494019610548032061466) (lf 121510733373595) (lf 121510733373595)) (lf 3227927)) (node (node (lf 6509830169) (lf 9150611964845915668504) (lf 6509830169) (lf 6509830169)) (node (lf 125908377182403) (lf 1103490772168654896) (lf 125908377182403) (lf 125908377182403)) (node (lf 15101305041) (lf 936849888703545382) (lf 15101305041) (lf 15101305041)) (lf 3490139))) (node (node (node (lf 303109) (lf 94567328546860) (lf 303109) (lf 303109)) (node (lf 26941055082509) (lf 954875276826345524) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912724082829) (lf 882806691161735176) (lf 114912724082829) (lf 114912724082829)) (lf 16040911023)) (node (node (lf 1302663) (lf 1116994971498381370) (lf 1302663) (lf 1302663)) (node (lf 30239992635415) (lf 7822338323837052616762) (lf 30239992635415) (lf 30239992635415)) (node (lf 1728707) (lf 936849886958714892) (lf 1728707) (lf 1728707)) (lf 206716307161204)) (node (node (lf 10268893321) (lf 9150359763266782461976) (lf 10268893321) (lf 10268893321)) (node (lf 105015911309471) (lf 8486529211176512684116) (lf 105015911309471) (lf 105015911309471)) (node (lf 794717) (lf 6493992592248802672672) (lf 794717) (lf 794717)) (lf 3391789)) (node (node (lf 15235063971) (lf 7379517379178834346028) (lf 15235063971) (lf 15235063971)) (node (lf 56629748359235) (lf 6124949611188743929864) (lf 56629748359235) (lf 56629748359235)) (node (lf 1876069) (lf 7674737344151785357360) (lf 1876069) (lf 1876069)) (lf 3506533))) (node (node (node (lf 1368199) (lf 100059182432267) (lf 1368199) (lf 1368199)) (node (lf 846771849111306380) (lf 1144034160575987764) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 5302214727) (lf 8191246156226359771144) (lf 5302214727) (lf 5302214727)) (lf 974931)) (node (node (lf 5436219409) (lf 981896878281670732) (lf 5436219409) (lf 5436219409)) (node (lf 135802505322647) (lf 9372062984415078187066) (lf 135802505322647) (lf 135802505322647)) (node (lf 1630359) (lf 828750302432985110) (lf 1630359) (lf 1630359)) (lf 14093884496544902529118)) (node (node (lf 981871590588432522) (lf 9150404799263056248856) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 104466222612640) (lf 1103469878763061256) (lf 104466222612640) (lf 104466222612640)) (node (lf 69825364451407) (lf 891800694129475616) (lf 69825364451407) (lf 69825364451407)) (lf 3473723)) (node (node (lf 125355869642914) (lf 9150485875051465343020) (lf 125355869642914) (lf 125355869642914)) (node (lf 57729796874311) (lf 675614717875765256) (lf 57729796874311) (lf 57729796874311)) (node (lf 57731273252903) (lf 909834883848290372) (lf 57731273252903) (lf 57731273252903)) (lf 3473785))) (node (node (node (lf 1155211) (lf 126452897726516) (lf 1155211) (lf 1155211)) (node (lf 16040468655) (lf 8265042165009354391606) (lf 16040468655) (lf 16040468655)) (node (lf 1712209) (lf 6493947545257412608012) (lf 1712209) (lf 1712209)) (lf 1859795)) (node (node (lf 12013756563) (lf 1144030862913814612) (lf 12013756563) (lf 12013756563)) (node (lf 11585104751532957843482) (lf 9150593976835685220424) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 16711852233) (lf 6272613645666841002010) (lf 16711852233) (lf 16711852233)) (lf 3547567)) (node (node (lf 4228112407) (lf 9150485864056349065240) (lf 4228112407) (lf 4228112407)) (node (lf 15235375299) (lf 1103472079396962336) (lf 15235375299) (lf 15235375299)) (node (lf 140202699612319) (lf 882806693040783396) (lf 140202699612319) (lf 140202699612319)) (lf 3342667)) (node (node (lf 8486322024707295297670) (lf 8412724198492798189612) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 114912455598217) (lf 7305631303900850290696) (lf 114912455598217) (lf 114912455598217)) (lf 66527500755045) (lf 3506559))))) (node (node (node (node (node (lf 548869) (lf 116557292929035) (lf 548869) (lf 548869)) (node (lf 7046832167) (lf 837769590141796404) (lf 7046832167) (lf 7046832167)) (node (lf 50033081294923) (lf 6125057697579801018376) (lf 50033081294923) (lf 50033081294923)) (lf 7047274569)) (node (node (lf 42334217707533) (lf 837769590141796363) (lf 42334217707533) (lf 42334217707533)) (node (lf 16040452263) (lf 7822338321638029361206) (lf 16040452263) (lf 16040452263)) (node (lf 101553310987325458780586000) (lf 7453178237092054122508) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 991349)) (node (node (lf 434201) (lf 1117012562409111563) (lf 434201) (lf 434201)) (node (lf 105015911276715) (lf 9150620998433449492552) (lf 105015911276715) (lf 105015911276715)) (node (lf 1117015867118911640) (lf 6125057707475405668378) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 3326217)) (node (node (lf 12819112095) (lf 9150503878454858579992) (lf 12819112095) (lf 12819112095)) (node (lf 46734412161093) (lf 101166076616740) (lf 46734412161093) (lf 46734412161093)) (node (lf 53332689952801) (lf 891802893152731172) (lf 53332689952801) (lf 53332689952801)) (lf 3211601))) (node (node (node (lf 1597579) (lf 954846693215076376) (lf 1597579) (lf 1597579)) (node (lf 11611234467) (lf 1035930175722176564) (lf 11611234467) (lf 11611234467)) (node (lf 44535388921869) (lf 6494019600652427411464) (lf 44535388921869) (lf 44535388921869)) (lf 1639370194458083372)) (node (node (lf 385055) (lf 918836587893719098) (lf 385055) (lf 385055)) (node (lf 3959873587) (lf 8412724203990356328502) (lf 3959873587) (lf 3959873587)) (node (lf 14027399313) (lf 7453232280287582666764) (lf 14027399313) (lf 14027399313)) (lf 2040055)) (node (node (lf 12282159251) (lf 1144040757645852683) (lf 12282159251) (lf 12282159251)) (node (lf 69823216672799) (lf 9371972922318135263308) (lf 69823216672799) (lf 69823216672799)) (node (lf 999920078253867162) (lf 855785094605422618) (lf 999920078253867162) (lf 999920078253867162)) (lf 3391773)) (node (node (lf 10805780625) (lf 837764092583641132) (lf 10805780625) (lf 10805780625)) (node (lf 125907571875973) (lf 16443179112) (lf 125907571875973) (lf 125907571875973)) (node (lf 1859683) (lf 7674737338654227218470) (lf 1859683) (lf 1859683)) (lf 3318163))) (node (node (node (lf 11074117765) (lf 954857684640038919) (lf 11074117765) (lf 11074117765)) (node (lf 97318390292645) (lf 1117004865827602484) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912724033677) (lf 7231979435594699227144) (lf 114912724033677) (lf 114912724033677)) (lf 16040911023)) (node (node (lf 7600842271574581133446) (lf 954873081225707592) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11437512780695877238806) (lf 8043735281518988918842) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 12544308438262509879364) (lf 882782499758440460) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 1007707)) (node (node (lf 12416393353) (lf 954846689523826712) (lf 12416393353) (lf 12416393353)) (node (lf 12819341497) (lf 9372062998708729348180) (lf 12819341497) (lf 12819341497)) (node (lf 14832853205) (lf 7010510433512864399392) (lf 14832853205) (lf 14832853205)) (lf 3391797)) (node (node (lf 15235113123) (lf 9371765739143089799212) (lf 15235113123) (lf 15235113123)) (node (lf 13490512067) (lf 7305541231908302716936) (lf 13490512067) (lf 13490512067)) (node (lf 107598678058756990325784612) (lf 909834889216999492) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3285391))) (node (node (node (lf 79791760533807327459983364) (lf 112159514787892) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 4228259887) (lf 1035953265466703924) (lf 4228259887) (lf 4228259887)) (node (lf 7449862223) (lf 999873891047030792) (lf 7449862223) (lf 7449862223)) (lf 811091)) (node (node (lf 10805715081) (lf 1117004865827602443) (lf 10805715081) (lf 10805715081)) (node (lf 9076653869361651826838) (lf 9150503904843137646664) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2040021) (lf 738672809240461334) (lf 2040021) (lf 2040021)) (lf 140204243271870)) (node (node (lf 221197) (lf 8264979098121896673304) (lf 221197) (lf 221197)) (node (lf 5033730115) (lf 1103486371437723656) (lf 5033730115) (lf 5033730115)) (node (lf 123710025195727) (lf 7305658340891777351716) (lf 123710025195727) (lf 123710025195727)) (lf 3547567)) (node (node (lf 1368103) (lf 9150503889449974857772) (lf 1368103) (lf 1368103)) (node (lf 57729259970569) (lf 7305604282303086018568) (lf 57729259970569) (lf 57729259970569)) (node (lf 108203214782563847118569510) (lf 936857581124190278) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3375485)))) (node (node (node (node (lf 548899) (lf 774702701744422923) (lf 548899) (lf 548899)) (node (lf 7046733833) (lf 981884780365135924) (lf 7046733833) (lf 7046733833)) (node (lf 12175256455500754599946) (lf 7453223270889304653832) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 8121032777)) (node (node (lf 95117487743109) (lf 954863182198259723) (lf 95117487743109) (lf 95117487743109)) (node (lf 1369121227842879504) (lf 8486421108292781178934) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 114912858317001) (lf 7231844329804901122060) (lf 114912858317001) (lf 114912858317001)) (lf 2040053)) (node (node (lf 696373) (lf 1035951066443415563) (lf 696373) (lf 696373)) (node (lf 855787295844221098) (lf 8412670172889455689804) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 104576584825608357357961242) (lf 7010501423015074758682) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3211535)) (node (node (lf 14966579355) (lf 9150539907251877609496) (lf 14966579355) (lf 14966579355)) (node (lf 55531042086981) (lf 1103478676869480486) (lf 55531042086981) (lf 55531042086981)) (node (lf 1585320401323032608) (lf 828759099599880230) (lf 1585320401323032608) (lf 1585320401323032608)) (lf 3424597))) (node (node (node (lf 7158066364012550996100) (lf 1026904286984699928) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 6862972516324592599178) (lf 954873077803057204) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 100344827939109294114947140) (lf 828759097586614280) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 1648378493358686254)) (node (node (lf 1187975) (lf 981886982677020730) (lf 1187975) (lf 1187975)) (node (lf 12282388643) (lf 7527172404258653405242) (lf 12282388643) (lf 12282388643)) (node (lf 6107603027) (lf 7010555458514021908492) (lf 6107603027) (lf 6107603027)) (lf 17114783927)) (node (node (lf 2214797335) (lf 774702702281457688) (lf 2214797335) (lf 2214797335)) (node (lf 12819325087) (lf 8412697198885266473044) (lf 12819325087) (lf 12819325087)) (node (lf 1810525) (lf 7674728324857902694426) (lf 1810525) (lf 1810525)) (lf 3244321)) (node (node (lf 1335331) (lf 981879282806980652) (lf 1335331) (lf 1335331)) (node (lf 125908377182341) (lf 134703328591940) (lf 125908377182341) (lf 125908377182341)) (node (lf 15369789635) (lf 101166479114282) (lf 15369789635) (lf 15369789635)) (lf 3440993))) (node (node (node (lf 1105927) (lf 1026915279751708683) (lf 1105927) (lf 1105927)) (node (lf 103915460059277) (lf 1026937269984591924) (lf 103915460059277) (lf 103915460059277)) (node (lf 990906280989769868) (lf 7305793433487435923464) (lf 990906280989769868) (lf 990906280989769868)) (lf 1949872)) (node (node (lf 3288473613) (lf 1035937872303685643) (lf 3288473613) (lf 3288473613)) (node (lf 105015777091751) (lf 9371900854828492554298) (lf 105015777091751) (lf 105015777091751)) (node (lf 1827027) (lf 8781541968785162420236) (lf 1827027) (lf 1827027)) (lf 1711434936395595868)) (node (node (lf 6107389979) (lf 1035911484024455192) (lf 6107389979) (lf 6107389979)) (node (lf 12819308705) (lf 9150612001129799385178) (lf 12819308705) (lf 12819308705)) (node (lf 14832804045) (lf 792721502327144480) (lf 14832804045) (lf 14832804045)) (lf 3359031)) (node (node (lf 6778363941) (lf 8043618180232095678508) (lf 6778363941) (lf 6778363941)) (node (lf 15503777987) (lf 630578721601978376) (lf 15503777987) (lf 15503777987)) (node (lf 134155788370116) (lf 108864000032838) (lf 134155788370116) (lf 134155788370116)) (lf 3359091))) (node (node (node (lf 900803497552822404) (lf 119852807651339) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 7449468971) (lf 1144040757645852724) (lf 7449468971) (lf 7449468971)) (node (lf 16040730831) (lf 7231799293808627335180) (lf 16040730831) (lf 16040730831)) (lf 2023669)) (node (node (lf 14027071633) (lf 1026937272333533268) (lf 14027071633) (lf 14027071633)) (node (lf 136901614297241) (lf 8412670170690432434248) (lf 136901614297241) (lf 136901614297241)) (node (lf 1843353) (lf 7453367393773962166294) (lf 1843353) (lf 1843353)) (lf 3227907)) (node (node (lf 2214846491) (lf 9371783742546483036184) (lf 2214846491) (lf 2214846491)) (node (lf 13356277955) (lf 134699302060040) (lf 13356277955) (lf 13356277955)) (node (lf 15101321375) (lf 7010528450110397169700) (lf 15101321375) (lf 15101321375)) (lf 3227975)) (node (node (lf 6912663591) (lf 8412670155297269645356) (lf 6912663591) (lf 6912663591)) (node (lf 114912455614661) (lf 6051252706886319079432) (lf 114912455614661) (lf 114912455614661)) (lf 131407143297191) (lf 3473789)))) (node (node (node (node (lf 1204357) (lf 819738704393715736) (lf 1204357) (lf 1204357)) (node (lf 1400875) (lf 1116992771199516724) (lf 1400875) (lf 1400875)) (node (lf 120410282221763) (lf 6494001586253917896712) (lf 120410282221763) (lf 120410282221763)) (lf 15235375275)) (node (node (lf 774698310208405636) (lf 1026920777309929483) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1450157) (lf 8265096208204882935862) (lf 1450157) (lf 1450157)) (node (lf 15101206735) (lf 6272631652368769122316) (lf 15101206735) (lf 15101206735)) (lf 8523817079)) (node (node (lf 10256632912558071889926) (lf 1035953267949748324) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 855786745484361882) (lf 8265123241897275113548) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 122610379350227) (lf 828753601236353050) (lf 122610379350227) (lf 122610379350227)) (lf 3326223)) (node (node (lf 8191210140627843104918) (lf 9371927857734559154200) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 125907571876035) (lf 134702523875376) (lf 125907571876035) (lf 125907571876035)) (node (lf 15101321425) (lf 882806693175001126) (lf 15101321425) (lf 15101321425)) (lf 3359067))) (node (node (node (lf 106501) (lf 1116976279800709144) (lf 106501) (lf 106501)) (node (lf 24741897609229) (lf 1035937872303685684) (lf 24741897609229) (lf 24741897609229)) (node (lf 100344827939109294114897932) (lf 7674638242969750470664) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 1958063)) (node (node (lf 1302667) (lf 1035930175722176523) (lf 1302667) (lf 1302667)) (node (lf 837769598262853778) (lf 8412616119798322495546) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 14295916739) (lf 882806691430170636) (lf 14295916739) (lf 14295916739)) (lf 2039929)) (node (node (lf 88520954929289) (lf 7822194189957278826520) (lf 88520954929289) (lf 88520954929289)) (node (lf 17114325175) (lf 8486511196778003169364) (lf 17114325175) (lf 17114325175)) (node (lf 761947) (lf 936833391868379162) (lf 761947) (lf 761947)) (lf 3244331)) (node (node (lf 11208532131) (lf 1116987273641361452) (lf 11208532131) (lf 11208532131)) (node (lf 8412670170696942895236) (lf 5534653800828964536328) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15504007331) (lf 7305766433879904206896) (lf 15504007331) (lf 15504007331)) (lf 3391845))) (node (node (node (lf 581639) (lf 1116987273641295883) (lf 581639) (lf 581639)) (node (lf 103915460010125) (lf 1026940568519524404) (lf 103915460010125) (lf 103915460010125)) (node (lf 5436465223) (lf 882780300735184904) (lf 5436465223) (lf 5436465223)) (lf 958547)) (node (node (lf 5435957257) (lf 1144024265844047944) (lf 5435957257) (lf 5435957257)) (node (lf 135802102669479) (lf 8412724206189379584058) (lf 135802102669479) (lf 135802102669479)) (node (lf 2023647) (lf 5903651740395191353366) (lf 2023647) (lf 2023647)) (lf 16376365244)) (node (node (lf 120409073901723) (lf 7379517368183718068248) (lf 120409073901723) (lf 120409073901723)) (node (lf 12685025441) (lf 9150621013826612281444) (lf 12685025441) (lf 12685025441)) (node (lf 69825498701915) (lf 7305793446681575456800) (lf 69825498701915) (lf 69825498701915)) (lf 3359035)) (node (node (lf 125905692565667) (lf 7822320301741961707564) (lf 125905692565667) (lf 125905692565667)) (node (lf 44535120453701) (lf 7231799291609604079624) (lf 44535120453701) (lf 44535120453701)) (node (lf 1892455) (lf 114361558171728) (lf 1892455) (lf 1892455)) (lf 3408249))) (node (node (node (lf 221195) (lf 123154631229492) (lf 221195) (lf 221195)) (node (lf 11879702699) (lf 7822257256844736544822) (lf 11879702699) (lf 11879702699)) (node (lf 14966972615) (lf 6051225687487578062860) (lf 14966972615) (lf 14966972615)) (lf 2023651)) (node (node (lf 1812127763) (lf 1035944469373550603) (lf 1812127763) (lf 1812127763)) (node (lf 34638576050203) (lf 8412697192288196706376) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101239497) (lf 7674755344256643710998) (lf 15101239497) (lf 15101239497)) (lf 3318163)) (node (node (lf 2080595991) (lf 8265042148516679974936) (lf 2080595991) (lf 2080595991)) (node (lf 13624729795) (lf 1103469879702585366) (lf 13624729795) (lf 13624729795)) (node (lf 17114587355) (lf 7305703376888051138596) (lf 17114587355) (lf 17114587355)) (lf 3195211)) (node (node (lf 1035923583015338118) (lf 8265123224305089069100) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 114912455614601) (lf 828750301493461000) (lf 114912455614601) (lf 114912455614601)) (lf 1108012517094375590) (lf 3383707)))) (node (node (node (node (lf 1335431) (lf 900803497686532120) (lf 1335431) (lf 1335431)) (node (lf 10994466657705893576714) (lf 954865381221548084) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 14698504387) (lf 7305658325498614562824) (lf 14698504387) (lf 14698504387)) (lf 15168258218)) (node (node (lf 918828891447050372) (lf 1116992771199516683) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 3691421747) (lf 8265123229802647207990) (lf 3691421747) (lf 3691421747)) (node (lf 15101206733) (lf 6272640659568023879692) (lf 15101206733) (lf 15101206733)) (lf 8523800631)) (node (node (lf 10671562903) (lf 1144039659006836836) (lf 10671562903) (lf 10671562903)) (node (lf 1564735) (lf 8412724216084984234060) (lf 1564735) (lf 1564735)) (node (lf 122610245066955) (lf 828755800259641370) (lf 122610245066955) (lf 122610245066955)) (lf 3277079)) (node (node (lf 6509830161) (lf 9371972893730832941080) (lf 6509830161) (lf 6509830161)) (node (lf 117111747322053) (lf 1103503966308384816) (lf 117111747322053) (lf 117111747322053)) (node (lf 15101304993) (lf 999900283486847014) (lf 15101304993) (lf 15101304993)) (lf 3539291))) (node (node (node (lf 565253) (lf 819749699509993516) (lf 565253) (lf 565253)) (node (lf 59926672416781) (lf 981896874993221684) (lf 59926672416781) (lf 59926672416781)) (node (lf 121509793849541) (lf 891813890416492552) (lf 121509793849541) (lf 121509793849541)) (lf 17114718415)) (node (node (lf 1695879) (lf 1144016568389681163) (lf 1695879) (lf 1695879)) (node (lf 34638307581975) (lf 8043699252721969889338) (lf 34638307581975) (lf 34638307581975)) (node (lf 1728659) (lf 101164465848332) (lf 1728659) (lf 1728659)) (lf 206716307144808)) (node (node (lf 12416393367) (lf 819738698689445912) (lf 12416393367) (lf 12416393367)) (node (lf 140200551866551) (lf 9150611997831264501844) (lf 140200551866551) (lf 140200551866551)) (node (lf 6241820749) (lf 738678306798600224) (lf 6241820749) (lf 6241820749)) (lf 3457325)) (node (node (lf 11476983971) (lf 7527091331768779194412) (lf 11476983971) (lf 11476983971)) (node (lf 12027628456416746422278) (lf 6272523563778688778248) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 59930162520133) (lf 891809490222497840) (lf 59930162520133) (lf 59930162520133)) (lf 3539301))) (node (node (node (lf 1630343) (lf 100064886702132) (lf 1630343) (lf 1630343)) (node (lf 846773498580074636) (lf 1026943867054456884) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 6375989323) (lf 891787499989942280) (lf 6375989323) (lf 6375989323)) (lf 974899)) (node (node (lf 9731940489) (lf 1008918476045942860) (lf 9731940489) (lf 9731940489)) (node (lf 7010591510958326464662) (lf 7822338331533634011208) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2023575) (lf 7305631311597431685142) (lf 2023575) (lf 2023575)) (lf 14093884496544902529086)) (node (node (lf 981886983952621706) (lf 7379535382582227583000) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 104466222547104) (lf 1103472077786349576) (lf 104466222547104) (lf 104466222547104)) (node (lf 69825364451359) (lf 936836690403262496) (lf 69825364451359) (lf 69825364451359)) (lf 3506491)) (node (node (lf 1026915284114751620) (lf 9371846803936382615596) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535120453641) (lf 5903651732698609958920) (lf 44535120453641) (lf 44535120453641)) (node (lf 61029808136231) (lf 936856481612562500) (lf 61029808136231) (lf 61029808136231)) (lf 3506553))) (node (node (node (lf 1269899) (lf 126450682724363) (lf 1269899) (lf 1269899)) (node (lf 11745452199) (lf 8412616117599299239990) (lf 11745452199) (lf 11745452199)) (node (lf 53331750412361) (lf 828747003226963980) (lf 53331750412361) (lf 53331750412361)) (lf 1859763)) (node (node (lf 14161240211) (lf 1008926172627337306) (lf 14161240211) (lf 14161240211)) (node (lf 11585104749883086422042) (lf 9371954905720602493000) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 14295834777) (lf 828750302701420570) (lf 14295834777) (lf 14295834777)) (lf 3383707)) (node (node (lf 6375596055) (lf 9371846792941266337816) (lf 6375596055) (lf 6375596055)) (node (lf 8338874188302428700867) (lf 1103478676466827296) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 17114587343) (lf 909828290805055524) (lf 17114587343) (lf 17114587343)) (lf 3391821)) (node (node (lf 3288653861) (lf 8486529189186280128556) (lf 3288653861) (lf 3288653861)) (node (lf 13490495625) (lf 7453205256490795139080) (lf 13490495625) (lf 13490495625)) (lf 57731273498697) (lf 83571943604235))))) (node (node (node (node (node (lf 155659) (lf 126452897726475) (lf 155659) (lf 155659)) (node (lf 7046750217) (lf 900819985864507444) (lf 7046750217) (lf 7046750217)) (node (lf 50032947060803) (lf 6493992579054663139336) (lf 50032947060803) (lf 50032947060803)) (lf 66527500738633)) (node (node (lf 42334217674757) (lf 837769595577647158) (lf 42334217674757) (lf 42334217674757)) (node (lf 16040583343) (lf 8043699250522946633782) (lf 16040583343) (lf 16040583343)) (node (lf 12396576851988690042896) (lf 6272613637970259607564) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 958565)) (node (node (lf 696345) (lf 1117012563684425818) (lf 696345) (lf 696345)) (node (lf 105015911276699) (lf 9371981927318366765128) (lf 105015911276699) (lf 105015911276699)) (node (lf 1794139) (lf 6272631660065350516762) (lf 1794139) (lf 1794139)) (lf 3195149)) (node (node (lf 14966595743) (lf 8043735262827291246616) (lf 14966595743) (lf 14966595743)) (node (lf 55530505183301) (lf 1103490771363348516) (lf 55530505183301) (lf 55530505183301)) (node (lf 1585320401457348688) (lf 936838889426518052) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3244369))) (node (node (node (lf 1335443) (lf 981868290710913048) (lf 1335443) (lf 1335443)) (node (lf 12550774955) (lf 1116994970222805044) (lf 12550774955) (lf 12550774955)) (node (lf 59928551710789) (lf 7305676339897124077576) (lf 59928551710789) (lf 59928551710789)) (lf 1957999)) (node (node (lf 647199) (lf 954865381221548043) (lf 647199) (lf 647199)) (node (lf 3959840803) (lf 8486529194683838267446) (lf 3959840803) (lf 3959840803)) (node (lf 15101206673) (lf 747674510937079820) (lf 15101206673) (lf 15101206673)) (lf 16712130743)) (node (node (lf 12282224791) (lf 1144040758518464614) (lf 12282224791) (lf 12282224791)) (node (lf 11732412989545260630046) (lf 9371981929517390020684) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 999920078253801626) (lf 891813891624452122) (lf 999920078253801626) (lf 999920078253801626)) (lf 3490077)) (node (node (lf 15100813465) (lf 900814488306352172) (lf 15100813465) (lf 15100813465)) (node (lf 125908377247941) (lf 134702925938750) (lf 125908377247941) (lf 125908377247941)) (node (lf 6913040483) (lf 891803992664358950) (lf 6913040483) (lf 6913040483)) (lf 3342687))) (node (node (node (lf 13221601413) (lf 954857684640038923) (lf 13221601413) (lf 13221601413)) (node (lf 97318390292621) (lf 1144026463994478644) (lf 97318390292621) (lf 97318390292621)) (node (lf 121510062301325) (lf 7305766411889671651336) (lf 121510062301325) (lf 121510062301325)) (lf 17114718415)) (node (node (lf 1187857) (lf 954873081494143048) (lf 1187857) (lf 1187857)) (node (lf 105015777091763) (lf 8265096210403906191418) (lf 105015777091763) (lf 105015777091763)) (node (lf 14295916741) (lf 7453376395475658784780) (lf 14295916741) (lf 14295916741)) (lf 1007675)) (node (node (lf 828750302635278472) (lf 981868287690702872) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12819341489) (lf 8412724223781565628506) (lf 12819341489) (lf 12819341489)) (node (lf 14832853197) (lf 7305658338692754096160) (lf 14832853197) (lf 14832853197)) (lf 3424565)) (node (node (lf 1351717) (lf 7379535393577343860780) (lf 1351717) (lf 1351717)) (node (lf 13893181639) (lf 7453115184498247565320) (lf 13893181639) (lf 13893181639)) (node (lf 107598678076771388835266596) (lf 936856486981271620) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3309935))) (node (node (node (lf 684626317392527492) (lf 116557292929076) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 7449485359) (lf 1117018059967332404) (lf 7449485359) (lf 7449485359)) (node (lf 14027448523) (lf 5682272791614206427148) (lf 14027448523) (lf 14027448523)) (lf 811059)) (node (node (lf 11879456905) (lf 1117004867103031372) (lf 11879456905) (lf 11879456905)) (node (lf 9076653868811560468630) (lf 9371864833728054919240) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1745049) (lf 828753600967917590) (lf 1745049) (lf 1745049)) (lf 140204243140798)) (node (node (lf 270349) (lf 8412553050711841521688) (lf 270349) (lf 270349)) (node (lf 5033746499) (lf 1103489669972656136) (lf 5033746499) (lf 5033746499)) (node (lf 140202833862875) (lf 747687705076613156) (lf 140202833862875) (lf 140202833862875)) (lf 3178821)) (node (node (lf 3154436131) (lf 9371864818334892130348) (lf 3154436131) (lf 3154436131)) (node (lf 57729796874249) (lf 7453178234893030866952) (lf 57729796874249) (lf 57729796874249)) (node (lf 131407143526599) (lf 999907975907491910) (lf 131407143526599) (lf 131407143526599)) (lf 3391869)))) (node (node (node (node (lf 77978150488493595035746308) (lf 83571943833624) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7046832137) (lf 1008906378532012084) (lf 7046832137) (lf 7046832137)) (node (lf 113813212455107) (lf 7674584199774221926408) (lf 113813212455107) (lf 113813212455107)) (lf 16040878283)) (node (node (lf 112709673787525) (lf 954863185889493046) (lf 112709673787525) (lf 112709673787525)) (node (lf 11879702701) (lf 9150503894947532996662) (lf 11879702701) (lf 11879702701)) (node (lf 123709085573325) (lf 7305631306099873546252) (lf 123709085573325) (lf 123709085573325)) (lf 2007269)) (node (node (lf 1237015) (lf 1117015860944044043) (lf 1237015) (lf 1237015)) (node (lf 855787295844221082) (lf 8486457149184428113996) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 104576584825608357357895706) (lf 7305649328194964455450) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3244303)) (node (node (lf 12819095703) (lf 9371900836136794882072) (lf 12819095703) (lf 12819095703)) (node (lf 55531042021381) (lf 134702523793446) (lf 55531042021381) (lf 55531042021381)) (node (lf 15101321437) (lf 7305703377987562766374) (lf 15101321437) (lf 15101321437)) (lf 3473749))) (node (node (node (lf 872488965) (lf 1035911486239457304) (lf 872488965) (lf 872488965)) (node (lf 1417261) (lf 981894675969933364) (lf 1417261) (lf 1417261)) (node (lf 100344237589254090412032012) (lf 7010555456314998652936) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 1958119)) (node (node (lf 1302673) (lf 1008908580441292858) (lf 1302673) (lf 1302673)) (node (lf 12282388627) (lf 7822320309438543102010) (lf 12282388627) (lf 12282388627)) (node (lf 6107586627) (lf 7305703363693911605260) (lf 6107586627) (lf 6107586627)) (lf 2023655)) (node (node (lf 1677910025) (lf 6862963498122637312024) (lf 1677910025) (lf 1677910025)) (node (lf 17114325179) (lf 9150566961834990714964) (lf 17114325179) (lf 17114325179)) (node (lf 6510321755) (lf 882790196339834906) (lf 6510321755) (lf 6510321755)) (lf 3309863)) (node (node (lf 2617548835) (lf 1008900880973856812) (lf 2617548835) (lf 2617548835)) (node (lf 8412670172896167502018) (lf 1103496271203270726) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15369789603) (lf 882806693846089776) (lf 15369789603) (lf 15369789603)) (lf 3490145))) (node (node (node (lf 73735) (lf 1026915282369413164) (lf 73735) (lf 73735)) (node (lf 103915728511141) (lf 1117009263874179124) (lf 103915728511141) (lf 103915728511141)) (node (lf 990904631520952460) (lf 7453367386077380771848) (lf 990904631520952460) (lf 990904631520952460)) (lf 15973613744)) (node (node (lf 5435957261) (lf 1035937874786959432) (lf 5435957261) (lf 5435957261)) (node (lf 105015777091735) (lf 8412697184591615311930) (lf 105015777091735) (lf 105015777091735)) (node (lf 1728711) (lf 909804097522712588) (lf 1728711) (lf 1728711)) (lf 2007261)) (node (node (lf 50031738740763) (lf 1116976278525083672) (lf 50031738740763) (lf 50031738740763)) (node (lf 12819243169) (lf 9371972930014716657754) (lf 12819243169) (lf 12819243169)) (node (lf 1008927827197329612) (lf 891813892027105312) (lf 1008927827197329612) (lf 1008927827197329612)) (lf 3408183)) (node (node (lf 3557072901) (lf 8412553061706957799468) (lf 3557072901) (lf 3557072901)) (node (lf 15503843527) (lf 5682272789415183171592) (lf 15503843527) (lf 15503843527)) (node (lf 134155788370084) (lf 1071965575314260038) (lf 134155788370084) (lf 134155788370084)) (lf 3391859))) (node (node (node (lf 900803498022609030) (lf 119856096297012) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 4228243495) (lf 1144050653250650164) (lf 4228243495) (lf 4228243495)) (node (lf 13893198023) (lf 7453160222693544607756) (lf 13893198023) (lf 13893198023)) (lf 2007267)) (node (node (lf 14027202705) (lf 1026937269984591883) (lf 14027202705) (lf 14027202705)) (node (lf 16711622809) (lf 8486457146985404858440) (lf 16711622809) (lf 16711622809)) (node (lf 2040009) (lf 7674728322658879438870) (lf 2040009) (lf 2040009)) (lf 3252619)) (node (node (lf 2214846487) (lf 7527172385566955733016) (lf 2214846487) (lf 2214846487)) (node (lf 13624713411) (lf 747674512212148236) (lf 13624713411) (lf 13624713411)) (node (lf 140202833862863) (lf 765702103586127908) (lf 140202833862863) (lf 140202833862863)) (lf 3260743)) (node (node (lf 88859811120685952352403462) (lf 8486457131592242069548) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13490512069) (lf 6125039683181291503624) (lf 13490512069) (lf 13490512069)) (lf 135805189808295) (lf 3506557)))) (node (node (node (node (lf 1335429) (lf 837753097467133963) (lf 1335429) (lf 1335429)) (node (lf 32438747504683) (lf 1144014369366392884) (lf 32438747504683) (lf 32438747504683)) (node (lf 13758980291) (lf 828753600028393480) (lf 13758980291) (lf 13758980291)) (lf 15973761226)) (node (node (lf 918813498284261508) (lf 1026920779927552054) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 11879686289) (lf 8412670160794827784246) (lf 11879686289) (lf 11879686289)) (node (lf 123709085556937) (lf 828752500785184780) (lf 123709085556937) (lf 123709085556937)) (lf 8121147495)) (node (node (lf 10256632915856673923078) (lf 1117018059967332363) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 1548475) (lf 8412697194487219961932) (lf 1548475) (lf 1548475)) (node (lf 122610379350219) (lf 7305658335394219212826) (lf 122610379350219) (lf 122610379350219)) (lf 3162391)) (node (node (lf 1318945) (lf 8412724187497681911832) (lf 1318945) (lf 1318945)) (node (lf 117111747289283) (lf 1103486374122078256) (lf 117111747289283) (lf 117111747289283)) (node (lf 15101321377) (lf 891813892429758502) (lf 15101321377) (lf 15101321377)) (lf 3391835))) (node (node (node (lf 2483134469) (lf 1143997877296545816) (lf 2483134469) (lf 2483134469)) (node (lf 59926403964965) (lf 1117002666804314164) (lf 59926403964965) (lf 59926403964965)) (node (lf 114912724082885) (lf 792708308187611144) (lf 114912724082885) (lf 114912724082885)) (lf 17114718439)) (node (node (lf 1433739) (lf 1035930178205564986) (lf 1433739) (lf 1433739)) (node (lf 1387172460461703204) (lf 9150485882748046737466) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 14295916691) (lf 891813890684928012) (lf 14295916691) (lf 14295916691)) (lf 1693419988264583272)) (node (node (lf 101715631349911) (lf 8043555118842196099096) (lf 101715631349911) (lf 101715631349911)) (node (lf 17114325167) (lf 9150593983432754987092) (lf 17114325167) (lf 17114325167)) (node (lf 6510321749) (lf 6125057710773940551712) (lf 6510321749) (lf 6510321749)) (lf 3309867)) (node (node (lf 11476967587) (lf 1144008871808237612) (lf 11476967587) (lf 11476967587)) (node (lf 8412670172895966150788) (lf 5682227753418909384712) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1859779) (lf 882802290967740464) (lf 1859779) (lf 1859779)) (lf 3424613))) (node (node (node (lf 1122439) (lf 1116987274916986924) (lf 1122439) (lf 1122439)) (node (lf 846773498580123812) (lf 1035947767908483124) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 6376005711) (lf 7453376393276635529224) (lf 6376005711) (lf 6376005711)) (lf 1007735)) (node (node (lf 3288604689) (lf 954875280248963148) (lf 3288604689) (lf 3288604689)) (node (lf 105015642841255) (lf 9150593969139103825978) (lf 105015642841255) (lf 105015642841255)) (node (lf 1826967) (lf 6051225692985136201750) (lf 1826967) (lf 1826967)) (lf 2089087)) (node (node (lf 120409073868947) (lf 7822239225953552613400) (lf 120409073868947) (lf 120409073868947)) (node (lf 12416589985) (lf 9371981942711529554020) (lf 12416589985) (lf 12416589985)) (node (lf 69825498701903) (lf 882793494874718240) (lf 69825498701903) (lf 69825498701903)) (lf 3391803)) (node (node (lf 125905692565637) (lf 8043681230626878980140) (lf 125905692565637) (lf 125905692565637)) (node (lf 57729259987013) (lf 7305586267904576503816) (lf 57729259987013) (lf 57729259987013)) (node (lf 61029942616135) (lf 7674737355146901635140) (lf 61029942616135) (lf 61029942616135)) (lf 3424633))) (node (node (node (lf 352267) (lf 125351036878859) (lf 352267) (lf 352267)) (node (lf 11879702695) (lf 7527172402059630149686) (lf 11879702695) (lf 11879702695)) (node (lf 16040714439) (lf 6125012663782550487052) (lf 16040714439) (lf 16040714439)) (lf 2023635)) (node (node (lf 10403111059) (lf 1117009263874179083) (lf 10403111059) (lf 10403111059)) (node (lf 11585104751532957909034) (lf 9150566955237920948296) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 16711950549) (lf 936831192845123606) (lf 16711950549) (lf 16711950549)) (lf 3449251)) (node (node (lf 4228112411) (lf 8412616101106624823320) (lf 4228112411) (lf 4228112411)) (node (lf 14161600707) (lf 1103472078725873686) (lf 14161600707) (lf 14161600707)) (node (lf 14967070879) (lf 792723701350400036) (lf 14967070879) (lf 14967070879)) (lf 3244363)) (node (node (lf 1035927981061849222) (lf 8412697176895033917484) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13490512009) (lf 7010483398720960593928) (lf 13490512009) (lf 13490512009)) (lf 1108016365720617126) (lf 3408255)))) (node (node (node (node (lf 1597575) (lf 918817895927611416) (lf 1597575) (lf 1597575)) (node (lf 102816082665643) (lf 981886979388424244) (lf 102816082665643) (lf 102816082665643)) (node (lf 8043708269824413548682) (lf 7453232278088559411208) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 7315693645)) (node (node (lf 253969) (lf 1116992772475125814) (lf 253969) (lf 253969)) (node (lf 3959857203) (lf 8412697182392592056374) (lf 3959857203) (lf 3959857203)) (node (lf 123709085556881) (lf 828753600296828940) (lf 123709085556881) (lf 123709085556881)) (lf 7986798647)) (node (node (lf 12282175639) (lf 1117019160485757030) (lf 12282175639) (lf 12282175639)) (node (lf 69823216705591) (lf 9150593979034708475980) (lf 69823216705591) (lf 69823216705591)) (node (lf 122610245001371) (lf 7453250302382673575962) (lf 122610245001371) (lf 122610245001371)) (lf 3293463)) (node (node (lf 10625756950164884619280) (lf 9150620972045170425880) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 125907840344261) (lf 134701986414640) (lf 125907840344261) (lf 125907840344261)) (node (lf 123709890896033) (lf 101166210678822) (lf 123709890896033) (lf 123709890896033)) (lf 3162463))) (node (node (node (lf 9463472261) (lf 837764092583575563) (lf 9463472261) (lf 9463472261)) (node (lf 11068532859376786292772) (lf 1008918473160097844) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 112713566560397) (lf 909828288926007304) (lf 112713566560397) (lf 112713566560397)) (lf 17114718383)) (node (node (lf 1433759) (lf 1144016569262653498) (lf 1433759) (lf 1433759)) (node (lf 65424633159703) (lf 8412634134196832010298) (lf 65424633159703) (lf 65424633159703)) (node (lf 14698569923) (lf 7231979437793722482700) (lf 14698569923) (lf 14698569923)) (lf 16712130745)) (node (node (lf 101715631349897) (lf 837753097467363352) (lf 101715631349897) (lf 101715631349897)) (node (lf 140200551833775) (lf 9371972926716181774420) (lf 140200551833775) (lf 140200551833775)) (node (lf 761941) (lf 6272640670563140157472) (lf 761941) (lf 761941)) (lf 3522861)) (node (node (lf 12013854883) (lf 7822239236948668891180) (lf 12013854883) (lf 12013854883)) (node (lf 98531217785703672605851654) (lf 6493884492663606050824) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 57731139018789) (lf 936845486496284720) (lf 57731139018789) (lf 57731139018789)) (lf 3457383))) (node (node (node (lf 1122313) (lf 102258474123275) (lf 1122313) (lf 1122313)) (node (lf 1433647) (lf 1035951066443415604) (lf 1433647) (lf 1433647)) (node (lf 7449731147) (lf 7674755336560062316552) (lf 7449731147) (lf 7449731147)) (lf 1007715)) (node (node (lf 10805715085) (lf 1026932874287022156) (lf 10805715085) (lf 10805715085)) (node (lf 9076653869361651925158) (lf 8043699260418551283784) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1108007568218308758) (lf 7674566193072293806102) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 14093884496544902398014)) (node (node (lf 981886983751221386) (lf 7527109335172172431384) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 104465954111648) (lf 1103473177297993736) (lf 104465954111648) (lf 104465954111648)) (node (lf 12913153249393756454942) (lf 6272640672762163413028) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3522875)) (node (node (lf 125355399856260) (lf 7822338316140471222316) (lf 125355399856260) (lf 125355399856260)) (node (lf 57729259986953) (lf 6272586614173472079880) (lf 57729259986953) (lf 57729259986953)) (node (lf 108203214782563847118798918) (lf 999906876395864132) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3539321))) (node (node (node (lf 1400971) (lf 136347495333899) (lf 1400971) (lf 1400971)) (node (lf 12819226795) (lf 8486403093894271664182) (lf 12819226795) (lf 12819226795)) (node (lf 53331750395977) (lf 7010456379322219577356) (lf 53331750395977) (lf 53331750395977)) (lf 1728691)) (node (node (lf 945853788618670227) (lf 1026940568519524363) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 105016045559979) (lf 8486529204579442917448) (lf 105016045559979) (lf 105016045559979)) (node (lf 16711852185) (lf 7010483408616565243930) (lf 16711852185) (lf 16711852185)) (lf 3178761)) (node (node (lf 6375858207) (lf 7822338305145354944536) (lf 6375858207) (lf 6375858207)) (node (lf 1613893) (lf 134702523744288) (lf 1613893) (lf 1613893)) (node (lf 17114587295) (lf 101166076461092) (lf 17114587295) (lf 17114587295)) (lf 3457357)) (node (node (lf 2617548809) (lf 9150611975841031946284) (lf 2617548809) (lf 2617548809)) (node (lf 14027399305) (lf 7674566185375712411656) (lf 14027399305) (lf 14027399305)) (lf 7047274597) (lf 100064886702087))))))
set_option maxRecDepth 524288 in
private def p27204 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1fa439246ed8fa21bb23b2c7e11d551d7e3b2875e8e971d943a5473f8eca1cfa394c7650e511ebe3d887ae8f371ec43cd47918f621e423c0c7b10f011c9e3d887268f731f2c3df477f8f961dfa3b9c7cb0ee51e9e3e587b88cd71fd433547638ec61f223d2c7630f4d1e263b187888c4b1e9431247c78f4a1f1a379c7e30de51bae3f186ea8d9b1fc436647e78fde1b323e6c7e70d991f0e3f686cc8f831fac366466b8f9a19aa312c7c30c491bce3e08624801f1bcc00746f18de2003a376c6ed001d1bae375800e9ddf037401f80669d1b1a2c7464e3b80fe38ea719c07f1c65107e040841e813b01ec04e409980f602622e7c68f0b9d07ce02d81f283f7016c0fd41f780b607da0fac05b03e907e602d81f8845b01fc1164dfd80fe37f21e8c05d07a104a602c812880d3015c034406f80ae01ba04bc07b012d025603d8094813701ec04d45d38d1e174a2e8c68f0ba1132e34884ca80d7015c03546c18d1a1b026f7c07d1bdd056e03e815a82b301f40ac415f80fa057a705c0411c15383e0218e0e9bd3016c6f44eed850e3a12775c059030604dc0944ee98b6e00b239ec7cb0e793b9e18d82569dcb1b54337861c992305840b28c909dc71e0c2444597830e165c0d54ee18b023b7e25c85289dbb18c437447618f4a1d8276dc6d306b11dee3b1877a9db301047174ed788da113276ac0f1025a0442769c029076d1f1603e818d1d911e8e0c180c48e2306d40ef40a981521c443e287a30abd38060218e009da3015c020806a9d9f11ac3274ecd8e2202a2765c0ef08d20312764c0ef1d8f11ac0624eb38ed21bfa385c0a91d661c2a762c76b0eeb1f8c3ba4ec380fe09d40624297852e0312760c0eb03553afe23d86529d7b0f8c2424ebb893a194a75cc59906b905de0bb807501ea0af43774eb78842121a75ac02f01153ace3f08783090d3ac607086529d5f128406247158e2a02a2089c04f0262044a703c5851c0d3ab638087869d571c2c05447cf8fd21f3c3354ea9852a0d72753c04f00660f940324ea58b0a122a395c0a90e56067a736c00f015239b437547378f4a1cda751c1b704b11dc63b187709d4301141258e9f836e0762386c70d0151381e054848b1c0e1c2a74ec27b0c953a6e14a82589d3305344c84e6980b639a210dc07704353a5e74982110e621f6a749c6851d251d5e3f487568e5b1c6c39642cd859a0d72384c7890ec61c22397c07b01c2094439746b98d723a5636687d50fd21f9a398c7cb0e611be637c87909cd309dc7344e938d2a1ae23cbc7e90f2d3a46313864c8faf1f643eb47138e2602a23c5c7e90f153a3e24e864e9d1b0a7c15b4e8b83160d0a744c5fb1bf53a1e152831f05f11fce3fa87f31ca91d56342829f05f21d543fa87d30d713a1623680c49ce703747394e818d160a7c74047018fa21c02741c05102251bbe02886ee9d030adc70e82f89cff1fd43aa4e7d81820d0a729c68b056e394c35c47078fc61c1a6ffc66b0d9a37fc3e646fd8d0a1bf472a46f58cd61bd43d947338fc61cca739c07b1ce51c3e38780a88edb1f443b64e7b810239e623380c49cef39dc0544e759cea02a238dc7d10e3539de38d87d10e1d39d6388871d02211bbe054870f0dde1c6c08c47178fc21c5a739c03f012939c614182e280cf015c03347698fc21da2736c7e30e191cae736872a9cdf02a438786ef0e36044a397c04501291bd63fa87cc83c71bd439741db83b6005c0f1415d80fa0572736c7e10e1539ae05780b1068539a60da81f280db015c0364e6780b60a0c0da81f49ccb1a5436e8e639be61ada730c0191cbf00ac0ec43fb80860fea37ec7f30dfa1f963f286cc9beb1a546fa47538c6e1b9237dc6fb0ea5397610082c09c3b38743aa41c1837e070434046f98df21f7272dc19706c1391629d8e449cb3047c1714e578d2e180435b4e558d2a3922729c7d50e8b1fa43a24e51855a00b2727ce1b005939360db804503b91b7e34e86de8e9b1fd43a64e4b8b0e1e2c3f487aa9c931b0c36f4e1d8fea1d0a3a3c6cd1c3a1d1a35dc6850d75391e2a386d49c8b066c2c44e438942193a3c6c7d90f19390635086e48f2b1fd43ca46f78dee1d441614e3f8fb21d1a71ec2990522031271dc27f045938e62a38419089538de2c387ad8fae1f643d645cd8d1e173271ac1b9036e0c4a719c1b7049208b2718c32f061d38be02b80e700cd38b618d8317139138161ba8e049c570c641894e2986361b52713c0b3018206aa712c05d0d5e0f42711c76f0e3b1f1438e4e218d0e172470fc6cd0f6e38763ec87ea9c3706e40dd86809c33192c329827b1c2f11e40624e158a961132709c453091138462aa858a826b03940c18135035504fe0728057027e019a707c0e500ae05041fe80688f3f1f843cf4e0d8a961142705c05701ce01aa704c4850ed2381e3f087829c0b0204237841e9c07167c36a45918b221b522c9c1870356164c36a43ed88d201741f6836d07a10fee02b80e907f601aa2ccc1870b3211ac2c04e0180ae03a41fd80689bff1fd43f24dfd837a08b26fdc6850d72170c3ea87b58fd21ed26fcc6cd0e7a1f2c3f645138a961b5222fc6c50ab6144c22f86da9bef14bc2864df58d721b746f9c7d31be31fd43f94def81fa056a6f6c6850c1a1af26f5c6850d321aea25bc4b5096e00b26f4c1bd04fa07ea35bc6850d6d) (q (ReplayFast.packedGroup 6 0x1e5c32a877d0eae3d1448982ff124a1a542a0853f0862238c47a8e3908321a44258839d0752148c70a86d5119a15444188607012a1adc07087d30c9e37c47c04f7f8a760bfc49286850d861ec27b3c78b0f6a17047b1c66509893d1672e87d50f2e3d1448686550d1e1b5472e87d50eae1e5c7a2890d1ec6238c7bf86550fa637c439282ff124a1a5434286c300ea01e403988310f6221440b48197093a168c2a886db0a1e189c48184191ecd3dfe32a85350a7e240c7bf88f49f0b12cc2654f638a8239743ea8f630f2e3d1448686551f071a3c36a4f638eae0bfc49286850d8620c47b187b09e8b39743ea87970efa3d1479fcf3f11e93e0631386da9e8b0bfc492807500f201cc7c08f451ea2240c2a284cb06fe0e8c1d388cd11c611fc2174f818a5a14bc29c890311c63dfe2598f7d874e132a7bdc11f1ef31acc26f4f778d660b821b8c67b0b9e1734024837107613dd61cf8f089ee70e9c2e84f71862e05627b7c4191e353db634886d49ed71acc08f82e09ed3089c7154f678c42244c7b2c5ab0c2d3d8e31188509ec3151c20c85229ebf16b42e64f5d8f5a1aea7adc5ab1eb30e8c2e64f5592063d462aa850e9e8b01d403c84ab096614444814f3b8f221f7435d4e5d85fe249468fc6950d7522d61bf85c0913316bc2d6802c90fb12e4292483180ea01dc18c8f4485ff0bfc48688078ad6201a14bc28f052d201e3188e868eab0c6436a47518a623cea393c63f018910c603c807308f6127447185410861195603a80790a5a150c2a48d1e85ff195436582ff100e1d74039872700ea05a40cd8831032e1d643a88e3f1eb2244c36986c9190a0c741978335116a22647aa82a510a20a541b082ef10fa24843aa82b70d32397268fc9031e7623d2642c6ab1e91201e17f86d30caa1b2c355880700ea01e403980771ea21b9c372855108f23d6c39187950a1e240c2a385190a2e15ec4718d1f190a188c1408f391d5221427adc6d30d9601d40398169032e0d7443e810d11ea15344718623052a21427acc2ff0caa1b2c355807500f2187c47185470a9a18c448188f50dca3cec3ce875f1ea10bfe32a86cb0d5601d403c807705fe22d47ac89130c3e188447188510c621b8c3728551063a0bec3ae879b0a1e240c71484190cde185a7acc2ff116a1a3c7aa8e2910a13d5632a86cb0d5601d403c80770c46238c2d586310c2e1b8c7aa86e485ff1aac7ac89130d1e1b542d586310c320bfc3724f598caa188442886310632089c36a866f0c313d5e11386189eab154418e841905f6240c3ae879b0a1d195629d86549ea71b3432b86ba9e8f16ac2e7465580ea01dc32a88b50d8e21f434587e5053e39fc17e46558caa240c341c6ab065e15d437346559e8e1b1403a80790caa1b5434186910fca23d43ca8f3a8cab1b1403a80790caa14443cd87e70d1621f27a8c07500ee0c7417d832f1169195603a80770caa19a43f28e7f05fa0c5c45a4f4f844e0c327a3c6ab1e8e22d47a6c32f1e913d2e14a864e9e8f1b1c355807500ee3d1c17d831d1e9318c43724f4780ea01e43ae875f0f361b34344865511ea14442a289029e8b22d443e8f43853e0bf27a0ce950d753cfe086887c9e7b11ac25380c49e7712b42884e8b84fe0c247454f3980f6037c0624f37802a076279ac5470a513cce02380969d8f061c0768ec6864f09941934f318d1e077a797c5b10c2d3cb613287131e571d841934f2980660f641df8f279d660192792c5430a96056c00a80969e4700fc04b4f218036056a2b9c5730972148a78fc18901ee056278ec6ab0dc904460bd82bd02213c6e25c85430ac6148a78cc18102b13c5e1ff806e9dd316e477445eb8bce17ac3404f158a96112a789c7f507613c461aa86d49e1f11a41e84f0d88ae1d92785c3510da9191e32386e29e1316ac2e64f078c62186a3d1c0590f453c1606184a89e070cb40624ec984f2064c7644e178326385a780c5b10c393bfe1b183bc9dfb18cc0624efb80920ec2776c18f00b23bb277cc7f50769385e1438e169def16ac30e4ef5853e0bda667c3fd00d9331e66385db199d1bc638e86f09de711a42544ef184aa1b5276ac1e100560eca396c72d1d053b2e00e81d89d7b153436a4eb59c360782755c47706da0f42752c04100cd3a1e35586e281eb05d407a8e829d03128c3294e658932194a6fbc1d9037618726face1f0b8d1fd61b983710d011fc60bc87648fdf1f9c3d785868fdb03b425442e58d660b9a16ec2dd0cf20b9208cc0f502311d5634c87548fd7035475e47e988ae3a920bbc26f02ed1bf636186fc8fc71b0c6fa47e182de3b523ecc05d1d95044e0b781128fa301cc75a47cd8d8e3a023e5c6c71d0d1f263618e648dbf1b0c36f4065809e0192287c6c50a1d142e362850a8b8b1a1c2e245c78d0e171a045c0730115087603b821c877f01541df440b80f2102a1dec05507790f0e02a83c2878301541e041ef80a607ba08cc051023104560288114822f014408b411180a20442204c07908110ade34582b6881b01e420646db8d861b6a17bc6c705ed144636285108a1b1b1428647bf8d8a37da17ec6c705f90bee36382fa85f31b1c17c46bd8d0a1af2262c68909891b7636186dc8b931a1c2e445c18d0e17022e1c6870b851d463ec87508f6f1f643db47b18fd21f323bec7e90ef91cee3f4873a8e4b) (ReplayFast.packedGroup 6 0xd5c1a5802303e61d7441e4c698a8214d446d4c1380f6004c03f802303be096a3aecc8719160bd43ae4bdf8b8622ce3d38748880b04fc66b8840827f209467c86f7016e008c09f888703e6218434c808100fe1014457853b1dee22cc30481cd1f4d2186040807f0c423bdc45944059f5e08bc03d801300461a442a486d5068a0d440ec886103962f7c64c8cfb114a022463482bd192508c620284071cd904fe1188023045e004c0ec813f016e008c0f9807f1abe304c6b482051add304e03e807f1a0e0d5c64a413f816e008c0f9807b00fe31ec09f8c7f182632741048d8906ae058c69f4c7f80f601fc0ff8cad177a0d5c0b18bf0827f004c09f8c8698f701fc03e8d13040234825efc07f00fa341c64a834d19c51f8e342831f0fc5226e44b831f123908c637b882519f2008c117808100f6004c03f823106963bdc30d81dd0c5e226c17a8bdf122b180c304891497bf330411a8d80913708bc011801303ba02dc0f9807b00fa217444b8609039a344242ec85d046a226c686485d98ce31dc15e8c7e8ebb01ec03e875d191508c642e86d3016e02d41188f9f06b908c6117807b0026008c1a68bdf05ea08c40ec8c9897bf08bc00980231a31217637b882519f2004c0118d0906ae04fc42e8bdf18f631d47988d7297bf02dc01181f300fe01f46898d1b04062f7a42ec85d034e0bc2656c1ff03fa3092118c235046232b26b9c3530da921761a9834d06ae02dc01181f3045e020403d801300fe076442e8d7305ea3bdc69c8c9890bb1b1c34288931f66217429d81cb1d371d1c7464d73845e004c01181d900fe338c7c18d389adb1f543a28e8c9a3331ec0ec8c749a13346403d807f00fa0d446b98d6d1a1231ee03d807d046a08c463d4d6d868a35b46434d73868a0d4411780130046076463a8c951adb0bd46454c99993208cc6b94d398396073443c4cfb810201ec24e844c8acf020403e85670a4d321e67d816519f601ec03f8161190d325603d807f192a058c69c4d19810201fc77248e1810201fc31088e099c735b467182bd1abd209627288249a0b020403e85451a092096177882490d73c6c448482590d62044086882490d7041c082886a99f31bdc45d8cf9029a241c68c854511f204344404d1991761bdc67c814d1f71342663c823b1a3531d603d807f00fa31d468382331a113416259852899f3341467c888103961f32682ccf9113e02dc011807d1a0a07cc44d81cb110134161178cff8026008c0ec4cf990ae335e74d8fa099ab01ec03f825a9137341415e8cd68ebb33e415e8cd502ce319a37bc0b7016a3ec444d8d1919fe0d0c0108fbd0d5604a4279889f120e0a9429a814d05f21d743cd86f70cb61a7c28689230aa218dc37146f79f62346444d80b5004204a4279889f054a02dc67f83431f7a1bdc4834fb99f6a241a67cc07b00fa33e40b38c769a330c7444d8fb1004202d409484d709e613743738d189f430c6c03d801300fe008c7148f3104b5346644f831f1255249e3e187a70b81226e7e28fb11f423ee4296808100fe3bac493889b0c35249e040807d029a3f0a44dc0b7004607cc03e889b063e3464317892691371a14363808100fe20f47d987c30f4e3bdc30e85b1112e226c2fd81cd11e9346630181ed1a3133ee03d807f00fa31e40b38cfa9f8b3a6c7d04fc39f8212e426b852a9f83242418f88909f7f004c01181de9d371b4c03d807f1d35238677b88e09f7b020403e84b90aea14aa7ddc6c70f613ee605b80b519fe3e7e1a18eeb810201fc7834cff8042322c775807b00fa3e7a645c07b00fa322c67f46f7821e1bda7d0cfb1004202d4094813d1f4204e47dc4fa189ba135c7da8fb1021e224415282c3063a0c7c373890885871a641614c8b82c20594645474f8eae1d3a67fcfa119fd3e8e3a58fa29f73053403d807d19fa059c63e42c385861aec37dc6fb0fbd1bde0a682f90dee1d627d9c08100fe18847d946fd8aa20c7c37e4fb78aaa14327dac08100fa3b7a7d9cef7112d3ec601080b50252139c7d7c8a9021a21827d6c31b052a0d82218c43109893eae36983609f5318c43274fa78d0a1adc3ea8fa58f6a1ec432f85c29f471f7c35b4fa182ce31fa7cfcd2502ca32ca7cec27d037a07d27cdc2771f293e660e181c50d013e5e3cb87ab0b113e560da81f4881b116c1b383c31d8a10327c9c20f1b3d3e46137817f0e1d3e3e06680d717713e360c5830902b13e2e0758f89830a03127c3c0eb1f03061c0624f7f84ea0914752c1b70459237e0728ea49193010403447f38fe61f4a460c8c911820e2446f48c9871a0e144644f559d2a37aa793cf2707793d163d787e69e7f01fc13f80c49cdf0144737429385260c6c04882589cef09840d8823104390efe23185d7077d21462378850822f05bc73b81169cbb0c2471d492589c213a41d8492181c20262489c32905560c32486c31f1bd637cc72449039be21b6a47ac5a70b85238e3d787fa8ff31e343fc42ff9e7e0bfc2728920919b0a04719485186ea0f421dcc68b0f850ebe1d78019077120c6023843f0cab0dbc1d844318f221f9a1cec5550a5e162217fc2ff0faa397217fc7971e8a244c17f892500ea01e41ce86cb0c3e238c21886550a8e3d5448644319e7e0e747a289130eae188442888311ed90e7617f89250d0a1b0c3d8839d0a6a240a1cecf7f121a))) (q (q (ReplayFast.packedGroup 6 0x316a495c3dd07b6319248ec3631e51244e02e805b00ae30746b282091b1d242e45982b692130c74173490191fa240402c8057120704b45e9490180b223f402b8bf491fb04cc0978cda91f702f40568e47095123e60978ce891e302ec05681aa8f53240c3d448e983fa30da2fbc05d00b618dc2fb48e787be33da470c4f311b52376318864c91b7139440748d980ba016c1ef88d1840e3692433c205180d203e433880e919b0aac17348bf840607fc6b848bb80ba016c45bc5a90be922be28d841e800b1c0c3b783dd077a001403248ad8c2618542f8432782e20c9a454c319061d229601f80dd00d122860218cce913f11dc1e8489b8c8616c42f84897887e1f1e1b7841e8ef31ab4372462d881618b43e38778823305d408c471380a205f4389489381be0252448c26903dd223e06e806a8ec7087439c87630c59222e18b8912910f221c0828889821a262a443c94b020e2932407c821021a203a433c107020a219a440c7d50f6a1702435c3170da9218631b86a90dc5217634b86b690b312c442bc6b30d01214e08f86b309e22102427c6ad066a1b9a420c4b90a46214426f483d830a3cfa412c3891ecd130e33284c30b8d20562d58ef7119a185a404c419089d1ffe2d485cc8ebb17f42d3861f0b8210b43c087ba8cab173c2e680490ca9159e3118089086b1f0c3bf84348a1714bc2aa850a880f0e541d2802c846b00547694231808e027210cc08100fe3c0210bc68b1d35078660b8d9507b2365a0a8c1ed1b3d053e2d483c90be9042e66b807a810b1a8c360407b810a042c45d8685110e2104430807b115e37ac0a787d50f621b0c77588be80f7021408588bb110e02dc01181f3027e210437b80b500f6125c452808918d632f464f86030c1a0af445b88a11966128c1a186370c95053e29b852f11523414456410b827e021e35286c0810b02142758085046a042c09f8857092e020403d807f00fa239c0448ef7010e205448340879232239c05b80b500f600940098d050a86159c47c83b7068624ac1c6831f197d02160858407027e1d743ff88e71a0a241c42b8809010201ec038801300fe008c03e8ef7123222040f081d31a16325c6be8d6b029e05440438085042e08641184815829a31f23ffcd05120e215c040807b002601fc011854d1dee186c48c844d0c9222040f0814d03a631d23aec10b080e1ffc42b8235027e1bdc05b80b5010201ec009807f004601f43ae844d0a8e241c0a68ef71dd624640ee834303e6073442e8ce28ebb020403f84991dee1d723a9c6a90ea51d7646888f910ae0094009802312320ed40ee83890eb91ffe09f810b080e020403f8ef711ce23e442b80250026008c48c83b703ba0e343aec1cd1af51ca60e685c8880f101c11a86f7016e02d405584f303563e7c3ae46f18de231c42118c6c8de310942148cee880f02dc01181f2846b042c11a889e84733d142c4423589ca13cc44781071029042e09f86f7010220f44128239112608d4435888f0a7e3ecc3ff86850d8e01ec038807f00fa053436687e50e521e543a88497111602242038c7918ce05a410c810b02061bc43f044978a9633ea11acd0511220534040807b002601fc03e8d1d18fa08d46fb8d0a84731bdc09f883d104a1a6424b8d05047223f42a4884f0c4633ec470484f9a0a15244258cfb18d1212e34286c71e8108e634280b700f601fc011807d0a6a053415286c71a3a31f466c82390d9a1d7c17c82bd03e6345237ec1a706c1125e41e88250d0a1b1c040807f092e23ac29f8ef712161884366874b109621d224bc83d027e213c040807b00fe01f44298ef7092e23c446c86210112150463e814d11d2159c29386fd11f5214e41e813f109e14fc24b82a50d321a14363808100f601fc03e861b0c3a189c33d85a50a52214c311808918fa18c43f2814d1f8224246f886dc892f020403f8ef700f600940098496909f20f4412884f0a96150c29682a50d321b1c342813f010201ec009807f00463bdc30e85a503ba214c0448d39192d214e47088d91bfe12b446d484f8a5a0a9434c86850d8e020403f88eb109e151c47e84ad1dee187448585a50c4237fa427c13f11ba0224475808100f60094009807f1dee242c1db838d19691e463c884c49097074c7464825827e212c427888f1a0a22440a684e70b0602d4055807d104a2052427c13f109614ec4278685107a1b1c3108f54909f020403f8ef70b0602e405a807d11e2341477589010b0224740a685551a51212e29d883d0d0a1b1c040807f1086212c34c86bb0faa1f4c3d88df10c423bac30d891d1136189c36e484b8a761a147d988970f621f5408386bd102a181c2788888909318bc3264843810201fc77b483d907a214c424853f054a1a643638685010201fc35d87d50f62213c421884b0f9e169430e484b810201f425584ad1e6a212a429c13f016e008c682884b03e620f437b80b7016a020403f807d029a336468a81ed057a214c69283430c6e186a412c1ab033633f2202c72d033d04fe37b882519f204fc2028cd7107a02dc01181f318f6216463f834506a61d7224bc44f089a125c1da4c7f9eda31fc42448598d321b1c342852d18fe2124682854d1096210c0a6884f0f621b343ea875f0d6e1f2c30188590c9a18dc429484f810201fc4274c7f821a20ea427c61f1dee213a63dccd7016e) (ReplayFast.packedGroup 6 0x3374078805b1a8e33dc05d801b19060564179834b1aa605ec13782bd02223cac38f4b73857e086c02e805b0406351a495c3e707ca35642228d5484ab160c495421b84aa0afc02e805b02ce086c6d28cc916e61cbc0ff8d8296e7017402d8da5040636ea10dc2bf00ba01641f38cf3057e0f9c02e805b1b4e0afc1f38b7302ce017410d8cca922713241d848d78a8e113210dc8d704aa0afc10d872f07ce01740ff8d848437006c05d815905e60f9c02e8913175e30cc10d84531bc52ebe0568011012e02ec00d815b0a8e017421f8baf0da930ce03c82031b71244e02e801b04c609bc1348db51f1a36aa10dc0ad00220254117816f01e204cc068805d009a1c3473a87330406244c0f486ef043636aa5b9c16100ba34ca46bc255057e017436988d70b46059c0b08c3307ce2dcc6994c3380ba33244008d3096e7158c64c48d791ae2dcc02e8c830da61b4415f8d7b1e16244a5b9c2bf00ba016c400816719462dcc1018cae96e71b4c3688f0a91af095415f813300ba016402b8dcb028e24ac4144801817602b400d801111ae025212ac2bf07a602f405d80ad00ba006c40084a904aa30cc5b986d50a8e056c6414c5b8e3603c43f081e90dd92dce02e816716e530ce05e80ad07a612a402e8445088e1b545d483e51761095612a805d00b630cc0b38ca298670afc02e8c7b040607fc1038c331b7a093c6c24c338da61b4402e8c0b1e1635d212ac255057d244e689805d122607fc6ba4801815a004469c8800984f166c36a4801857e059c4004c0b80223b2a400c05d00b6328c1038cca84ab02b4008809502c202ec02e805b0036095418c81591a1e07fc68b42bf80ae017461e82bf17f6059c4008bc492571614495480180ae01740568011012a08bc6058801184d302e02b805d00b22f5c0b780f1025a3a0c38c873300b6307405d801b04d206cc10d82f302b23302400c0ad0022025402d805d00ae30743778247181607f461946ef815a004412580948b2f01dc0d986ea857f017402b805917ae03c40a1805b00ba015c60e805917ae02ec056801b0b2e06ac62d8357069a16840be8c33188e316413180db057a115c0bb86ef17ca200415f8158860302ec00d830102b123b600f80110a9223b26bdc011003a3bc40ec4d718a0a35be2a684b1099535ae02e805717f22ffc1ea8bfa9ad3017402b8d69189a31641f08c5c9ad3343462a83d518c535961ea8c209abf2f241ea8bc2986b30c41ea8c349a7f017402d86af0be934361ed8d0c86d70f4c1b54bd597aa0f5c5ed4d39893a025a11dc23b011532562af87a50e410aee02680d102621ff44198c95057620da694c925095134963b58d218eea102a68ec7150f12122237cc6f90d79346e02e80590cf619d426f4d198cfe19e426f42bb85761f225d7cbaf07c62ea2459c8b30b91344e1448203122534463f98e9291db152c1d848d786320562466c0ad0022025a460c01f00221a4434783b48cd7317c2148bc886d7230446b838711d90da662183d718750afe35988cc85771774138870f0eda0f0c005836b06d21bbc15f82bb0d6e19ac3e940078ede1db438e870f000e3a0a686c3d718a1342e6f688329a1316a42e749118c02181c48848e991d2308a683c2031b79341643581589a0709c42ee862c88130d9c22d80bd017617542fb85810a0e10241e14cfb99f60f941ec8dcc99f7370c1ef8dc899c70f646e34c8f849e076263dc05d00b6365c1038dcc9257017402b892b18f630f41f38dcc9907320c6818165191d320e0b38161190531ee671812b18f624ac05d80ad026606ac67bc05d00b204bc66e4ce398f624ac23f848319c60f9c02e805b00b2004400e8da719e6050c0788d5b02261c6438381ff040636146de81d9045e09443e88cca99c70f8c1f3892b08fe0f4c470805d1066207c35e87d50fb61f4c3da87b91be2338c67b882c99f312c42a68f7c99ef37641d3850499d31abc45d4ce399d220bc67186270c6e20dc677c6950db533a634b85a70bc607fc2e24ce380ba016c66dc6af0b6217e2667c4190c2d32ce1a286d4822f0af4137811698f724ac02b805d18b632cc23e848318f604ac0a18bfb00ae017402c8bd702de03c402d8c1d1cde09bc1318c47069630ca660c16117c932ce02b805d00f201d462b8be50a3e326263dc05d1256015c05d80ad18f606ac5fd4c7b87a6238402e892b00ae141402c8bd708fe31741f08c4d025a20cc40f8607074e20b2495c3dd07b611f423f848308f60f4c47080bd0176016c02b892b188631b46118c7b0a0a04ac65985810c9632643708beb02ee312a63dc92b00ae0f6c1ee84e718da03c402d8c2308f602f405d864b11e231ac0b7812d18f632cc13785810dc2312a659c3db07ba015c636892b017602b46598c6b197f050c0d54cb382de141c07881611d062fac38c851f0eea32b463045f78d5217da204cec508112f3e0b08bce995b0d9c2044c9981763c8264bc16717dd325602682bd04de200408b4c938faa322e3a282b6990f0af473a4c7f98fe2ee40b28bdc98ff059c0b08bb698f739bc27387fc98eb31a461e4c7180ba015c61e83db188531b602e805900ae2f6c1ed8bd698d7017402b8c0107b62fea394c6210e51231608688c4920301644804c6987ba0f8c6e14c678dfe1da41de498b8d4e0bac360492b80ba015c4958de707ce)) (q (ReplayFast.packedGroup 6 0x116c1b3816f1d061c843b883c30bb6318a051c01d07a6007c00880a309ce0ec2051c3d3003a028c0f581e70286015c21f811104920c9e0b38bfe849307ac0f3814302ce31aa088c1eb0436015c5e483db1799028e21b8c3e803b07ac0f3814304360f4c05e80ad00ae23ec124801d0222028c254843b17c60f4c05e80ad095210ec02b83d7035f059c5e6419f8ce219b426f40a38256050c3778111014603c42ca84f9033e06bc1b583450d1e309a0d7c057087606bc2308167179506be02b81af02ce2efa0d7c0f100b6015c0b38bbb177a2f2a0cfc16f00b6015c60d8c3118a6098c06b84611cdd044602b8bf907ae2012051c0f107a6015c0d7836307ae044405380a30e5a3a0c38f8761064e0da40cf8c0086d3015c61b419f80b6015c0cf8c22864f015c625419f817a02ec056805700360af4193819f05e6160c0b3816102b212a421d8bb6835f03c41e980bd015a015c5fc8c3102de035c396819f0b06059c48084a8803b086c0f582490dde23ec0f38143025603c402d8057009a00742cd845b06ce044460d8bf918623114131816f01ae321a088c0f100b6015c026803d06d22fbc5f98bf704c605ec08882bd1cea1c647c786eb0b2e06bc5f88ea117d90da601e80f100b6015c026816f06d230bc60a8111057a09bc38c8e750dd6165c06581af184a2efc7508c0686d303c402d8057100630641328368900703c447c459b80ae200a00ec21b03d6092437781e7028604ac078805b00ae013400e859b17fa307c627816f06c600f463d86eb0b2e06bc6148c0d16be39740b08be696bf092c0b38bc68b37079c1a2859a91f305bc47c436982de0da2316c1d90ba1166e10d81e703d6092437788fb028604ac1e980bd015a015c316859b0952113c2a38c9918fd166e2cd84f916be1b525f1c16717852d7e02b868f16ce113c1b5462d88b603c402d80570c5a16546138b6b16b62d7c5b08bbd82fa23e2316c3d3017a02b425484470c59201602b8c008c5b015c31686d48ddf2ef403c80570dde10ec401cc4f07ae3182377c6ef07a602f405680570952200c27c8c27100a0e145b34bbd80e6015c5e183d717991bbe03a807300ee02ec02b801b0dde2edc5de830302b11bbe03a8079015a015c0088801012e10ec5f3424983d6086c02b86ef049201cc03a8d5f10022fa41ea8be284931bbc10d81eb18e2015c0f381431ad605bc09580f1009a31ec61a8c5104920d8c01e85968493015c0268c5118560d8c01e86eb035e303c1248c0a8ddf086c0f58c7100ae23ec0f381431ad605bc09580f1009a30d46288363007a328c63d85970dd6059c61581af1abe1bbc6074ca380ae01dc03a8c2b17d20ba4327835d0c623a2a63dc7191d0530d610d81eb00ae23ec61a81e7028635ac09580f104aa035c0b7840491f7086c0f581e711f635a2638c05b00ae359460d48fb82860f4c05e80ad00ae18b463886d30b3623ec2548c99088e31fa638c0570c5a3c2a5d5c15918fd18b65b683d716cd07ae316821b07be079c0a1805b1a9218b40f5821b07be0f640f381431756355c62dc3d3118230fc2218f0a975718b40f3821b0286080c5d54c3f817a02b400f8011095213e41d84bab87be3532316c1eb04360f7c1ec83d3017a02b4316859b0952110c2238c328c5b07ac10d83df07b2079c1e980bd015a2eac1018c3f0952108462d8ba9087631c43248ddb1bc2116c1b38d0284e309c43164c71975236da62dc3df07b230cc1e9820307be23040b38f0b196130fe00f801109f22ebc619849d076130ce0b38cc4975f02b40088d38975707ac10d83df07b20f4c276805b1756059c6534bab817a02b4254805b088a368a0f5c21b07be0f740f3805b03d636a410183d307b20f745d583df1e1636fa0f5c21b03ce0f7c1ee81431aba086c1ef83dd07a62ebc0f58be182ce33425d7c21b07ba0f6405d801b175e151c0ad81611a592f4e3c584c4975f086c1ec83dd015a004404b816719852eae4608baa922714ec2c6490188762f0a47cc26306d3035c73743018cee19fc17341e783ce24040958057043601641808bd307ba0da447c430180ae079c097812b12020da41808c4086d31684478430183ce04bc63841e780ae079c1808c7118810c0610d80570602079c1b4430180ae01640f38bd301e2016c60b8b630436244c2108437088630fc22d83671a421c640888baf187205d45f083010da92ebe0f3805700b223645e9491387a602f4056801f002234a20f3c21b07a602f4056805d07ba0f7c0f380c901a233ec6ea8cbd1aa211142d084a883d7007c00884491225079e10d83df07ba375402e8cfb07a6086c1ef80bd015a007c00881e71ba610dc69441e784360f7c02d8d9f040636cc02c8ceb01e200c4026807908b60d9c0f38719022237041a78d510fc205bc62d81eb0e1d079e02c8ceb00b6367c02686eb03d2079c73a816f02f635441a78dc0974705bc46cc0f11d050afe0be8e828437017415f88d919f60afc02e88d91746086c1e980bd017602b400d8dcd07ce372c2d084a90886111465b81651a0a349a5d4c0ad0022111404b48d9857e086c5b9835700ba016c46c8d071b4d23661f388d896e702ec05681430b4206aa495c92b07c60f946f2492b9bae0f9c6ec48cd87ca2ea210dc2bf00ba086c6a78b731a962ebc466805d1256356a5d7c05d00b2) (ReplayFast.packedGroup 6 0xb8a218c689086130960e98bd397a637aa60fc49d0b45306e24c864a98331a843714c0f88f63036313864e9817074c603c29d056d0dee015801906f510ce04484329807128c3254bff8d1a21aa5fec31705560ca41874bf99bf20902316c0890fce1e04219437b86f60dbc3164bf7893a2f42585c53f0a7615045854bf3808a025a5f8c541162121762fd885c97df095c12c8045012e038c32948db9ece236a486c46712192fb60e888f497cf1ab43734be39c562f76186818b02b52f5670f85c297a70a746494bd1852a194a5e7c6af0d012f2e18d890097931a143438a66977f05347a1449b893603125dec37b06de17325ddc39f0ffd2ee61708bb7831203dc0ad4bb58f5e16325d7c5a917550cee19d82e097571a8c2f84ba9895a142a5b9c4bd0d012d7e25e81251ef12bb609284bd01fd24962aa8d10923f189c32549118032077a486c4730c9d240634686d491f71eb435e48f99e86387474647f38fe61aea479c1d70ba123c63428689149d23b60c080c491cf1b0c3d888db8faa3a4a431c01110c523061fe814691770fcc66d48918d421b9a447c6c30d2a3d02440ce950d7921ee34a8699142d159e2a0856690b31a74486401d8bf60072002c0d50009054630181508ebb0e1c3ae440980a63e4211dc47b081100de01b823a90830f7c68648098a8e202241bc69110b109e613c8f8a906714bc7a847e981b21fa2377c52f1c2106fe0df86ee83d706340f547e180a21f823e8c0c90fa120be18b8e30807f00fc447482d84fa37f2414c07500ee3d0a413c47910430a04062481f8d861f0a405c1d3048120160da81f290070aac16f4801866a1de23fec5ff039a188447a476184ee07e2396c027002a077a377c2c903ed1a4e0da81f68b6b00241de459b81c6026a2cbc47903261b842c0442f83662242204c3dd1255101635885a90be10fae519810d15d90dae09d83ff11490da606e8f2283bb06dc0ee43278966149215dc5b5005909c634a8e630db5086e1a18317062507ae238851f0b01079e2db84170c2d05d635785f0817b06d40fd40bb844e095a056c27703e90176023809480b31db41de401f8c3e170200ec6970b4e220435b401b8a7210ba008c05900ae00440f3821b017602b400e801b003e32fc5e8401f87be016400f8b7319c1007e1ee8059017602b465f8cde8037004410d801f07be006c02c805c80370f641ef805900362ea4678401f8022016402b80bd00ae004402c821b003e015c02c8ba917a902f60b38bb480bb059c639401d8022086c00e805d07be168402c8ce107be0f6402c816719e201645d48c7280bb00742d0805900ae00445ac8bd1184e02f402e8bb4817b016402b8801179d017602c8057002200742d0816717a10076008801d00b2015c00fcc6d17b1007610d8011003701641ee88e68023086c00883d907ba0f7c00f8ddd03ce2dcc00e801f07a602f4056805d095235bc00d41118a9a132a02ec01104360f7c1ec801f1aae2ebc6194011803e00741e9805d0022006e4708504802302ec05680570036004425884cb0a9a15140d5815b012e31fa02ec01d09c2203a026c531095a131200fc04d07a600740f3821b017a02b402d8057022205d409781eb003e139402e827117de2ffc2ed891f12220e9c27084a884e31384478405d825e0f4c00f84c9118202ec05680570036004436a805d06a60c5c04b8baa80bb0f4c097801f098e017402c805708421abc27084df11e22ffc21b840917f9007e00f8011076a33a402d805703d609c42ed8c2116e62fba138c8f3021221ea0f5c05718c62dcc600417591c20074407801d0222013427088291a161f743d7891282230dfc00e83d3025a04442c181750a0a20cc68584c90faa1ed40f58cf9105a181c394880b04ab0c6c7b641eb822204b400e81751a161f743d787db0ee620cc342858307a61414263816f009a0dfc10d80bd015a017402d80590952207c29c85870aa2118468d84df1a7e1acc355882f106e180436183eb057636a20bac01d11b50446096801d105213ac096801d10520f4c0b7837f01e2086c00f8011106613841da88211d061c843d2817502221aec230855f0faa14c42568bd282eb1a4c34b88bb105d04461e9801d025a20cc2708821003e00441da88ed0ffa05bc026837f01e2086c02e805b0d761f543ed87d30f161dcc6f88111106e392436d862708c609cc66d8e6f105e03442eb83ea8223017402c86ab0ad622ec26f88410956209c29884c481471b6c6f986ba809b007400f8011009a04b412a8829124a007405183a7101d028e026812d003a0f4c12a8829003e004427083b4809b086c1ee801d009a086c1e981e711da028c4608d7281470f74635404d91e231aa00ec21b03ce07ac00e80a3009a050c09580f118d605bc06c8255080901360a1805702220c9c08883d3028604ac02b8c3f08420134324817502ce2ff46008c0308b60d9c2ed827084933d142c6417580b6015c64b404d80b6015c64b8035010603c402b816717e62ff47c7826308b60d9c124817502f62f745fb804d0ed60f0c2ed8c00809b015c026801b0b2e3e345f84249809a059c01a808300e603c402b801b1cea31ec15e859717ee2fc47c68c7e8223050c09580f100b6015c0888ba9178e2ee45dd807908b6316c47c8bbe8223050c09580f100b6015c62f8c2117fe)))) (q (q (q (ReplayFast.packedGroup 6 0x59467e4ffd8396073453342d583f207d416a81c09f333e641164ffb88e21f1a71dcf991c753db62a48f6c868f0d1c36a472b84ca1caa7fcc02f00c93c5e00a8f169fef0a9417c4ff5831a056278bc0290765376601580291bb109f60748f16837b06f413e81f29fe7119422c85869fe3014402982c499d3106479a4cdf850a07e232ccce90cb2337a674cce90d6d16ce2d98e511bed3fbe22984868b6716cc1e685f49f4f1a1c7d386590cae2f527f6c471083d3d562e68e5f086e3d522f9c5b10be53fae48686330c2d3fa60d0833306bd3f9e3138f4a91cf1a142a088e69d530c6c7544fe580923c827f1c0d301b62fa273cc18100fa03b473c4fe18356152c7884fdf82fa23627eec07f04fa03127edc45b06ce0ef20e2c22d038a185a09bc183026e06aa7ecc0e308ce10ec04b8019083d3f5e2d586189fab18c430c43278a8a0c9a7e9c5b11ead3f4629c87b09f9f100c30b4fcd853e0be27e5c2a5058123161ec8ddc80230044431880f89e2203a008c011101e13c44624fc9825e04b46004f4f852a1932796c3191e9d3c9e7ab8227196117b62f68e36800b11540024ba3825a2e8a595c53f165502ee18c80ba806f033401b4bf58a862fd25e4c68b1791045e02981169ceb014473a411382e23cb2003c051000d00ce1f1803300c9000e098800507ba1c74089800b00063c9a727c0411c9d31b63438c6c9f8f161c4718e489f4b1a1c7d245718ae2168a742c0ed1d091c9e31e872684f709ec7c34fc586720cdc0624fc38aaa1b7a7e0c88b065209141ae4fbd808601b22fcc619105a17e27dcc07d010214a27dbc8511e1e112a7d9c12505c5398e7288e6285a30b443404fb18cfe3dda689c63b0ca1330e6898cc29f4316b41cd85cc9f3f174c2e785ad07613d562d586551ea9198e33185370a7a2b827c8c46709513e3e2d785ce9aab1acc6aa4f8b94960134529478d8f1a2ea262dc63504ea193a5fac56310f9240e62d8a490a6628ea47ec8fd12062fd20e7c1cf1d193df6317861896e71abc5b94f559da63d1a7a9c07d00fe0c4a790c0811e410c3e0c9830e9ea314dc2c64f459ca2215e25c88569dc33b84293427584ea09ec30c4f418b5634243178f7f0c313cde13a822c9abf02bc6af4e598b56173c72c8f2b809217326b5c67d037235aa794c18901ee04a2791c0271e6d3c861b7802c9e371a144734f0383da2cd2780c29504b90de61bc841e91e31a2c4784ef1823e37dc7bb8ee5850607d276ac47507a13b4e2d58f650c3a06dc72f4ecb9e1e227c3284ea18ca639743264e9d8d6239443404de18c062c1a45fcde1181222fc6b14e9b8396084274ac1cb1d193a261ed83e7187939b626684d51c35398e3598b729cbf187431a822c9cb316ac30e8e9f0b9d39461568e589c232d7c72888369bc338446f04e5d88da12a272cc2af0059392e23584a89c6f0a140fa4d658d2a3592051c695014538c629c847f0b19387609c883d05b9384610481fd182d36ce6218db30406367a6ffc6b3097a0abc3404dfd8aa209c20cac11d032937de3598e589be72b347468a509bc7047c16e4de19b1a22fc6164dd9856a1fd26ebc1271ef136f66de8d8d040e30b21bec4bb06f9374e6b68e929b7f15b409384de9a371adc7498d1a9b7b08141078c169b770cac7814ceb8d5e17ca572c8b3056d21860e98cea8e530e34394456b8ad62182394c38915c91ba61c3860b0e51127e2b786e8891f127c24780c49b7338f41b04cdf99be170a15dc6af0d0216cc15d4db5872e132a6d5c0491da936a6334850c8f6f18843db4d7b81b21c2a3f9c6950fe51ede34381d30f821edc71f82b70cce35ec265423f851208fa6d2c4bb0b662f3a6c7c5551325362631b88610c9a3b243254d8383a635f2639c1d318e535f60e889b68cb7196c3df4d7b86fe171a3d4c7a90b1135d629b852f15d1126e0f685e0891b123424d4d2d8f1a34b26b9c0e500dd35ae2e68d69809207626b2c6bb1be61b726afc0c109510f1625d83c506f9223e342888e9aab12ec3404d53870a11fc725804c8f1b1e643c6804c9a9f101c2e64d4b8092397c1d84d478f621fdc36d4d3f85d23daa0bac3c902e934e61c2804c9a6338dc35d4d2d895a1efa694c11f05c9200e19488029a0f005c01583b08cc72b7429c8aea8cbb341c3a582b70cc619747a04d27895a3eda041c2150106090268dc69714d9206e008881a9a2f342c1864aab8d2a1a6434b8aaa91031a144404d138a7214bc51e4d0f861e0c4403f8d0a9a1b01f403f83109a170ac4159802c9a0f1f7c7a94d03865e1b9a401c6b3100533ee0e582b699ef071c7294cf39c360762678c1cb180d08e60cd823899d73a4c674cdfb0faa199c6454cdf8cba242a66ec6210039336e13b864c998b038404a4b498a7614d45a44cc3947e14cc5294cc18a7614d45294cbf8d2215344354cb788fe161a35cc6850d7132c633e830c995f0aac41b4ca38b5e07542e74c998a76298258fc5410a762c7a64bc4e713352c7629d85411639324e29d8541147d321e2a284b30092132a63dcb330ffa27aa639ce3f180d2cae29a853b165531c671b8e9298db18843d847918f221eea635c5310a7a2c5a62dc5310a7a28f2629c049076931161c68f66987f041c4a84c378b4e1a5c7444c358d2e284a619c53b166930c60828988985f3a743294c298d62) (ReplayFast.packedGroup 6 0x231c46588c30d360e3430f86db1ece1fda08cc5770ca6192c31988e11c7900963258633185e194c4708bcf004a04640c684e5018a0a5c07084eb03d6160446b8bc4823313ac27988e10c9618cc6178653004a3e1c1bf80990c5e189c2a88bcf0232165c2728177037e078c36d87f703221d144c58ea914f227546788a2c83c72bcc57c804d0f261d2c4c58ea9150627746788a38837f06bc583869f13162a0a0d7c69b0d3a262c53f41918fee1e2c0268109145d05de4bc897112fa25cc34d86db0ff2013208cc64b11a2009432586330ca6238434684c90a8e14541d786a50aee3d1c2d58681052e35aa04cc65312562f5c3258c2f0ca618bc2698191125602640bb83df07b606bc0c9818d18922fa427281bf1842176c13782bd02321c7c39081e30ee210bc0f78c2b001a184c1e1845b18bd06be325862f09a6064404c817707b60f7c329892b004a18cc61788e1179e1a3427280c5052e06fc0708c210bb613ac60c85810092141c7a3840d075e106462f409989ae134c0c8809907be0f6c5ec409989ae134c0c8809907ba2f6a0bbc8e10c9618cc617865309a6064449580251f0e02641ee8c0102ee312c70b80e1035d05de325862f09a6064404c83dd1256194c6178177057a308c5fd8c4282ef134c0c8809907ba310c329864b0c5e134c0c888e10c6630bc49580251f0e02641ee8c0102de036422a805517f6308c137817717d6063406280e1179a01cc387871b0fc10266470864b0c6630bc329892b004a3e1c3468d5d1baa2f8470c8e17031a34d40b18cd1008e02625f0c6530c9623843198c2f125600947c38d5d01c22f82495c4d3032224ac4208be51bba0f646314be587ba0f5462a492b8ca6134c0c8824d125637541ea8dc892570f5c1ed8dc6849b039c0a2806e83230644470864b0c6630bc329824d18ba24ac5f28025018a03846658f8702ce356a60ccc191e8e39b40ec4c19875e0ed41b78e1511ae1602012c013004a210c82a4be58322093462e892b0c9618bc61786530d1a064c0c3818d1a6637345fd8da717ca07fc0248d8497f71a340df84c705a92f966ad8be502c6332a5f2c0af01333aa47858449013109360c8865301ce01bc0a28dcc8323194c0c88373049a2f5e07386a7808601aa126c14504990dce073806e849b370c1f08dca832323843258633185e194c18a8f870c5e2f3c1268c5917f60f84626837309d603642c0818d09ca2f940df8c1d0322114c62b88970d4d0dce5e786530c9630bc319862f18b223847c38bfb06e6234428f818d052e386407084e5089a2f1672c83ae91a33b7c20c860f09ca163e32a83ae86e70364264858f06e606fc62b8c1d08a606442a38519075e2f947a3872f0d4f058c5e241918b02165c0c8818d188e2f5c0bb8be4849b192c61786530c5e1a3449583e7049a1b5426481bf11a10dce21e85171ff509361f3892b09ca1b4c470864b0c6630bc32983151f0e356435383af191e0ed41b9836f089a18741268c18991f011c0b38cc898330ebc1da836f198a1132353c68d1e8e01243538653191e3d1a353ce6d1e8d06fe7cd8f47037e07ec00b802b076906fe34686a70d8207d40df80171df12f3e77588e1183124562588bce862b210c48a4311810201fc03e8311062a1b4c33f8528922b01fc67e891504313b8605c80b5010201f47704f53862e3d4a6b0c31b062e01ea613c3df1255301661386529247081c107820d1ac124663b68fda8433210c82b82191232262c4914919a0ae17fc4c5891890cf219c60250579dd602dc05a807f00fa409433e821b20a5415627283b4a0a7042c03f807d062e0c42828c4b90a55413e29d853f158d413601484bf1e6a3fd4291504b8d964126304900ea08f00b40ab8d0e9c5716ac014822705663d5c77b8e2b08e6055c20f48f3875a23ca822c227063202ec12d80e1012d410e2ba8e86a08314ec3d8503f848e39ca81ed03d149d255e49e810d12ad17b60da85eca07b0e34522503b8f6a322e64586670b8940e630f8658822b03c408a50378d323e8c6035035887e3cca819ca5d039a26ba818c1d1039627ea817c667056d40b64c6810d129d3ace7598fda8c6f188431b502b844e222a704c4551c123f6a814c4451e65409e0bd88d8924f169c493403381aa00ca2bec57d0c8d409603f80810c39408e060846b1c311bde33986d11ea61bda810c27b0c95407e2528652a03b18ec326501b8d620b9a80cc5b10c31405e0e88dd2a02b1534480449b8d3e126a60cc6310c963064326501399be40463b0864c8d530604760463783a619621e4c6370d520f242f8500f83a21962806c6411001402e07281aa9cc7398c016427b88f209ea7e5c6ab0afe1b9a37dc31f0d32180c6bb86fb1d25236e1c2853d0c3e181c46d430f831a0c3a6c8c4b906f135de0f68fca91d335dc4748c109aef364410181ff1aed36466b382091b21218634a862110c140267f483350ef20d7c0d287269c831a442a286d4983330647648e4099df155467750078da60962802c9cf03a226927bec31f054a0bda680c6890d16251267ec5b11ef931f66808cfd18f9400e24e8f14a00318bc7974fff80fe0a047424d0182ce31f2646c17101b21c5232dc5551be21e5432d86da803f0e1c00f4c898d1214fc3d84c81990205940b08c8c990332040b38d0098fb32240b08c7c99fb)) (q (ReplayFast.packedGroup 6 0x1ada4b2c10512c939c6082895c8c7711cc20f41f183e218ec675471f9ce217320f1c1e30e3e0414528506d8c8a3cba738c89903ae174a331c1f11bc502de05b8e510cc529d6502810d14e930fe514810d1599198e3598e710cc5261e61f8987021a251a835d06b20c3418449f506b820a041c50e502da05a041c0828a4e95af14ec56b50698a762ce221acc890f561a241c2847f0b1a059c21a4ce19f923382833c67d038122b64568cfca0cb3e740d75063a09a29a2589c10d16254186086810512c109be0868ac884d709bc1358d8aa09b043459f50438c62410a0acc1590a5140be07d815e988b187c622501781da40ba5f2c3db17c9245634889149ff3105482647538c12405a2fbc5f70ea53e4e1018f92995b116c6564fe987e641821b2c42306c9233e22a88ce9c9b092c7264db58a9a36d27eec0c91ff13f0614a8ee680b7016c7ee4f0185d23fa22bec6ab0af9393e071902880af015c7274e1d8286387232ec68b0cb9044e06b81129b130c6c7e0480b8c42202a2fbc5f71b11354e29b8d529b7f0c6c7804d278d6636fa298c5311a4d0dde1b68377099541862348f96992b325446c48218c2e187423b8820a00f076c0ef81b7200d417e06f8f32a0bb1a143458a58812f037c04b45ef90a2133c2f78ceaa0b710fc1b443bf87ae0efa63acc751b95416614181f89aef23ec722469f8d3e35da82bc299203d3f1e23d8bd0975f15547e348b7852a377478046a38d462ebc45b8d0920ab0a1440250539f3a0c32333c6670581311629e8c44a083169c24d502f88da2f32810c6870bfa169c30f8e1f003d307e2a58c1e9ff70e9c3ff4eb5990e3ad260ac31b18293fbe15580fb1e3137e62bc8646848702242a08df904850ad607c82b49fc3188c820439f873e17327e9d0210ca53e5e2d087ec83830b841718283038104c66a18ce70262305a7c4c28303f536a62aa8e448dcf36a43734f8186520aac7b54d03865e36a46814f5583a2392a623cf1d0c320c746234f218d8e0a943e748538a8e214a786c5751dfb12e47b0448788aa121a725c68b0f861b343d3874b1c953b3e31081d30f6a1d14725d02f0b85381e27984ef12b937ee5f4867b19d135b66b68d1e9bbb076c75181de9a9f3ba430e4cb78a7232da001c455000531c633e82af055a353a572c29f15c9155e0758fe088fb11f42ab8c7097c316ac5f485d3101201141258be09b873f147e587269b530d6c1ac827b0dc9314672a87f70eae1e5c6d482f882b305640af818d0a45313e6288425189d33b63788cec9b6728ac1c68a2c9b63037c04d4daf8b56173c2e680491d3d200631888009b5b119c20f4d85863639026bac60916051ea62aa87a89ad3188c30f89f69abb2c6431189f8912f14bc2aa8f970a19096e30e825b08e6225a6adc02b045a0a040f34d5988323c1a69ac5b917d130b66168db107c636ba699c04100d934ae113831904b533460e8829f1ca533267a380491e11331652a89ad0ffa295a647d00119fa3814456433b82360aac19d4c5f8c5e3f4a62bc6351df9312e1d481109893197c6fd4c47842a0bda17acdc11b5a0bd46954c3f820e04145244c2b810211c47c04c21862e0d6a60ec1812015306671b8618982b0a541ac462d8c4618b25fcc623011215045fc4c098c4e3f5a600ccf114951d1e3a38cf097f7089c30e4be9883218725f0c09501c638e25ecc53f0a762cda16fc67d0cea0b7a5ebc45702fe1d925e6c2871f112f1606c8f0c960f06d47cd81db1ad21ffa4f3c0471e41263e15581588ac316142b041c1838207d249ac2d710ad24ae02180669247160c24245ef8bd217bc34048e98dc619d430b48cb82e6232a470c76d0f0e1fa246ac48508423814468c5070abd001e00383bc919f0f5477f436588a60d9420548cb88ae381a463c07704d61c3a461c0db0915219e23183c08ec709b43b147f9818a1c9c76786468f27188430f89e689b313643c947e19bd62aa23c9c4cf0d011c7e0f1898e8cc739447bb459f8b3e04142f9c1071355167e49a810d12590efe1b183be8b331c6c5d1459188463fba28cc709090d145e1f28ba48a2b0dbc1da442f8d46103631785f2878739bc00382d580160ef215ec20d1afe367c0ff8c42841b08341038201181108366b1820d182d086e2cf87ec843336f46d941e3821a30fa04ccd6b03b500965e780250d1a078c2c886a50daa1334360846b11c2262c10c864d1e9e03bc1a580990522392c21c86170c3619f418781c484331a342c886a50daa11ac31a8649043215dc28c85470fda0d741a1821b0a2e0af210dc67d0c22086a15ec681060a187210cc5990b2e0d720f7c5811dc203120f1c6a50d821a340f183510c9a18d431784cd05a9078e01286a50d8207bc1a881e283df051413e41e38c9a0094272868d035e39b418b831b03b616ac7aa41bf81f605620d7c8e9035e248c43341af91d2082c10682011829064613a81778c6a193208cc6c30d8e2ae2012c4eb004902664c590531c79009604c855109e613940128bcf02322bcc083897c8233192c317862702ee046408389748233192c31786271aea04644bc89730d3612b436d87f70ff61e5c3d787bf02c2162208cc119035e1b6a0bbcaef15d625c434d86db02331fec3d78e44804b13940128f090132192c31786270aa22f3c35a8e390cc6046410c88cf11aa) (ReplayFast.packedGroup 6 0x1ce40d9853f0a762baa0d9c17d023231b40d987350e363a0c09585048e731d5c7be82150f96189c57a84b919fa420484184de8abf347c3ea87571efa1f2c0a68149054a1f4c3a68699063e0b0442c8d6508ca0b0c0be85510b060fac2af854310f9157e08c90a918da06cc2af87a50e713bd6557810d14312c0e29881610739277653e86991bbe046458190a721762bf429d8ef50d22187c3108ae713ba42f62a68e28a177377c27c897d020a28e2853cddf214d38ee2568e3aa1731abc6474ef58c121ae2612c31f1a3e1f543ab8a2f1ada309477a81c713ae42d610a8fc094fb377c5418a7d216a29c236fc31f1be239fc36f85511fee052419350b7837a33aa85ac753140d42a629f853515d1191632186450189226e321889b08de3cba3fccf49066e0ce431886910a9a390c1a387f88a3b18c428e8f489c870a647214fd39d8e3f4a3a7c74f05ed374635590a8989f14ec35c4af5829a2bd257fc60315fd147628e8c4e9b8f1ab417486e692e70c9c4b94a7b8a7629ea6e2c53b156503fe07f8c4b005932e629a8ab0978f150429d8ae0901f371c4078425084632d2407cdc5085632e2335c80f0cd6108c2158bc69b8f32ec6e884291b8d42ce53889c7184a2862858c18f09bd42be1978c84893f0a6424f4e039d52380c5e850ad8532370e2be8dc2893f38f4393849e904f038404d40118022209a476c01111d92d560088b54897f004425f4be580222f92637c01118dd41c600890708e3f004438f42d180220b4205bc011016d20860088820a02f004480b46e780221b9a7e9c0111fa5353e0088d4e98e300446384c2b802230aa15dc011057516ce00885b298af004462b4dc38022370a73dc0111cf5279e00889e69fcb00447f24bcd80222f323fcc0110ff13a760088e9ca08f00448234899802222620f7c01103dd408e0089022a01300448044fff80223ffa68bc0111a2d3f160088fc49d0b00447424e79802239e2393c0110e4d09ee008827a9e8b00447a24dbb802236ea708c0111c2138760088e1c891f00442474e5180223942246c011091936e60088db89a1700446854d0f8022343a203c011080d20f6008883c9d8700447614f8780223e1a79fc0111e7d09e60088278852f004414b4f3980223ce279ec0111e793b1e0088ec69c2f004470b47c580221f1271ec0111c7938660088e18818b0044062402d802200b225bc011096d42a63188227189e1b8a801c10d020e2502790c38d12dd213e31884191ab2333c0e2867504fe3d222bac575109d19de0088cd7052a18c4757864f1c52128424884391f8a19dc30b4eaf80223bac318866d0cde0a547a486e31faa3fac327819304fe3aba2fcc5b10bf13c1e20190029d93085430c4e3b9e4216f4026451d84fe071428e8e3a989f3c1c6278fd48c8f18c446e86470c95377e0088eeb0afa370c14c88dc91d30044318864b11ba3bac47486171d9219de33a8f488c8f004435687791d921b8a28ec67706f214743234ddb86360d82697cddf1bb6142469750998a8a21aa604c0110b56106430e822b181212fc1d58f089813004420c85ab0c3a08ac67490ab21320c0c1d58399208d04663618c0902321b1457c90a90a8a1a4443550a7a14e2bca84cc01119d205547b084190a8e400c71c84a12132315c114861aa157004467481571ec210641848d4f0c36385c250808f11ad42a660486c321522bca658c22719622fea854cc090d86429a118c3ad0995027604e8231008a174a853c10d14711ca6578872916013d363408ee980223ba2627c5b71fd930263558f4d0231224610a8c0890c715d4448411982321b1c36290431561206e184815c901f313c5e14011901e218c0828011101e139c40d480f89c6203a852c5430da9428e2a28f84a1430c7483b509f88aa0ef284ec09f00c9379629a8fba9a07333c33d8f6098bb08ac189430b8d020c2c7cc4be5862e0cbc6868d0296ab3f143734b0597ca2d543058b0497cb18142ff8b00918b08ec63188c51bc908ee11d8be518b9426e152829f141d426624884a103dd40ce80981ed184540c62d781b50b9d370e6e18fc51e393c5618d825c9cc740c48194d579e2a0da267acd5702c234ba476c07d11d932f665e81671aa10f0e3688360801311bc6c8400787860024003451d8a3a11c41bc4ced86320c32384c453084a1214384808a98df355473144bf898212fc01646f18de233b4637842b19e9425e22c848aa12b3e7471b8fd703bd424e0b38cbca12301040ef4f5797f611cc7ab508f808a077a56dc4a70c9d09a636186c715b506ce0d98269043942362dc82250c31422e18c9089844e0962413c07f104d1fc603a87f0860f062c18381be961f2b8c58783891641421e3488ebca10b0c5c186508390a2186a6bec1cd1af9420633a861897e314fc5f842d19ca20b4283fc18f03060d6a762c07704c21c3a654c07700e632a2656ccad1d8a3f6a83ec54b093a194c22680e100b91c7e38f8ca3080d112e1138fd680bb113402e844aa0f741ec591862313fd41ee310861f13c91bd600f85a70de941e623987c6803f17f42d3801e9aa715546a950778d36155472447bf8d8a1b1c50f40fd82be05745db80fd005203041e884de85f31d5c3cb82f90cd21efa83ac18d02b941ce3178c1aa05f40bc0ae818b1ed541c6728802d0b7220da837c6970c06))) (q (q (ReplayFast.packedGroup 6 0x2a521b8c1a306e11e9618b87a4989b14ec29f8b32961f0e145874c2f81be0962610cc211d41309e0a688f8984b0a2475f4c2181c60962420cc27108231341f08c5897e73a2462083df1b952bee57d8652960f038c5f941bf896215142918529184215dc0df46dd9abe0d0a31fc535162d12fe34a86dc82a712fc0a98f348c73425412b45f1834a36e22b4c35906b6068471e44c78d1e172c26341f19f3a07c2226c0910899155e29f853b149502de79380b6880b0ba4778433f867e18fc3bc43c7874e173219dc6c3048507c60fa827704ad070633e8f6a816f0cec0f88315016e053e60c871e816f070419d80b703e2128c82b8f75029e0f1c6178315018a068c7a38e591cc2107c2a18370829f3a043588d09160e053a1b8c5690b4507c605b84e103e10b863018ae283e302dc1708bf703e235d419d868f06363f447088e0283e30cec1b885a9214e10140f88652880b0cec3ff836d080a18e418a8d27052d0b8619d80b70d1e0b8408f81270aae17c40158c248be30cec34780b705c2047c09385f10aaf135c2ab4c25803207647cf45f18b56429a170c33b016e17c46ba8cdb1e8e012461286530d661a3c0ec8e611ad639641d88e1b05c210f426683570b45336e35985cd0ba640747088e90984b127424a83710b2a3de41e883ed1ebd17c665c81f18b5207c435985f1062a12742538371214e03141e68d2698331a3c2d58dfe96bf064c2c044019f3a306205bd0a9067602dc6128b5f078f124c1e386b317a23c8c730908109a210025afc33b1f1e124c06080b3062a0f1c70c8b5e880f07d471b8cda88031a3c18a8e1b00ae101c2004f8f862a174c7c78406984b1acc854833b016e0c546388f4721762f4438f8ca320a6309409282e6a1770cec05b90a91e8e415c35983151cc242040938e3d02ee0312840c31518e242041708c2521670d2c329411b85d20ccc08d82dca1530cec05b8d050ffe0e9468486b103b240c40a750a78b9a3bec2e744c7898e1a0284acbf304b1420e72888369ee316ac34041c19e8e0cea05bc33b1ee202dc6ba86b5062a14147d086b303823d1c7089081024a429c0249070a1030c5474885cd0092394484182e69d2319f48404e11863a0d2c7488d6483831acc19d8fa1062a3f440e0812509ae136c84a90a70092172c70850a79e120cea0e0c2e11ad607027b8c0b706760ba47e88f70a03b19f480e5095862a174c2e783ad1131070634785d30b9e131c33e867503813dc61748f711fef19f47fb508f9a663ef42e95083a0624252840c5af05ce414e71b8f9b0c99407633a82e087330e642e64ff79ad6173a7e8cfad062a24d67a78bd1202e3052170c2e3126a0b827b8cef1206237da6f0c4a1092203126bac60d1bc124d68188ee4816f1ad405b833a8b672f4418d84431f0502de3ff8d09009216a43478315016e16cc2828fa109623a722d9c4e71a120ba435883150ffe01242d985a90be21a3c1d88371079a3dec49a865317a22c1a49acd5f1d0624d42c040b78d6216a42f887ff1a1201241d383990a0a0c5472882e9023e3dac05b8333018a12846ba49839306022449c4f27862a191a425c62110953c5e30f8fd09a530aac6944ef5862a3bd2694d0531a513bd614b86529697180c5a54eb588da192425288ed06b9371e2a08b0c9137182444d4aff9d8e3aa219dcaff0676138c3f94aff95fe18244434b57936204344f64aff89e20cec3f9489b8c062d5a3f9c6090c1a2bfa0e2c1c50c350cee3f98dc705d21ac419d889a9d0712a43f680ef06bd35d618a8e3d0ca517c631c83cf0be11fce35a87f31aea32e424c849d0a0935d63588cb91b8e2ff44458d75094e1254741840c9aeb371c65c86b11aea357c44dc315113618bc71e864c9aeb222c5fe832905561ac424984a51d060b9c0938d749d07016c0aa8c8e9b8f1ac467e862f081a3d3c4164d7589260c545dc8e3d203935c625c85771bad33de78f9050916f02bc05985808fe71ad427187f3116e35c424e8cb895f7038c75048b78fe6428c68b47f399721fcc21b9000915b0c6c45b47f39972138c8068afb0d623c5c67b84e108d6154418a8d5f0b021fb471e84b30a8a134c3f988ad063a14a47b8835c99ef13842718f171972357c67b8d178d62323a682c62f1e9d33de34885451a0a0c9a65cc62f0c95309619983311771308634884b30d012ee624984a501892c2612b908f04b12c0624a80c495f718346ba45579d76155c60f45e98cf617a426f4af7894e194a57ac6950a5e155469849dd8966277255bc2ab06522ee45fe4ab58d8e31b2121c62304852ace1948c2094fb0cd46e349dd8d223ad24edc3330189275e18c8f26897714ec51842bb89760aea4e9c54113a51fde14e8cf68f4b36ec68b47398a6a275a0a5cddf0232043c5848b0115022adc343873915f614ec0a582f915ee361436f89db0c421f9217cc31f1f8615540a682f90fed052e087814a8e7313840a5caf1021a28da087ca7d13ba043c68f87d50fa61d5c0a5831f1fee1b7c0a68c2515e9052e68f87dd0f5e1f4c6f887d502322ad40a58ab31b8a31b44e38d851562157e7e1839d05870c740d9c1971d51052e0a58d852165052e2a48d1f0faa1a4408c8cb918da38a44e3410f93ba29f434c8d1f0faa1f4c3ab874d1dea0c7c15288591aca0b0c16085510f963df4087814b0abe) (ReplayFast.packedGroup 6 0x13d43618f470d0a18243018b1d13fa2c8431187c11c7e2a9a0cecf47033a1e4c5558628833b30341968aab1e8e162c34882c11d261f543618685033a041452e89b11fc22902314c6291afa30dc5368637140518a65348aa91a5628022c5ce930faa1d142c5419d8a5a15140ce458b96860c92240cf1b2092330a192cf1b2092324a162cb1d0f61067674987d50e8a3c6c58b819d0c4629046788a8a833b3a4c3ee87af0fa61d346f889fb138627f44d8884d13c641dc2aa8cef03da0a740808273064a18a41628e6f033a12042c54c45a0923c6c2a089a8981b138419642c190d60b02553c6090c0627f45328cf1154d0cb67a390c906592d0e310863f0c3e2d0a196cb0b065a226c68f888f0faa1d14606432d96162aac35b87d50e8a303478d832c981b277c8628b270c4218fc5a1ccdf13512c9e0868a40865b1ed45a1832d188a35f447a8b26865b0434534432b863a0cb41958d6517723032866cb89172207fc5b650cb862e38f46dd8358a1931ad47a390c89d1321040a28e888a4f01f404085268b37209c2cd8652a19313b417884ed09d21fcc6bf90c7910e07342cf50c58c3e277c311810d13611c2606787089f9f189c7e750799086174c60c839a977f16ac30e90791fad2b365668a51177e2cc2861c04d130d43063568f48a0cf19ec833502391162ff47ce90c087370eb41cd90229f030ba47c050c1976e0b7285fc34f1bc50f3626685a285770aec016867f079a137a85dc2e90df90b461688ea8a16f1a3c7a25045820a257a172c32917fa2edc1725031854a0bf280ec2151fad28767dd8a1c9f47039c12e4e118c623f5a695cfa319e12afe18d8f828e4f068c39349bd8352315a499c933020a26a212dc319044e096a3b1d045008e34aa219c541086518fe30f8621137911962aa8d7685833a4c3e986950d860b0435c8abf03d2270c3118a8a83d30c7c0f442c18c7e407469386df1c2107a674987d30e9a1f543ab87c91a22119434a86fb054a3df4160821503d233f43b1862316412afe55f8623139d300e3178c02992b05f464a4b4396862cfc3fe89f295b72b6c0624fd5827a137a7c4c851113e186a793c41301890946022825084ff02c4147827f0c720964223864e9bf307345ea4b55990a18c419b83390dcf2ee47a545f18dce0ce46fc85f116a9385681881f696471b1436389cc902b106440a448f891e3852394cb230e5137d63438df485070a0c6b541fb83f63e247934f379b5a192a28ec8e90a3a3cdc33a8fd4916b169445a4b2598ae18623c9c793164942a6016841d1a9d17862d385e097b72f6c72f50698a7e41a2853c53f0a6a27a279bc63111ba192c79b802b1b591476318851d0dc542061bf8f1c9f93187c36641758c5e16c40ba4b25964a188c5004f218d861b145a94b179ad22c5a493c687124d38362a886271a051bc633d8cce8cd719ac09786f098ff2144755861697b7009c0ac4b0f98fe2f6a28ac49d1c1a145402e4b0d90a23f2401590808f8725c4790897689872c8c5868601161d01a6021806888631f0c21887a70985356e2db8d5b1ccd42062db8e5e9a8f1b0c6a34b0d8c02181c59d49df961a187c31089de964742045918b3c961b27b43118b0ca12f14fc29a8b2ea12b14b436a4b23870a0e245915081870e0e2458850538b4e2f52823c5350a762c525eac68717a93f261e8889f10a2030c0e24e5f9cbe185a014c0290a8a10740ac4f918d8a1b1c5684e67882e18722b9c41b0ae5375655586b699c3155456f4c8383260d0a630c0af068514262848c6098ff04cc6704b73990631fc1ec8c8085772dcc15d802c9b9f214444f8f6497b73f245ed4da78c5e42dc67e45f98c5e17e22d7c5af0ba124d649a8fac87bb0f7460b4ce39cce3e6c1ac4cbb8a9238a22ebc5d70bb2176c6e745d79b2e175c6d04c758c9631d430b43dd9b2e0f746cd472783521c9a49accd7126931d621c8f9098d30f646d34c4387c632ea462c0b1017e06aa420c841118930ee62183e707c230ea621cc4307c637225f9cbf31ba9310663a8c6919c6310273ec0e900dd37566218dd507ba3732634cc6907aa30ea344c0c31cf9170634487c30f4e0e242e086650861408e44c90828a67250c29989469d231504748501d8a822afa804c53514b53fe629f853514913e3e29f8a509f0b14fc29a8b2c9ed7377c51c4f5f8c3e3c6a3d6ce310f5a37b2793c2850dc938ee3c58e3a9b6b00fc60b4cdf83a2301a3b0c76119be193a624cca303ed220629d8880960b0f64621481b85d240221b8c54306e117a633a85e8821f1ad408747f38fe62c1206dc0db212d195e32b8c488ac3115c2b0400381a2000a0c5c18b103532c618c8cb08b5b151c7fc40b9816602e21ccc5ad073112d625a8db484b7096c30c4cd18c123342316c5410c591ea629787a88a6f14dc35c4c498d92312278ec5471f092f160b98bc48ac305cc2b043118622411a10bc6c7042d02e605c90229d7f060479c4959820a2562748c53514793a266e48dcd07aa3752743c389070e25fa490c5411649094612889208c7f150431f4e378e9633c2619c53f1865386629f8541147538462a08a8a9c0715fc7434dcb82aa371c293867f061d371e0aa85289aeb0fbc26f4d6b9f961c9c78e4c6b98d62c342998b2c9a4f14fc6e34c358d3230d266dc53b0a822a2262cc53f0a76)) (q (ReplayFast.packedGroup 6 0x16c43178cfd20021fdc62d8e43199e193c209822d1d86005c01381a3012a057c28a86911e1631f2490c10f0d863a4c3ea86870dca1ec43da85bb0a6a24848078cc49243106483e486589661c9a3fbc54b062e21ac84386710dea1c9e6678f610c4e37f237ac6f51ff11b960878497093a1b9431790010c9e104c71e81a30ada307a372c10f0c4218fc32e8cbf0dc9197674987d50eae1ed432e903713661bec4d2465d8b76197480246e5892e152c18b886b0ce6167c0d38c1f20fa3aec18784711c7919762dd8f7d0f9608540a4814d1bf60744662463f8d2a268c668810d137232fc4df410f8b76043a195c38900990b060d189bc821f182408782c10d321fdc04b42c18582043c4d880971512336c1958cfd200218bc0ed8e4d1e9604344568a850032321c6d6432b838e2a3434b810d1f4e394c42e8a850c7e0a6c14f87d31b0a29cc6f88a871ba23cb48508a9085830b044d880970c0e17ec0ed8f4f0cba18bc57142c1821e26c404b81c70cb2025c0e390370c7e162c490410f8c1226c40878c9314121a6404b81c70cae1adc3ea8c6d135234144d8810f1926025c0e3865714121a6435b87d518da26a418d87b50fa637c43ed87b90eae219452185a70b8a0a541608a471f522c1c84582591436085411082a505ee0c7457f8edc85830b0414a8a4310ca282437286fb0c4e286c19589d685830a5451f8a2b07120e3451d8d851479043e30489c90e4e26c404b810f0faa300c4e18a2b0582209451d49c98e4e26c404b81c7186e290a087ce93148e043c0ed47279362282404b81c70e4e18a452147278bf621742d387270b1628ec3ea87db0f6a1ee42e283891456128c7a586270dc926c630489b09387162c0ed49b18a82187c04b81c71f4d15ae61a856b10f5265e04b81c72071260e20182150c3925fe6ef8ae6867b0cf48604933976a1f72490c10d1509236e78d8d7d1f4d232e1948d28913729740828996905f11ec7f347f98d221b143638a5b213228a23e2c7fd12591f0e74387c28e4f188430f89a88deb18dc85346e990863022372c5ff208100a6259802882a700540a9463d8b6e399a07fc4b501fd10d629e84348af71a1c37a456581b2232a0a9c0b502a5147677587f8890306941af43398b3e18844434097812e067647488dd0c620a5414882990c9639ec19c86e51dba19e433687c50af620bc28e410f99ae3d3c31e87271d523f142538bd0812f067404b80b7052a3f046df81bd01770da40d74097812e1204087819d052a3f0405d82150dd236142b28ac31636074461346e98aca2c4a240c097021e06747a382951f8202ec10a8ad9021a2cfc6c28b4f029a3d0c3ac87d70d7911965fd8f57083d025e04b810f033a3d1c35a8fc11b7e0854374892105e2226c23288db1b0a120430f87532089236e2b288da88cb221c6c28e930faa1d5c2328f43020a3a62232c96715aa1194567489b843e226a490cfad182a389c06f883c91370ca45fe8ea91c4e3afa374c10f1136412444d86e91d261f543a2861f021e06743a9893519be0ba453948db821a248244dc6e91d261f543ab8f47021e06747e08215126a0ba4273810d15923df454b41a985d20ca460a4097821e06747e08dbf09da025c0d4889b0b16236c08489218ea62aea46dc10d12fd226e0d4810f0acb187c82441a9833a13b47a3858b110d025e14a86b5043e226c178832917fa3aa404b818103523ce400a8f25121a056c3aa85650ce2148a44dcfad182a068c79c831d092a3f9c3e4410f821e3d1c5348a470c3e182434285410d7a1f547dd86e9145122063638880909b0ba455946e9833a0a5405d41e9816231841ae410f83d218240ce810f03d10e366778c0f15e9043e374810f192636141c68f5f147e28f449a855505d235dc4a146e9871a043c6498f5f147624d417486e8871b043c6498e930faa1d5c14a8fc1017608547af838c821f162c14a831b021e42ec70c8f5f0f2728ec374c1071285043e70c8fc1042a0a5474987d50eae3d1c05d810f071b28247be8a1a821f3a4c3ea86850c3e287446d838d021e00742518c0314263d2c51283258c4e1f8a0f4c19d1e8e0c940f4465d852a3a02192c6031e9e18bc53241e9833a07a47a383250b1629746c28a55126a15541748d771295162e3488cba864b3d1c49a82e9110d0b163138665093507a67a38a41033a3d1c50888e71e8e07a414a80bb144506767a382c5064a06743c99048833b3d1c0ce82c5064a1e4c05b8a471afa162c53185391f4d162e7a3819d058a0c9405b8d7d0cae291c4db87930d0a150470f88f50dd229b46018a38864b0b140ce865d0b16213405b88610ea60c944e482ab065234fc4994325816e187c192484d816e15244308691109a1d4c71686d4909b187c473458b833a0b14426889b016e3a4c2c587d49137138432e484d9352187c05b8c448cbb06741628f47016e19744308c45021a277a32ec2c1016e3a4c3ea86c318da26a44d5861f19110b167a382c5140229a40e5879312421972162cf47033a226c4c180b71d261f543618685109a1384162484d8c46166c52081cb1afe326c082884c930702dc7a386950d86349c35c89df0c462c9a44dcb571362139c0828938909b0ba44c1419d833a18a62d88da68b171b0c6498c6c865b38dc3de42c1a09638620cecf470d6a0cb40ce889b0fe6) (ReplayFast.packedGroup 6 0x21f20cacbbd137a02042e68049156e11cc5598e411972195471e90b7111e06547cd8ed909de0bc461c8d93040e3702447c081156e11cc71e8e410caa1a3c4de8bbd212a2acc2e68049190a2f4468784ef038e06540f1859f111e40b4564cd6d17a629d2447c88f144e0c7c50a488f911e188c3c9419583420652561cf4502512ade4de864a956715dc23880811c790f162a1851f078a168a4dec5ab1e1226f425184e10b1d26f678483f913790ad60dc82b4954f3dfc32649bd9e123d1c024836f08ce1f1c2d58081143626f485b8804937b3d1c2338f090f8e16ac4de868f009202041b78f44937b1a3c2d58f091e8e119c3e3858f096626f41938a9b0d4a12a407780e909ce2a9a555c9a1063e25aa553c2f104312a6e3408e1b01f63f924decf091e8e119c3e380810b562a6c5558aa70fda163c26a8ea913792aae0c88f3c954f2a6c2d5808103222ee254dc4671e1215dc3e349fd9d520c6c4fe4a9380aa01e422d870e952313bc037806d015e005409449ed93da072c5264a8d816e3e9a474cb5103da2a82249c493124106de0db88e8913f227c787864a836f184c79b4177836e08b47bf817695133da433e8bfa950b100c17e82151ded19763ea87d30f2e37c432e40cd819a3b123f5c45308461faa243c3d5090d0b5638b876908c20b5415f4a7388721b52512c1bd035d28767778fa300dd286e0588f049427013c02a8c3c9413365c2308d9c940b02dc3e44a03863a3052460c8c10b990c367ce8ee50619212e425835a91e7075c1d585d2896f19ec47984b693fb30bc31c49fb8a8e2f2a3c8c6b30f21278e20c8e5893bf0abc57649c98d1e3c424e2c4fd17b1270e2a3841902b126fe7528b24937b12cc3488c8719e526c62d5885693531b0c3628b4e880306d420049a38b9a173c0248c6e9243315c32549118d0e3c5a46dc10d168122d61948881a0461ac455b487b821a27c2425cec106b110363588cfd105a1032412c6c30d8e27423fcc1d1039a269a3fbc53b0a7e27aa218c687071210c23dfc1cd03a224b23d2c10512751e461578fb28de30e2451d465f8c42197a330c5fd0b81197e0e98bd4886310c432f86610f22171a373cb2518ae08a479386168d93150482346458a7e2512321c0ef160118f601f8ed10bbb03a4228444f98ae1b9a20bd0190c3a190c1bc43978a9a18f41cb84170496113a2dbc6311f523d2437181931bc116b631487f2878b03ac4764393882e0e4c2db83c48ae312e4393456f80562442298c1db012d14763108df88a2b0534298448d863615aa226c7c91c1a34421d0c14d10650a4e65385dd1995054e2a88d02821f16c42a38515074210642d6906d1e5e2fa4112802d02a61914246844c80f71824149869100f642f4087429380f614740878677052514562a38ee10c7d0a4e0878cd7052a1454113908b0c7a0a4c04987a50c6612447a54515821e0c6c66b856b0a2a1fdc34c85150d6e1f5408687570e8a37cc56681c7216915ae2a384191c8e19c433785231e6a333c0c6863518ae3784226451d80f60c6c087851519ae0a5433b8f8f10f6285c52886b70faa1e2c28e8a29044e18fc845863d0526296c049832b0f4a28e431984930c9d14763ab86871f760a9471d8a5b1c8e19c43378ce917d2052410a82fc892f19dc66b831b0a96127436a8f4b0ce619bc16086350b7a3aa46418c1e86e33304378407b892e01ec087851d0a2a15c46c1903680f7043c24b807b06e21476355851c86e31454531887b136e1fe429d86210d7101ee0878cbf00f614542b5849f136e18843fc86b920120dc478e862f06fe337453644978a2a15bc24b86c90a2a42bc31b85f28d93155c85786bd0faa236c4db86c918d9125e3df810f092e145424f85f3021e125c24f85151d9e1f543fb86990d6d1fde0868a9a8f7f043c24b85150ad6127c4db862114a23e3c35b87d5104a28e428081e28adf15bc03d8515021e18dc37a85f3821a27ca2b8c637138915be28a856f00f6043c2ab85710d3217cc37ac6311c86370a2f9ca29109626da2b8c9a3140a283c31088808adf13b40878f6f0ae1127e24e856f1f52068c1a7849e8ae31bd42b886370b3d15c62b587bf0d7218842f9892c8adf307c24e854b0c623ea42b8856f1c860a4406246f18d0e1ec47d287bf03a62c8a1b8c49d06e2125c2a58e430c9e01742088e3c8743024c1d088088cbb33bc7e7850a8c7f10645fd8cb10cf642aa2dec2271e5a3d5c1498dba8a2b18a428a810f1d261f5436186870c7e0c6c843865d0b7a2cac3d845bd821e18fc18d865d210e145474987d50e8a16f466f82951d261f4c6f886e5021a0e3454a46e5821a2a4a2dec10f0636197484382951d261f4c6f887db0f721b94378838d14963a4c3ea878b06560a543e98df10fb61ee41c6804d1462297c2de84991fce126a378c5bb14ae169c37d849b143e189c113908d16111b96507838d1419197672386710cde1c9a31fc5151d261f54361810f0d0e18fc3d8900f1d261f543da8cc10aae12cc39388b51e3918fe74987d50e8a188432e8cdf0c7e043a32ec6210a2a3a4c3ee87af0fb61ee43ea8797021e268c4d789b30cba169c24d8cbf0c4e26ac3728b0313591b9637885471d261f543ab8ce90e4e052433787cb10d6269228ac10f17ee043c2a58e930faa1b0c34385bb0dca1ec424e89211806))))) (q (q (q (q (ReplayFast.packedGroup 6 0x87473b81ad001a358c7f28059019a05e40be8d1501ee339a06dc07300aa03bc6cd83e10aca02a40778d9b08ae0f8406d8c1701ce36341308d8b0bd61e1c3b68ab681b705cc0778d9b08ae0f8406380b301b61e1c3d08485084210942158d991b2a23443e340db87c21c040998fdc815336840548d8d01d6350c02a83e101de366c06d87e90f0e1e0c0ee879f0c5615820eec3e10eda219a06dcd4300e603bc6cd83e10ac902a6039805501de366c22b83e1018e02cc0578b8f0512099c06d85650f0e1e143c18d430e021c1c3b28bd70fe2039445f817d1b26345460b85e719ce00bc7ee8d9901ee29ac0958421085604a46ca82db1b22386c7f240a58002365c6ce80a51b32037460b80ef1b3636740ee80a91b2907763f587850eea0d92054cd9906ce037c6a1817301c2363402a80ef1b36115c1f080c70152362c02c8ec48153011c07080dd117e092c72c81dc814b03bc6cd845707c2031c24580df1a8601540778d9b08ae0f843c387830eda19042da8bc48003367400080a91b32029464f864181c21902052cd9d000202a46cc80a5182e039c320c6411b1902960548d990c82363407580a48c83099c1308ac91b4102960548d99014a03bc6cd845707c2031c32086ff0e0a1e7c3c488d48c83017c1f08ab2815303bc6cd845707c202a43c387010c82363407080eb01ce327c60b8ab395663f72320c641193e3e4c60b80e51187059c6a146418512037410c40a987c203bc6cd80c7090a109464f80e111863632000c0ef1b36367422b80a9193e037406f85eb182e350c0778d9b07c2031c559804f0f0e1e0c3808bc5000201922f5c3e101de366c063848a815303bc6cd8d9d08ae0f84063807309b6339c028817d0151179e60b802f009e363403980ef1b36115c1f080c7016210943848485045e08cc3c188bf1b161fc45eb8ea51a2a0c246c940a98eca02a43c18507090a10842128afe87c30f4c0778d9b016602ac5c78aed1b3e0f9c1f08c171b2a039c06e80e500860db42698d8d193e350c1e884db099e36742c2817319ce0144583826504ce09846c98da11b16179c2f583051d3a1902583c0ef1b36115c03980c71a3a02a421084250a0e2bfe7028d988c8309946c986411cd52bb60778d9b1b2e0f6e1ed8d9e95d336347c98c1695c70f946cf4adb982e365c56cc3df1b3d2b563098da0959b08cc564c6131b152ade7ed86131b312ace26d813094d7022c1198f8d1b15205626b8ce681df03a460b80ef1f2636323efcde111ad155e29687df102a313403d8bd9120229ac2ab87df102a313462c8cdf0e921e9c3fe862918652056585868f165614b44358f83102a3d1a3fbc1c71e8d1f7e3fb8c4d0a5a1f7c4808bd92096155a3fbc52d1f061f7e55b831b062e155c827829f0fee30cc67d874b0fbe41bc5594ab786360c5c2ab8ab7201a41a255bd04f0fee262c5ec80b70396374a559c98b17b129ae18d87f693ff400c4b88105145926f62098ed71ec9267e25989c292270a5418d8bd11e9e11b46dd80e32111236e0ab90a8909b0a547a1884d1f99222e5dc8bd0910314bc5d7484d863a08544fe46e98b56151c20c84b90dd22f6a373c55517523f3c6a3461594d6185427388da8c2b29ac082899e8873221c03d902c86532ba40868a2e861b043454c42e58a3e3fb216fc19b1225093e1b68f08845321ec4da41eb97fa222c11482ab1ea640ac194831710020d6c0ed82df0c26093c0f582e5053238f44768155109a0c3404b9087183e2cac05b81e306723c6a186c24f111608a45fe831706520b7c30982e5053223b442682ab0c2a262c41b902c85cb193c73c835c83d73d4c18b830f03d638f456d424f85be2ff4060846f08e2106c12742df862e222c11582ab20020c34815835b03b62ff4194898b05ca19bc33a82df05ce0ba45db8e411c8e10e2172c31711160aac815835b03b608a47a98bfd0652262c30b863305ca05547208e3d018a0d744de80ed1e72235c21cc09720590b9618b888b04560aac800830d05c90d6e8158e591116184c815837b062e3e0c5fe851b08720aac7a983290dce06341ad44398166390c20f435b862e3e0c5fe851b20560dec445861306b616ac1558f5306521b9c060841f1eea10e4327888b0c260d5c60f8c748dcf16ac373819486b70c5c7c185ab05563d4c5fe83291db60d6c14c818118ae432c30b841b110122de45b8ffd03a226d24dec1a5109923066c789a0916f3ff44ff448f91ae123c45b476383263cfa12dc5ab044e174c12d8be90ec5081e1038c14915f0c7c34f45bd9b5e3f5a0ddc317044e0a547e0908b16121cb42b7804503760ac471a8d4f1eae16f4457488f816e218219dca391d1a2ae216ec6790cfe310416584de849f2edc6f78f78840f0bc40d28ea8832b02044de8bbd032a107c05980c1124106564de8653177a020434781950a42081c12787ff0b52012474e8e690c5e33aa127c207038e065428d8c85051226f43478f9b049e2f444358f0b1e22192c78f860f05ba19544608ed909de23f468081e3205a2b244a8892d0676250a43ec03100c9093e0ca851b0d1e21ac10381c7032a146c14489bd0d1e21f4325824f0c1e17347ac8eab1c163c2c7888f1f028e23f45f9811912de24c44a0868b048521f60ca851b1f05081e4de85cf0c1e192a0cac5ab0b9e16ac0ca86d31566) (ReplayFast.packedGroup 6 0x40a540a7800a36540018c170192029c2698d9d00161c7438180ff9d4e367a053cc17000a36540018d9703c221f437f87690e2e3bfc0538a0911b2205207bc14104f9002615f87210ee23bfa002c009000a327a075ceb300c901662698d9d0017000c26d81708013000481a400586de0204001800100e600241e983ef07fa0fe46cb8c171426366c6cf80d51fba115407586ff0f0e1da41de83c10016175c002847319ce135c6ce81671a86070c3d140098006016400484d309b63674673817d11b21c743818fdd01fe305a02cc0591b36119c21b80431f2e350a02cc0f7182e016427388a081ef059c6a180a506de365c07b80cf000600d403287050f12115437f8769077a002c0028ce70312135c6ce805500e6020400081ad08e603140e1cbcd04be2f5c6c941ad9b2e11540018035019e019437f87690782175c6cf40058006001438e845501ea0afc68a8d9d1d6e0b9202cc83100b103fe70788c281ef11ec1ee905b00b3383c4618c9e8013134c6ce80f707a60dbc2378e2510a200045c780ff1c0a002428385b1153601646cd84a91a1213841d740598006000422b84db19ce3254241817900b103fe1e9846f000210dc21f8d9b193e033c22b817919ce1a9c07f417980e6000c00080f102fa39bc12f88ed118503de26983d31a2a03dc21f8165193d03de42885b11c0a0c9c2c740679746339a021c4670002010c60b83ff095205e407b40438086365c02f81ad0dfe1da40b38c9f1fb2393c28f8d9503c2019a0d6c0d10062365c0018ad900c905e60b385a11a8505c67ef8ce682c7194c70585ce82970fdc0a0806e826300cc75687ea819b0fc46cf80cd1b790036210843f001a121207fc4db07b903de1b48c9e81bf305c00180de81df11e406240eb982e000c38080df9fba327c10c80cd8e5e0af2033ca091dfd01667998c9e80af40041f6402f86ce116c6338fdc800703346a180010256000c6cd85a10356015c0018d9b025609f2001c12b005e000c7778c168007000c0668d430256000402c859d035501660668d43030604bc673400380ce160c02c8d9708aa00bc23d80cd1a862e3c06e8c1707ba035406f8db11126108402384851b2a000c3c340df971e38a206ece291ce5019e017812b1dde03346a18001025606ac02bc18300ad0166017812b1dde305c097803989b6339a017c02f0072015e02c8ce6805f00bc6ca812b000224aa01ccc9f025600e479480a48073327c3c880cd1a86200c78c80a4805f04ac000802f07a60f8c0378c16805f327c01780cd1a8600e41aa8b8f0b3a1b5201cc0cd1a8604ac35480a4805f2ba464f80670082358c6cf85bf007200bc1fb8d96807304ac02b402f885600e41b18391005e1d9a033c12b00cd036e22c84571b4209ec6ce40cd819a04b467340678002019a066cd9f025604cc60b80cd04fa366a066c4db1142135c6cb8d951b3a0f5c47088ce81573bbc64f4057800201ba001c76d1dfd000602b8d430156327c06e8c17026602ac64f80dd182e03846c680031b3a015c6a180ef1b360f840668d8b0002092c45f40cd809e01dc1308564800302ac64f80dd182e013c0708d8d0006367402b8d4302e603bc6cd858508ae000433e86790cfe031c0588b8f038608b418583051a2a364c03a872a8157015c46140a582ca345202bc0e501d60862001c0ef1b36000c6ca80a500ae305c01986ff0ed2233c01b40a5814a015e01b80031b2a037402b8c9e814b135c0018d9501de366c2698d97016602bc05881311e72327c21580cc800703bc6cd800308aa00de2698d96800700040778d9b0006134c26b8d9719ce02940558c17000a1c7401b40ab814a365c00083e101de031c05880e701ca36346a1816f000e09846c581c3060a2f4411640a58256228402cc12f182d00de07a83071a29000e6c980ab016602c40018d431f0e363413280e5182e0f8406384d309ae365c673817b025e001a001c1970006305c073835e800703bc6cd84d30006365a006c4531b310006000800d1b2e016464f80a5006e365402bc0ef01ce194402a80ef1b36115421580db1b260f8406380570b2e160c054c0a90909036e0728d4301ce363403983e101de366c063826502e21c2a02bc0ef1b3610ac1f0850700ae345428f8cad1b31015e07281631a8500de05280e51a86016464f80ef1b36000401b8421084a36641b782e50087058468a4037814a039c6c68059193e03bc6cd800d1b2e11541f080c70086358c28c80368087029400083e1016602bc0558b8f07fa010c26a84d7099a39b43fa82e300ae1a042e58ddf1df20ecc27080ff09ca16040ab814a819b03bc6cd80c7090e02a63c3876d119d029605580b3000202c40068d97014a350c7c38ae8814b305c07780031b3501660778d9b000200346cb80dd182e037c6a1800389ae000c673402f8ed2233a006c4d3000303bc6cd8d9d000216146a180e501d62ba2000c0ef1b3636741f080011b2e029464f80db1a8603940758c171b1a00bc0068d990bce0a2c384400d81ca305c0758d8d015203bc6cd845707c2031c00684850f0a1c1c56687d0801b03ac6c680e5182e01cc02a80ef1b36115c1f080c7016602bc0558b8f084210ac309860f1b2a362c1b787c704c2003439a87330e6e1c0438687131fba22fc0bc8ce70256012468a80f715850036119826100aa)) (q (ReplayFast.packedGroup 6 0x85417b831d182a0ba4618400b830a402a004c55700122ccc31081cd00162cdc546807a8017292c0048b330c42002c59c86c30aae262c0038a948013292c00484ef006e00241178aeb0c0a00cc59a4037801208bc019800913162a5467887490e62072c781901309de084c0008aeb00c60bbc4c4403393161a3c2d48d090d46026426c400980162ce459b8009016e3a4c3ea874514963a54017c1eb158d002611780090ffe3424024800d9d3e33f2004cb37152a2cd4004906e801742bc4008631158e2a54152800b0b56292c74a87431cfe311a005c801152a08bc47585f7166a292c1968c7a80131f543a28c00800f1a2c3a340059272072c4a540038a96025a000c00107a6003460b8009000a366400183f307de366c6ca80d500661c143c485908003003460b80011b2a2b8c0038d9d001a0024005871d0e06037a003c4d3001100060068c17001200146cc8001000e366c234802f19ce40a464f80c909a6367422e8179014900be26d8008800f002401c8003001a305c6cf83e70062035403286ff0e2e1c0423d831500120db40038d430002236407a817d1a2a367423a8ed501b623b2006c009000e052c6a140098012365c0038d43000a3664001802f1b36003409a8c1707ba00c406a80ea801b00bc6cd8d97000a36645c78583001a00dc64f80cf084a0f6c704403786d203742248d56801b00bc6cd80051b32365c22d8c1707ba0032017c0071a8616840038d430012060c0008139035500360038d43000a3664001803101aa04c40328d950e0a1e242428421084a417c64f40099b2e00146cc836708b600240068d210e3100360028d991b2e339c004802f1fb60f4c1b3845b001a03c402a80071a8601e4001800111b2045415f80f5204e05ac15c8d9d1a2a364c7688d630076102c3bb86ed0362362c41e8e8b061215e40ae402f800a36641b3845b1a4900366738d97000a36640018c1700622b6c0068fda8013339c0028d991b2e116c0018421001236542148c9f06d2305c0f0803d1dfe00363b787710e3a1c1484e88d88013365c0038d430012327c0068e0f182d00360028d9900062b640174009813e10840028d99000e350c2128423193e417c6ca40078002059c64f800d1b2a001c2108f32800f010c673803709b600240038167193e365c02c83dd0276229202cc0051b320d9c3b68007213e366a01bc007006e366c2c280d9000a36643c38e12808700dc0038d9b0b0a03640028d9908ba12242cc8786801b00240038167193e00dc6cd8585000a366400181311b69002601b80071b3616140028d99000600246cb800d1b2a04c41fb8c16801b00246cb8167019a327a004c3d3000e059c64f80371b36161406c80051b3200041b3800d1b2a427c3b68008801b00146cc8367006e001c6cd858501b2117421184850f0e1db484f40098f0e0032003c03702e600146cc80030086365401e8009000e0f4c1ff83f3182e365c06880650e022a4a003c0070012010c01b8173000a366403f8d9700b22a4c050871b00ce078203fc009000a366401b845d02e601e426d800b19ce1c74028807f1d990286004803702e600146cc805912322a4a033c36b00cd01fe0688db4801302840218d95007a00146cc80030012339c03f8c1709b6365c0f080ea80ff0024673807f1b1a029c6c5826d0c923682053c00919ce01fc6c68167207e327a03fc00104ca09841338d931b16368403f8eec8013010c6ca80371746029c60b8167193e00fc07880051b32117400183d307ea00246cb40a78e3a1c0c05080431b2a000c07f409f9c9e366a006c00d1e65010e7278006806f36742698043006e027c0b380a707b9027e01b8d9d0086134c04f81e102ce029e01f8c9e813f367423580430b2a00042548445000d00de01b8d9c80b3032c0688db5193d00de2698d97000a00dc6cc404389a6365c0028d9907a600de26b8fdb014e339a002c09f1a860014003c167193d0016021843b1b36027c6a180051b3a161422b80d9084201647714005806e027c6a180430876366c21080051b2a001c68a807502da03cc05480ab0102000412f80c50326364c1398ad504d503ce1ea845500aa35ea003c0a90156010c21d8d9b000a36541ea8455013e350c06c8081000600040c680c504be135c673816f000d02a6021843b1b3600146ca83d508aa027c6a180d9084236742c280a88157010c21d8d9b000a36541ea8455013e350c06c8421000611c42088d9d0b0a12140b087831a2a0b545db8ce6814f388c5d140438086366c0028d9500060da460b803300b21bfa021c09f1a8600146ca80030002010c1f98e0510a23bcc85187ff09da1f0c443409f800a36540018001014e327c055846708763fa47cb8d9707fe015460b8d9f01e602fc12f81651b4222ec2eb83bf08c60bfc48e809f01ed05960408c5681ef305c3b6870f01a63634128820c81e702ac23380a7193e10ec7cb83d31fd2365c0028d950102000c0008c2b1cf21e8c6ce8a091a2a339c0798008815702ac6cd40db817e366c60b80d5009e000407b8d9302f6344c06d8ec3118e362a07bc28704f21942055c0051b2a000c02c86ff0066305c0a080aa80b300146ca87690e2e233c02c8d96815702ac053c0051b2a029c0a081711b2e03dc6cd80cf0856233c22a83d502ca1db468a8787124630720b8c0a70297) (ReplayFast.packedGroup 6 0x2984098c0b7201a298c74987d514ba038409890011a0a076c04b841906e104c63108d05135d045653080b710ea1a5c08a86210c3e1adc4d78a3f0faa0c6c246878b210e3e2a08ac01d14c1038e71c80e3101103fe2d58ed306f6107c06180b3018226fa03fc07f04b503de452806f1f7a177207ac0f50012043451040f59442139c4b240f1870e187c30581d11166337a075c31b052a30845e840df8fee301a06ec29319a500f65d883d9175900d601a803d1785036e0e8899a8077006c01d8039833a006e4a880db003600e44a589451e1202844a485b31e120dfc72c89e308061e344a340398072037c275894e8037036c4a8801b01d61a347a38f0909de009435285ab19920ec42c780871e260db477b8d191d3e089c16582b48037036c4a289430a7a34044a886c31022253c06f894b01423d1c4a480dd12820e1423f8567125a37b457a87d50fba251c3ab877d0f161ebc03f84c5127e19a400d40db92a203c44a180dd01b503c64a884e5129e037407b40db81b62524050894b01be03c206dc95101b603c6272894e81b7250421080f112961a1435a86951e8e071c7ae842101e2252c3618cb701b61554496894717f203d480e40f781be252c2d589410142252434a868f074e153425a8f730d76428c3ff8fb70c7a1f4c4a38df115ea33bc23d862718823c2c32740db996e155406d40f58c4e253c06f894b014225243618685097218bc4a686011cae1f2413887d50fba0c742a887af1ec2250c7f08e31036624b206dcd85128d00e606f894f0d4a1a3406e8039129a32e431785b10d8212843268c751e1500e64a480dd12821b0c01c85470a9a251c4a285550712430c696878d0f1e05240a684030f4e24fc54487c4807317f406f894f0d1a1b5418d892d0c42036c2e0803881bb13bc4a780df129603747ad894481bb13bc4a780df1296347c05089490d1e20442d58f0902ea01940678395129a251c7a280dc81e316ec075c94b01be253c01c894b01be253c4a184eb12961b0c30f894901d610d44a040eb81d6037e35a80f501e2037c4a840f580f620044a880f501ee251a07ac07b01c220044a8893f0d8e03d403d80b70b7620044a88e930fba1ebc3ea878b10223d2c07f831d06660cc46888bb90aaa25044a4832b0b16251207fcf4b08f6423414a831b10223aa40cb80ed0dde2c244a4822103462c0207bc31b00f602dc4088d850ad625144a1853d1ebd03d603d80b71d261f4c6f887d51022189c3e4831d1d520b044a4891119de250c246894681e7152c3aa40f1929e01ec05b8e930faa1ed449680f10ffa2532078c92d0b7601ec05b8e930faa07ac49f8ab50b621ac407889430a6614f44a289dd012d03c632288650a6a251a075c4ef129d03860f5807a81bf200403d40dd927a17544a7807b12963d1c349809881b714ec29a89491ede251a06cce011192174a06ac2cb05e1033e79585ce819b0c3450a40a181423aec06680a10a962722066c0cd0b560284347854b0daa033c129872f01c217441d58094819f028460f849d0b56316c2a58843137a033c2b680c4819f0a64066cebb0141032e2a080c98c461f02050c5ab014203242d580cb04ea028442180cd0a862fd40aa85730c860f12066c843019e02cc06084951241032e05085ab1fd6032c57b80cd019f2ef420f40cd8b56210c34790a517ea05541818b24819702842d580c997f63962050c5ab0b9a16ac2e784e90b5603242b184e109720282064c5ab03221a3c5df8f7f1c663012055caa71fad02a67a0884880bb35f450081cb14d10046008805c811f22dc5c140058f7e0012040cdbb210901762a384191f6a37ec69a8d590c3a186c46d81550cf618d462b8de10a46023c24740118832151c00886d506063b7a008c5470ce2371c291805d0022235a02ec6710a8e148c6e3805d002312442508ec30022193202ec0810a8e3ac402e40818a8e0c6405580811b963e0c60982950152097412b8091043e00446f0864e815302042a383190daa3e0c6098dcb015602a410f824b0fbd02a614a86730632304c12c8ced0122385c32784911b75020605583190a8e147c20880810daa0c643398295061e22a41898f3f01221284054408181561054208851f01020c64013801505660c4418783131e7e0a5c048825d0a8e3e0c39640ab8a8e149c31f40a98632096412e845104463f92053c5b11d9102967138f968143150c2918f610ca9027e083810514150266178804280373d440b38161150a006a03fc5ab17f607540eb8e2b083a00b2033c37f1e110196256865c807700ec32984a11022370a021c1ed000100ee40890ac807313944a240378ab63bfa019c3fb02c5002601c800913d62a5418d803b166a3c0c0198b330bfe292c0e88295006e404c6b34033801227ac54a803b1e062cd4019831b008626242778aeb0c0a018c65181f7184601666998a1c80872a5401d8f03001227ac01982ef1892000201dc0091a0a27aa01bc033006e0d8452582ef186100de01b8039931600ca01bcb35152a1a4c78180371312237c01c8aeb0c0a018c611403989de00ca01bca951e061a4c01982ef000100ce01b8033166500de59b800913d600dc3018d05166900de59b8f47038e00bc54a9037149500ce59b807b005f00bc59b80b710022ce474987d514961d5c3a2800913d60a7c74681c71f82))) (q (q (ReplayFast.packedGroup 6 0x100c3dd820d043d088e27780bc82a3087407a80bd044611fc0a84223843a03d410c896d12d21a6c05e84ef0296088c2a886db11c632da111c0bd09ca087407a84ef029614e42108969043e100c3ae89670b56195210fc0bd09ca258410e80f5043225b4277814b1aa6258c25c853912d21b0c67b84df2042259c1278dce843b13ac05e4219979e02f2106c7af0aa232da0dbc0bd20c213ec0a581b70c0a25a20dbc1b70152259a0dbc0bd0c16381a05ec96b036e259c05e80ab0c5e180c4b440bd843a052c10c87dd0f5e1f54106895f036e259c05e896d0d8625ac34280a101ea32dc7f08555125e258c6c29060843b08643ed87b90faa1e2c0db896712d608344af868f017a25b440c80a101ea14e42d58f5b02ea3c24067896112d20dfc1ca8065098a258c3328f4512a602ac313849a843302f44b68e9312d508360db896712d616ac106839f0c1a052a106c1b712ce16ac1068961017a25b44b58e93043203d4032857112c508660db80a112cd08360db8cf912cd06de05e896d12d6083401d8861125e0c6c08689610d223af44cb895e817b25ac01d81b712ce07441068637125e0c6c35588192072257c05e8eaf0da908362fd860712d205d40a541b7807606dc67c810d12c106de400868f0d563c246ec9043036e3842103ce3f01bd07de2d38cdf03a217fc5ef415189de052e0a8803b029625ec1038165100202dc0f5897d12ba1fdc6e9415182960bc44aa897b040e05942d58f47032218a4402815112f1052e10381650b561a3c08c81f703223c244c5803b12aa18a40fc8979029607b44988e590002001c311896f086e10f47858652840f083434682071262188401d8ddf12fa1a1c08c898b004a255460587430e9639fc366852d10d625743e5810d0a6a05244b98970841b081c498803b1bbe25f44bd860910c1081e01d8ddf12fa081c4bd80e10ea62572103c31b007616ec40e89010a5a06ec4ae81d1042e187c4b79015021a25c20a5c0a11316052a0fbc0a10a7625d20f0c61f0a723d520eec7b503a2322a0eacf0b17e501fe421807e81033d4c04041c59dd61bd20e1c13b152106ce66b848c82f719d40bd41b1a04a2c920d6c623086500d6008884e806300c401a419d8d5e0aea0c4cfd50a090616143827e82fb0f4c26140fda0ea03f20bdc66f20cd05e67a381c717a505ce0868af282e304345574135826a04144aa413582ca2a0c05084f315021a5453d810d14f218a467c8a771502028408c8a7f026a180c4dd86230d7105be05b8e9282d70a5418c822702d60ac4584416b92263cb20adc72d02b5059651983eb020a139c4bb40ab81563d1a0a5c14b029d058e5e8814b029e0fe4784414f9e9e2f442368cd71436357c3f68ea90c62244c1a1414b8b663c2209acf4f052a335c27e8cf91d42081c48986311cd504c608680088207007402c8103025600dc178893481ab07b40b1403780b2298406a813114ba07ac01b4131803a21d40a7801d00b2040c095831b0a0a3e0c2648f0881ab016453080b7020604ac00e88750d62403453181310d1e34242d481d703aa3d3c49a862704e215446ff8c6f01aa0aea098c0590269040e00e82951092252402c8a61003a0a5452f86030206399400e8295203e3d3c5e8862708da04c475489fd03423ffa098c05914c221d418e8fc50f92298a081c05914be252400e8295020604c475080eb040e0c74507801d042a089c07a909b0e9e1a7a098c01d05d224d2081c01d06362524843813114ba3e0c2a380590012155c5308a5f0d2e180c43a8103141e07b435b81630fa61d340a581431d51052e18e869f122603d2081ca53095a007402c8a610d2e180c4a4829510ea21cc15c881b03523c04174902f023e1adc53180f511e63eb460a87d50fa605340d2831d06621e5c6f8810318a23364691845f00d628146f0855d1fc618ac73a413180b2298400e831b00f6232c01b4059829613bc00e831b025601642778a3100c604c20b1cc1520b20002098c4ef146204c452f8605131640cc507413182ca0212071c6b1200218bc2d8868d085e2eac60d86c1059217ba05ec57d063618c47a48e0304fe0a5c2db401d82d63d1c00e8a610b5606440b1898b017a283c0988a3114be07b400082ef01c600ea0b5c16b003a29840b6c4e50aad05ae0b18a5f026228c452e85fd0b4e26bc310801d14c22f3c53186c31cc62f520b1c01d14c2058c0b2c2eb0c51058e00e808514c1052e2798948826300742778a6081c70f4c3028063211e308a00ec14b02c6297403d86ad135e18840988a5f0bf61a5c43a8631067a0cfc3bc81c50dc603d41a084710d8e1ae400e80c5192633041bf80e282c7052c0aace11215e3d1c64283371d49052e53186c30262297c34b89af029629742fd8621003a1ae41bf855719263c74660414b82963c22098c15514ba01ec098815590ea17dc3ff814b86fe26bc53186c30d0a16ac0a58a3f1e8e071c08a414b86fe298c34a83a70dd23cec7c5411597f2260c316403790021ad452f81150b4e052c07a86c70d2e02dc342887510e221cc5318d1b0faa1f6c3c587b902aa18844d7831b091a421c5298009095a0cac1c1838f0f9e28c415382a909321bac7a5876b0c4e09c401b85de82ab1ad408a837f029603d43428de51f76294c78e8556829728fc30f8a61016e20044738a62826b) (ReplayFast.packedGroup 6 0x14d4436408d8d0e3f22045c75111dd00c60c981ee804b0094275887f011a2154012807300ee022c18b88b910521d6c39e880b0061022e04580250daa152408688f681171a44045408d804a162c045c8f7021a21fa018c0a1122d009601880251bbe24a2012c025011600c443f890500ea01e441985550f321e743cd8e3f0ebe1fec41488b903d6227434e8fc30db60c7431389d719e22152018c4f3010a00c42728822806300c4042c10d020e00ea012c08d018e021401283171c82026c08684f31045026e279803a810b041c018c4e5020a21a2012c4ef01fa262c0128efd01360214360803105fe2c3433a819103f2043c20d82ff00ea01cc03b80dd029e31dc64e8e8b0c263a0c325409b804a3bf44c5868d00ea01cc03b86bf0c52404c17f8b0d0b36043c06e814f18ee3274290809a81bb0bfc087807300ee32ac30980dc829f01cc2ec85db199a184c654410f80f201cc6638ca481373e641488a1b044500c66d888270062026a07ec9fb1316053a063c87f121e14ec04689290d861a2c07e8855021e1b343f3810d0e7e1e0447b80c72145043e42a86230c422394374891681fb04346c288f6811b022c046887f0d0622e4414875b0e7a1dfc08688f72146031c34885451c522152063c37f00f201cc03b880b122e06b41d388e4811b0234279853b00ea01cc03b803b033605a43918e7f018e217c17e82a50aea216a046c08d01fa13cc082898b102503f608280fd09e6205c41487591c7e33c207ec6a1062e2f9472082ef021a208a063c32f10c50236046854509fe2f2c082880c811b1a840388105021a208c42382ef063617c2045c90f00b20414279882a80fb073403d80b70c6e18847d3853b0205011e0858fa90c9e0b047d5835f0b4639ac70b40319cd60d7a014c6910a09008619889da803f3a8c12e4013852a27f2005c31b1c82004c087867d0962002c6258e050c2e11dc00c86b309c6323c1e84013821e002c33e84b118960064270831b09ce1394014804b0026091412580490082138c00f8feb083d007e0e3867d0556185c31380311bbe008405b807d0aa2007c68c403185560abc0af884108da1fb45b94013821e19f400580190962312c014804b04421394273801309c20c6c04b8031011a0da402384e30042091c04586171cba1acc62082cb058e137c077835c81173fb46d682dc8097186431d861c8063002c273831b04ba095426484e306e6012a014c10f0556002c00982af055a19f4359831b0a8a06fc6b890a30ae6321c4f3829704b9002e08782ad055e0c6c0058cd5005a138c25a84e11b7e0a5457d401f824e0b64165884a8017043c33e902509c6043c33e82ad055e1384155802d072e002c014801f09a60df4238803104662d7c0ca407d82ae0082018c2ad03bd007e08782ad055e007a005c10f055a0abc005801f8736077a005c10f00160b6415682af005a0e5c33e84db06fa06540ef400b846a01f419384e7021e0ab4157802d072e071c27082ab0cfa1acc18d84b10d22137c0ce84e506da0dd41bb83cb1042185c30e80c70c4e0854122824b0c62002c00f8ef504360d7200fc6c9038e194c10d80e9161e00ec00f821711f233d40a68c91084e2602005c2ab045e0b5c163800b000236e47e8821b01fa203c616803104c60a343a08707011632d46218bc0846b043c15682af005a0e5c270867d0962375c1ba861d048a357c329418d856e040a0aecdd3157903f60a580210cd6055c5738ce115c101f608782af055a0aac33e86b309621a4403e802d02ba06340938dd7033a138c1b690a301f9057608782af131d055e35e82710faa1d1419d410f906e0a542d585b906362c24308864c8043052c0828a36802b00547a386b3097a04946ba84e307f208d40ae89df0a3e13a40138157021e00840fa879082af049415786b306620b9c13b82850ca1043e4ef851f09d2049415780270d6600840fa90b305cd00864ef81570aea009c01085b11cbd0086010810e82bb1acc25e81251aea277c0c681eb02b9005600a802703be172c3478dfe8467210c19f85f7046607d47ca85ae84671ab4119833517ce135c17342338cfa1732116c5a70bfe1472111c2810c9d0876166836080173b6c0058faa81df061c07742198d86001a106c21701c5082e0838a2c840b0ed4023825c813f027c4ab40959dce0252100c3530b2504fe686813e83fb0974020900683c3043450841b78d9619620b6c16d036e35041058d48836f08040fe8d4c82db34ec69b82051a79054674680f481c702f4352803b02a2259c00f821d01ea08644b686c3036e02f40f0895f01c618a20a8c0a9003f25a400f895f02a205b44b38cf920d505b60b6821912da1a6c05e820d12c6151c480821912da1b0c05e84ef09ca0c6c0a58961125e1884330420d8d0e087407a821912da155436d8d470ff618843d7892f1f8e161a0f3c5a70cbd05b610e816d0179054610e80f50a76189c3268627003e257c0f380bd1836088c1168f0f0f5608340558967029606dc36080251bce093463283d902a108b63d587b512d2189c05589670ffa3d2c497422392be189c106821d01ea161c10fc47b123d083610e80f5043225b42a885551a06258a0a8c0bd09ca25840db88190f163d9c026862112c61234497401f92d2087407a853902a2189c111814b08fe02ac4b3875d003e)) (q (ReplayFast.packedGroup 6 0x2840feccd717a2357c0fe40ef86361a3c72380131d52335c82b819517a23d3c1408eb501de4142121c31b0d1e025c6df86d50892174a120c1d305da13fc5c2823f8aae043e0e9810e846b15fc8588fca8467368c6348c228447152c55f420d84021f5405b86850f623c6c3628098840302dc35e41fd97a23a147a74025804a323208bc025022d073601284088227009408941c5804a1c520ccc0250e190646012870e801f0094007416f804a1bb20b1c4e102c505a64d3833b1ba6271a0b1c12b13fd056e005850482af37245828dcc829f36cc1c386f082431b0c2b38c250485043e3108e4a81cb1b5c07240fd807e07f2072cddf0131038e3d3807081bf335c5aa40dd8c6202aa06dc10d1659035635b87d50e8a3a340868ac4818f056c5fe409994b602640868b30813302642718af8813302645a9860d0d7a1f543a280c7169e296c0e88e8d01c22b4a063c09916a6183435e87d50e8a031c7a381c7180e296a063cf47018e26540828a5a818f02645a9860d0d7a1f543a28a5b038e3a345698aa305d222d204cc09909ca2cc204cc10d14b501ce04c80e500e6354204cc06f007e050465e4077a05a02dc21c4075803e4242039c03f2125011e14c8480806b01d44cd8077008e266401a89850a7201cc071803b0c3e085a039c03b00e624ec01a898500ea266c02389990a721a2c85781eb1342256c3618c73019101ce01a898500ea266c30f8077008e266429c803b00e60832045c5ab0322222c5e889350e3e3d3c3478e2906363d1c067808b20ae1004178833302423aa40ca83011d6a080429580de811733f46828e9e80eb16ac03a861500f318bc0548d09109233ac0f58e6880eb011c4cc80350b5601dc01d808b00ea268404c831b052a422c12c80e3042a01e447c409980761b0c4c285391276188c8168007042e256c65780bc811701dc01a803b013a01cc0718e8d0e8639fc4268079829a264c6c2810d131901d62ea8631100201d44ad4077838e3d1c03b4035807600d406d87f7006b00d405e8cbf205900d603c893b00763a343a487430e961e9c3ca808b006a106480086150ffa1ba44cd408b8d8e0bcc01d893b008e266434589930a5e0714460808b131a1b34310899b029a16ac2878f7308063b4a045c047133214544d04079808e266401d8835063615ac33b9087132626844c6807301c63a343a187950a2901ce62f81eb0c2a256c17880d4808f00ec050899b00e6127403c804703d6038c74687490f4e1cf4042893b0b1640b2042c6210ffa185467e862f042a08fc327404780f220d4039849f093a152c050895b092e0bc40ed8b8310d62aac02383471af101e605080779336074401d40738142266c4c280731326150c03b86150c3e00ec0e880710f7a1d2c74680bd062e07ac435895b05e22e0c671804280ef187c050803b19fa300c0a581d1070e182c57280bd044e07ac43581db05e22e0a039c0a11336261430f803b0a0e01cc0f580e303a23a343a487a700e2345c30a4073900e268436180a10076256c34e829d00e6185403b84a30ec2026203bc9851336052c2bd84ad09c2263203ac2f12022010a039c95b130a02844cd803b180603c40a540718bfe2fb2025c53b033215642c4402580e2012c012807500ee01cc03d80e102de200403c407380960094039808480e301c401281c7011601ec063891b038a025a063c08b004a012c74986290c060bfa045c04b004a05bc03981d1110640340634073804a012c0b780b700e2246c80680fc80e301c4039804b004a41bc17f8bbb217101c6025802500e241bc17f85f701ba00940b7808a81fb1adc34b82fe818f217417f40738096009403980c702de15d406ecded11a5031e025808b804a0216837862905fd01e644188f9117901ce012804b20de05d417f404b8faa012c03c8757010a1a446c2854500e621ac0a740738eae1cec039807701ba18840e68240810b1d5c04580c7010a229c4148868810b009403d875700ea01dc086885f010a14fc55a82fb05d2280c41c40c781c20092045c877021a23ba03cc7d50f2e009403a8079018e03f40f5807b011623fa063c7d50eae1e5c08781c70e8a01d403c815703d620040a780c71eda05a445588bd106603d20abc02500f622546038876821f1e5c3ab802502ae03f40a7807b1002043a0a7c877105222c207ec7970eae01d403c80fd02c620a40a7410f804a043c063c025016e1d5c39d807300ee0c6c06e880b0c42220c0638f1a82c71e5c3ab88a7105203f20abc02501c20c5c012807500f223fc3a888ef021f421c04b40df814216ac7ad839f0a9d012e087835b0faa02840b183170f2e1d140258011210e03f406f8156809716ac347886b00ea01cc03b809d1cb20dec111804b0a3631e2111ce591e8e08ac7918fe51e11055e086888c821f1f543cb807500f2043c11180a101ea217c119831b100222f441988ab1c82055a119c85f1e8e20fc3cb87450e7601d403c807300ee071c12082b70d96188c33488a30a223b4c20c88aa84471f5408780a102d31f543ab8829006e1c9403a807300ee14ec0b482fd05f6066c14d81bf863a34fc01d419d8142058a0abc10d114d053e3a888aa81fb01d403c80fc821f1d5c03a8077021e216c818885e821f1d5c414874501be221207ec8690ea221b206ec02501c220fc4148838818f) (ReplayFast.packedGroup 6 0x19bc26d85f4805701ac01580010cda19cc171834b203501c61ab834f1eed01ae01581e505121a3c346869100d60d5c17482d300e22e045bc812d006a00ec10087db0e6208440e8888880e300ac03582d305d20d5c347868d016e00d414a81db116e2dec0968b7680d700ac5d280b7052a1a3c34681db011d00ae31480018cde409401580011c7a030c05c806b033d00063488001052a1b3c347868d03b604ec13e88a11dde114429888b700ee2e22015c00101ce0a54347868d0d2201c4015807f00ee2e9203fc0c10da215a46dd8193033e13c4586402b800201c4015866d0ce61a341a582e7028a0bc2038c6d10d1a047409382f120fd01ae3ec84770c950006346806b0d1e0a540ed8001006a22dc5ae8b8306ae04cc5bd4001852a00ac0358001052a1a3c05b81db00564332000c68d0d1e076c1788b63170607fc000406b80560a54347868d03b613c43f990cc80570a540358f9b04ee1a3c0fc81f5002e00ac03884f100fe2d745b1800505a60d5c5ac812d16b501fe2788295015a02dc03f40ad852a1a3c34688b7006a2e0c099812f06ae0b4c5ba407f8d1e2e945c482d306ae2c3c00240718d1e1a3434880590fe60ed45d68b6d113e0f645d8406b815a039c00b806b09e238ba02cc0c90c52048402c8aef021a28d202cc17102ca01646ef81e700fe25fc30f8a3900e20464071407f947201fc18d901502e50166038807f023206140b285a701fa071c2ff8bd500fe079c0c28bcb02ca187c02c814b15be1534194414b80fe079c6c289fb15ba0434515405980fe079c103818502ca052c02c4207852a0c6c3468c0480b3187c03f8bcb00b22b842a68130829701fc0c281650c3e079c66b8bcb03760a5418d8207145628642a68a2d04160534256814b112e0bbc72d420780fe041411740fd83ce175403f818517960c6c14a8fc101fa41920f3c17102ca079c4d38071023208b20f3c07f09ca01fc0c28071023205940ed81d10bfe079c10389d4845f13cc0a5420780fe35fc177900282e3061403f407180e2377c03f81710a7e13dc57941719bbe14ec57e41638e8a0a6c67d4071840e01fc0b180711b8a140c738407180fe06140b2829f0d9601c40e8890a82c7058c296807f0d1a1d5439c801113a5058e0b18171040f01fc25d853f09ee28b20b8c07f030a05943fe87bd0e9617fc1178e9503b605c45388e710a0609020b8c52d17fe01fa0b1c07f02c606140b241638a5a1b2c03f87fd03ee1ecc3a688af17fe2862090c4e500fd03264c5807f80fe059412d807b04b601fc06482010fae05946ef86850232058c090831b040e1f040b8861f1ed605cc843897e840f14b412a855682e3096c34a812100fe377c0b280c902c608043e98df1001605a412d807f1bbe059406481630a0905a614a8cd705d23c0460a8fad063a0cc40d28e490042315c2a88feb0c9619ec6f08ef31ef5048612d807f1bbe059406480e104021f543a280b70241058e07082010faa1d1405b816302960ba40d38fad02431fe40b440c984021f5405b816500fa188476781630076046464484f9145901fe12d8685023201fc10087d50fae1d1409080a1040e3a540b88bc701920d6c5564171845e037412d82010faa1d1474a8f471e4602841308011133e05c2130c25b04021f543a28cfb0cd23a542d58261157203d432e8ab084c3043412d82010faa1d1467d86690b56098465781730cba0ca2130ccaf0011081e050822f04021f543cb86850232040c7f08a2b06b63d1c050810301ba28e47698a19080610641d08a2e8243081c06e825b00fe08043ea8745016e16ac090810d13aa3d1c0e38caf02d1048612d807f04021f543a285ab10861a3c65185cf038e0adc14d89a280ff048403f82078026269a03fc25b1e8e071c09085bb01ba01fc81b80130c520672090c25b01ba048411785bb00fe02842d5820702f2040c5168a3913c637ac0328a2e840f16ac2e6825b024208bc2c78e58824316ec06e807f014216ac34281191e8e071c2e683c706fe2f1c0908207206e032431482e0824328e40908a2a84bf1d0c32d889111f1096e51b8105006a04342738af081c7038c1dc42538262040a128c2b118b9093e8538ff90c6e3e12039c14500e50376318815508960372126c1050205091e47d858881df398c07741d786b2405c0eb420598a608120ebc07317e50676301860d13b106162778185033a0d2c043419d810e067467c818506a21afc123867b03ae1732123c0130d1e3fdc35f8f7083af004c7fb868f1992396436a843d1e25061627780130ca606140eb8f090886132466483b083af262c5ff81d70ca6004c10dcf09086e39620ebc01302aa194c0508a1b0dba067600981951cb1061600c8e611f420e647cf413584023752077c151020503ae539864e81173a3461f4013833a262c14a8cd7126a0ba40098e650115004e0ce8cd7126a3d3c5e8846d1946004c18d80a10d1e3d1c0eb85ab0daa3c242d9854f04363e8425b82d080ff04d45034013852a0c6c66b868f1c8e1b54009818501d61c7c82b888b1e9e130431c833300fd03ae347831b1c8e028407589350d1e004c07782c7136103be7a784b900ff377c0098e8b0d1e0c6c36a81851c8e01fc309852a80ff064c03f834280270c6c3478e470142004c07782470502286c7a5424781de0c6c3478e471d52)))) (q (q (q (ReplayFast.packedGroup 6 0x15e00f81030052013c086800b005d00ae4fb87531399007e03f802903d6160c02780551bbe007c04b86c919fe083407f802a803f015c03f801f005207ac02780551bbe02646ad805f010a223c08284e71321021608284e7126d017e421805e80af01fc00f802903d6013c02a8ddf01321a5405b80d50396015a03fc01f005207ac02780551bbe026434a80b7001603540e3824303a2036a00fc001005207ac2c1804f00aa08043ea8ddf01321b0c50f807f14aa244403e8a3d135a0c6c0058e29052a007c00b809304b20854042829b130e34142024085809e0154014829504021f543ab82f7063a3b6c1748986803f00a4027805514aa01f44d6800b149221bc10087d31be21f543c58ddf01321a5400f8e51072601640b483892185007e0008a5500fa26b414a8e29063621bc35982010fb61ee46ef80990d2a02dc00f85b11dd2295c09288ad00020a547148091088e193c31386330bc200840f282e6803f00046ff8c6f044a007c2208d4e80ff000402780550b063304437802903d61acc10087d50f16377c04c86c30fae41742d58c19002626b40658a3d1ab6017c5248cc91ca23d3425584c506fe173202fcc1909621534118907080af04344f4405594b2011c52c810d09ce2cba023c1050069010e78085ab1fd60ba41af8047036220b470e40318c4e029a014c029009e010c02f8043006200a403d80da808700c4014804300f62a7c03f8b4700aa18a45a540559bbe026481b8e9300ae071c3ea80971f821d5c65f821500a901fe0148043006201ec033c10509f2264202bc9f71bbe026434a89a9206e3a4c62787d5005608dc3ab8cbf00ab3df45674043806200a40278aa1169a010c000831b169a241c66f874b0b162d2436a81bb210e3e440468b188087013c55089f903a6010c60387490f4e1cf402a84f500b101560e980f1163212740424043809e27e45508b490c42039402a40318052013c0188aa10026015c0338155197e0e9c7fd809915a2185418f8e15210e174c4748043068a0d4c0e387cd02c23512033c04f00bf04345974057809e02845a48aa1002627e46ae815500ab3c8400340318052013c82e8ddf013200c404b81c7002601545e980a1153a270402b8a8680ab00040508013012e153c435810b01fd00c601485ab078e05e437240298002013c52c807b14aa004c4d6905d141a015452480a10206377c04c86c30d32017c7ba80670a6e16ac35b87db0f721cc43ea878b00b233043148a571c2a1bec0f68a1f062e21ac014807f0ba6071c0ec8e970426011411e8031194101fe1bf843d098a0b1430b40779e1210f472c40678c1a016202fc0010142004c43780970a9e21ac07f40558142040c00989ad1bbe026402a8a3d00af015c7ad805880af1b0c23f80670acd01566ef8099197e3fec50f86fb14ad013e27984e5130d00f61bf811480633a4c3e9874d0fb61ee434a83e307b234c42f285e30db2199a015cb171ad218844f040298b72009c11582b104a22fa45ee40238026352a000c04f004600040a280290d1a1a4481640298002008c014814500461b3c69980f7012d00a601183ff01590006011800100520ffc329402980561a34014802302822dfc0b3803f16e100ae347868d0d2202b4251849d00b22e941d78ba10c5e05f2011c023007a00ac00086cf0ca6193405c8e81094a00c2011c03d0056000436786710ca6193425280231f7215dc62b40238002194c368802b1d7200f40008653094a008c3478d6b1f7e06ba027c0010c99008e02b8055007a02b4252804f0cde19b43388235079207ec01182831771015e01e80ad09461294015846b00021b3c368864d050a00c40f7818706b90156000864d00aa18bc7ce405580560a14313855100021b4403f825700aa0c547e9821c80ab2e24347868d116e377c02a40318dc20a1c018405584e2017201ec03d00ed013e269802a807b00ac2698059007a013c05680011736082402f8b86809f02b402c83df00022e7c104805f171100ae01580c3015a1a3c336868d0d2219c402783af086e127402b8188809f00ac02a804f00b20f941ec8001016619345d8820304122e442f68b88816700045cf404f80022e641078bac8057030c02a80ad000200ac5ce820f176500ae000864d07f20fcc25184a507a6067c064802b17322e6c5cb836308c20ef43b6804f01a204dc5be404f82fe013c00088c701662e4c16981bc8057013c06980d708c2083c5d68ba71dfe05fc132802a81af083c5d840c9859e1bdc77640c3815a030c00083c3019204e42518001078603b43688359031e06aa064c00107861a3406485a10051032600081390785030e056819f07e6016402a8517015a067c1f9805500021a3c3488b9517420db462982091705015602a80ad033e0fcc03bc0010c9a18bc5b6868f0d1a1fca02acb6b00022d84056868d0d22030c26d8b6900aa118403b850507a612941fc864d16da2d9c18a8eff1dda1dc45b2826502fe071406b8b5b0306315a03bc68f0d22128c24e8059075e01dc5b640c3827a2d8a059c00102fe07340c88265171902b60008652811f078454b407f80021a3c36881b51612076a02fc04900021a3c368869103b615bc79883b7088a007a01ec05f007a01de03b88cd16d101de1eb83df16cd01ae06080b3092500ae3b881c4800301ac336802b0002) (ReplayFast.packedGroup 6 0x1d142dd84e709c21efc6d480ee810702dc20c899f10ca12cc8008027055e19d46748407089a3c7c484406581c216ec03d853100ba401400182010faa1e2c05b806500b20cac00f8107089a12e4002831d0e4e0ba40e040658b7601ec298849901c2000c10087d50f2e1d14032801f0a8e106400ace39097200540ac40658a2a041c07785010009017607085bb00f614c400182010faa1e5c3a287b5016e01744d280650cf616942e185c50d960dfc08889ab0712016424c8e39003e12b40a685150a223c1c077406580ba16ec298808300ba03842dd807b0a62000c10087d50e8a1ed405b89ab01ca0dfc1c48059093241cc71c89b3003e23d403280ef0a020ce2072c07b04021f543c587b5016e17242e286cb1ec5020e070883b1ab601ec6b783a92105017607085bb00f614c410087d50e8a02dc74681dd06fe04346b789ca800701ec10087d50e8a377c2dd800301c2274402e8e8d136d000e03e807b016e08043ea8ecf0c421cec3da8ddf0b76076c02e8531000623d42e4849d14da0dfc228808319f9031e20180b98a46007a04ac0b7049e0832049c6c3022901c66ef820d18d6412c481405b834e01260728f8100e20124072805b0662198a02dc4f102820694038804909ce155c6ef80e5023e02dc0cb805b012615440734093832e024c0638c290bd202e407580ad003e0d241a78059016e065c04a820502ad025610087dd0f5e1f543a280ef01fa0e748314093869e0b5c68c83cf00423efc45f405b8342069402484e701ca047c05b81971a7e378c7d88fef01d615447bd83cf018a016c17a8fae80e30ba4072404981e6039408f82e9034a012400b82ad1bee01c47ce8711012a3c52024c0e505d203cc273855704021f743d787d50e8a065c0858ef10536024c0e3804100920634278858d18760162049c2e90636025c04981f1217e0972085c0e505d2042c1578ef08217069407282e9021603cc18d811f016e00b40bd81df012e07c46f184f100420d3c02c83cb081e075c30b410b81e60c6c60940f389ce377c07286b50a6203cc2a88853003e03f4831855501e103f603e80f70aaa17cc4db40f78d6a03c2079c4e701ca065c07540f1806e043401740eb8aae02dc073c247026200da072c4f10049038e0a9801e81b70e1402c404794ce011c0958a67021a325c59e40d78a96023a06ac6c30471034e10080228003000407540cb800229ca064c0012149031e0008da48187000465940bd8002144a05cc00109b102ce0008d54815b000442b40a780023d12051c0011e1502660008e28811f0004435408d80023c4203fc0011c35019e00086d480ab0004340404d83a227b2019c6f9009900c62a3801e8047009400986290002009478480230b56016463f821b0ca600cc03b81d4804700940188f4700463c240124031804a00c47a3800102aa02842d58f091cb20f1c06781951d3e2efc2a2834710d639ac750403180260096033808d09c201ec033803112b2016403d803100ce015400f889b053a1a646ef807b01461f4c3a68ff10fba1ebc6f887d50f2e026429785551f8633bc57a839d196e0c8c7f980250ef60584419850d095e102a02ac05500fe004404740a39a3e1f82047c03100f6019c6ef8099011e1f4c68f408f8d6a023c4ac86df0131023e08280bc80ff12cc2a280971b56132a033c4e700fe01ec03380311bbe023c051801104de216483140a38aa200c4047807f00f6019c6ef80110146340c137832520c5028e35a85ac811f01ec047407f9bbe01ec01884e709da4134098801f0aaa2bd410f80a280cf14c402ac03100b201540338097038e377c03d807f17a62aa203fc097038e01ec68f87d50e8a04346038aa515162a5c23f8d8515ea007a033cddf00f601540188067013201fc44d4099820a267203fc07f011b01ec443408580ae007a03fc07f1b0a007a03fcd1f0fa637c457a882f19dd019e018805509ce094c0008ddf00f6413418d810d152e019c723801e80cf347c3ee87af0fa637c42af40578002391a02ac00106361b5400181c70b1600c403d86b5021a2a5c2d6903680630164000807b142201546ef8a690c1a015c298854b10d600c451140579bbe01ec5348e930faa1e2c000831b214a007c03d84970b16290469c8a4c80ab00046ef8a690c1a3a4c3e98df10faa1d5c43c810300aa0c6c14a838d003e1b542a38a410f5a05843e581bb144501566ef8a690c1a3a4c3ea81030fba1ebc3cb85310062288c0088cbf003e2c0c52640318df6299474987d50eae1f8c0188f7c809f10c402c402b87120162014c07b1266080200fc01f005600a4027805504021f5c6ef809920ba1b0c02b89f501962c5403387d50e8a3a540988cbf01e900ae0338057009e01540148ddf013202840f5802b04021f543a2888f1d2a2b3a033c057003e00a4027805504021f543da8ddf01321b0c3eb905d020626b40658a3d00ce0004050849d198a1ac42d8862f203217e462d84cf1f31019e0f5802880af015c033807f000203ca03fc02900ce015c5fe804f00aa025c6c481810142031a033c04f00aa377c04c8029016e0214033808d012e071c81c815c80cf021403f805700ce036a046cbf700ad021602b8013052a295475d804f00aa377c0148e91147a187c106407f809e015402b8223012e071c6ef80990d2a00a405b858b01a9)) (q (ReplayFast.packedGroup 6 0x43d2407d800221ea03dc001193101e600089c480eb000481e407380022b5a038c0010e5101ae000909680cb0004134406180022fc202ec00120f5016e000902c80a700045a4405180022c7a025c001162101260008a8e808300044f2403f8002291201dc001144d00e60008a14806f0004527403380022a62017c00113e100a60008b28804b00045a2402380022b0200ec0011595006e0008a6e801f00044da400385560152000c00f0002009427186b509e210e2000c0010016000c44384f1003a008c02d811f016e01cc00d40238d6a00045fb815a803b0004005831b0006025c011801d110d008e01f8e0b00e9007602d811f00370ba40a340158aaa00e2007c01300030004001800f005e076c5328097002a008c50884e31bbe293453486fb1446035c00880650039005601781db012e003c001887904021f743d7864714d2005400f8f6f0832151c0088efd0972007476f85511386017407d8e45037d0056001800f005e21e43238a6904021f743d78015003a01246d48a4d09ce00ea00ac003001e00bc43c8001002a191c02c81db012e00a424e84e120fa29344288033020e0dfc744801a802b003c001802f03b6025c35a84e31bbe29345348015003e012427480f0802b126420c854700220052017cf47005e00dc0f5802f1cc200a400780dd0002028409a87d31be21f543cb801d1da6100c20c801f008228a40a6805f0ea22942020ced30832007c67786270b7900de730803700f600bc2d58843008232bc07f4041805e39842d58843190e029a01bc02f0b56210c7ba85cd18e2033c74f80ad177d00be00785ab0002100401480dd014204d43ea801d0d0a00bc0678e591d3e06547eb831d0c4e1f2450b8a6d148e26dc0f680528053003c00080030d0a02dc3018a6513663d1c2d580dd005e3c240e38a6d0052290a007c0010006003c01b804b0082180c0868b3a8097000c4434041825601040e580371bbe003c0ed809709e2016401280d305721f543ed87450e6201c474a805b023e34f4672805102ce326c01f8c1109da03442ab825308fa017408981171d35010601b800f00062d5a01bc00f0006138c06987d50e8a00dc02089cf1d1a041427380048083076c65f8096806f003c0ed809709c6034c3ea874500063a5465f810509ce259a007c041001e072c2d580dd0142012c01782010faa1d1415b80370cd20a6c3748837003e1974045404b8082210c04b80ff1cc23c8c0258f5b190e41c4011404b812e210c02080ff1da6037400781cb0b56012c011819501560c7431380610e8637c425f807c80c3301c7468a748097080405681630fa90106421835b005e008c82b806b1cb236ec0ca400f801e025c0e38ddf0b56210c020804b0046173482b806b074a39640ca8e9f063a36ec7eb862700c21d0c6f884bf0be501866038e8d1371012e10081eb0faa1d14746810d13950106007809700023d6c0ce8078801f00bc0f58d5b00be377c01781eb104a08043eb8f7500b20284020842100061a142ab87c10de618942ab82010fba1ebc3ed87730faa1d140008131021a04044f7884513e6272c23e805d0096374c0e783210392003c0cc83bb090601841f4407b9df63c2203cc1c70002037409a87d50e8a0adc14d85ab1eb620dc01140718006418a032c049003d014e210809d1fc202245b740018002014c0ba80248003019414a807120020194317831b0001019603282ab081901c60298d050a61019603285b1122a02b43588055095601c407b854b0c5e1274747808d079901c62d8801f1bbe080402980030cba418a032c5b1015a02cc358805500ca119420b80971efe4004486837880cb14c4029c5b100f1012668f87dd0f5e1f543cb8b02808302dc01740399dfa007a01bc151006d00be7ba802280530dfc049400380f603cc03d8029012e000c18d82010faa1d1401485bb038e00e4020861f005e0324038402f84021f543a281c7016e00e402086570d6a24440174041805228ec0708e8d157500e60018295063616ec01c82e90dfa01247d640398052043408380388053000c18d8003017a00a47868094805302f4001807b0b7603bc39680fd003e057c029824b048a3774020807b0b76020c0778fbf00ca000c39682010faa02dc0e3903b01fa038c3a28e8d01ea06dc2b7805907121e5c35a80291d964004005840301c900a6071805900f602dc04181b704021f5481d837f047600a40cb8b7280a7038c02c800300f616ec04180ef0e5a08043ea80b7038e40ec1bf80fd0e8a3a3405e80f5036e15bc1c583810fba1ebc3cb842119fa3e2415b866905460a8408580bf015e3e5476882330476014c014858702de154c3bb840b02c21442085ccfd0ade3e247df810b16120964846809118ad042e02c8e0b051e378442040fd86320aac008822717c503ce005800281df000c18d82951b7e019c075c4470ca5039e3278f0118ad039601782b70cd20a6c288850b02923da404540e389322f4400140958a8e3b84246408380f6000c5fb8037063608043e98df1052a06cc843801f071a377c10087d50f162944195805900fb13c40f14065867e1ab42db405d84021f4c6f880b7140a3954492862701c5000e03d8ddf0b76000c310807d0a6213847b78094800701740e8807b000616ec29880e100ca26ac041801f00ba08043ee87af0faa) (ReplayFast.packedGroup 6 0x16ac081840300c6207c038877f007e036c0d6401d9bbe006c3618019001e00340e388f103b63dd42d58f09007a00fa00ac17719f900366ef805b002a155c00d86c300323d1c0078001045a022c00e81750019007600c8f470111005600c80150396023200ac05b0032001c2ab800b042e0072009c0650d9a1d2c009400d806e013c005c0190016188c03e80388017002c00680388017006400580010c420232005c019000e002c0038039003a00540038039014204340048081029a097c00940158072377c03c400b8b56002a009ce8d0039002e02f8026800f016c00380030016017404780750025002e00180110016377c0f58093021a00bc10c8024800f002c00181eb0126005418b806700621b14008800700f9005618b80670016000c03e862100ee0002006c10d0095002e008800b03d618a2005c08b1bbe006c3618003006e00e447880910002004c05085ab00c6040a001c00309ca138c00685ad09ca006400681db09ca003400c8089002a11ec6bf800b0a9a028c329401589ce002c6b7800d09ca0044005802300020dfc21b8ddf003232fc03290010116249c31080830071002e272800d008a377c00a800109c6004400580330051002e0088ddf0002002c362809500c9008e272800d1b0e01140444015801a1394022805c801b3c2427184e519f2138400184e7006a0054011802d001a01240528b0e805b00d43298fbd05e23b0447e4023802a139c00184dd025203e42638f46802b132427383ad1f4233e427084e309ca000c25880b5002a13740918899005a173c0dc8054802b02bc0348d5f006a194c17889c911f9002e0448e208007005400186b3001612c483c807f03b1005600183ad1e11000e27280030a9a002c02e8bc909c6139c01a80610d8a15342a4852d0fce1ebc039824d00420b7a001c00b0962138427284e309ce132c0008bc9006a0dfc6ef80970c42004400a80030b4a008c0e985c70f4e207c02040238022377c081801b0336035436182490aa2155401080b900e200fa00ac011000218846ef8bc9013a014c00d80d5002a008a029cddf00ca014a04ec0010c42040c07a81d30139008e6ef8065000218845e48023003600fc29c8021103e1fbc3bf85510aaa031c21640239bbe0194000862103a61edc29c8023013b2b9420687f2812f1394005800f09ce041401a401d821a0072048c019045a003a02dc4ed00b500ee0a781050075016e27084eb00b5020601b81cb005d01ce082803e80d731942848bea8083041400d400d89ca138c006807b000100360208d09075a0064006404189ca0104048808a8083139404583a30bfe0002014c03f008200a4361810e804f01c40188e5f00e602e40138ff48027025c42185ab019e17341ca8d0b0b9e004c72c8e9f00d6415c04040038d66000a04bc0130b56173406785cf1cb207640388d07012b018404740638d861f943ca86e717521a6c20190010115016603180588123181402c407b8c16016203ac5070a9d007e292801e80e714a400f40718832007a035c41b003d01862a2801e80bf12e400f4057840e0062021cd61027d00ee2dd87c2807300640078623007e18840008ddf0036278c03b808f003e00ec00c800f0c42188c000803f0142356c081801505f200e4021851500be00da021c0a901161a6c00c879b0f2e1fec3d58e490db636a418e8627006a3f5c7b28e43008620b4209811b1d8500562a8801480a71edc000401180a21384008405180c200447b7806a809303a406c40118022014c0288557074e2f82008c05100a6004400080510aae014c365807300f6138c02c860b03a24204572404789de13cc73e4033870e0162010c47f00b1006618d80190192007c022802100b2004c0008cd7052a2f447a78ebb17de12542538071075e0a0406281a306ba062c3b186130c5e022c2fe8d2e80330a5432980190042286c009804919ae05ac18d8295126a3a840fe88dd05d207a200cc033008a008418d82950026081400c88ad1c9e194a019c0450042108402480590026000418d8cd7052a01d41c48009006602446e1806702d6015c223801f01ce011a019c045001201242ab831b19ae0a5412c865308f612842488dc3012a0094174814300660d7434e831d00ae2ebc00f407586360a5403380eb052a194c14a831b04b2019c2a380490942124403a8095982a20f47d6407582860d740c58c80809301140108504808b002c18d8f6d052a194c14a804501da376c27382f0808b0a54010831b008a377c0248cbf1d4101263448e6b210e12a2022c31b210e3054754802105e2069414a8ea08043415c022822100ea008475481a109c6016a010cd0520ae011411080750182335c0108de9009236fc18d8067052a2f4422380ba8093037c024407599ae113a024c4e3008a089c03282951cca071c00980011a0a022c2d3831b00ce14b4024803f00ea187c6fa404980b604340244079821a0092022d0570636019c66b82950026096412b8639008a11043968d4e8093004c00080490c3e01e40198013000207dc682808a80f3004c00081d10092187c18d8cd7052a29f40d482e9217601947e880791c95012627182951cca012a023c0470a9a00cc01282f90039011e014804905f2008a000c001008d024e00080cc806b000401a408d800208a2045c0010c29022600088b68107))) (q (q (ReplayFast.packedGroup 4 0x46000829500262f4402382eb144a3f02006c00b00060132005c00109d6040c277800b0042000c2798793001a004404280011bbe000c27981e300021b14005847b09d6040c0018557013600546d487ab18da2f444d540158002041c04d401180021a9400886c0801b000427980030019002e00081851bbe026c2778059002e005426b84d109d6040c27980031316070c7948c6318ca002c5268a690aaa007c01883af1482036c62a400b9bbe000435286c1013613bc02c84eb020613cc001800718aa002c0f1814f0aaa00c200ac00109d6026c27984ef00260bac00a88c5069a389c6b98043002e0d4c02c8c6301da1fb4763800b11da032c0358030802f000427984ef0006003a00ac0010136004c279800309de00540078b0e800f00042778003000e110c005401580020bac27984eb0206026c27783731a6601b40378017016207cc0cd816c8027021c00040118da6002e00082ef1316000c0618bff1796002c04f906b001e00046ef818503c6076c863831f1b01003e000807b001b0614443400b89de0002003c001030a0eba000c00300a2000400681c711e2377c00580130032001a000c0110032001c0068019002a0074006800f011600746ef801b0d8600340e3800b00021fcc829400f806e00640078ddf003623c400580a11da6) (ReplayFast.packedGroup 2 0xa545e8804700223d3c00a800f000e002a006c001000a004c1778003030a2f447a78047052a00440038015110e003c015800b9b4636dc1018c54800b00040c2800100260bbc0058017000a042400640178002004c1778003001e000400981db05de000c0058b8b00b6221c11f859e802b000400982eb20a9)) (q (ReplayFast.packedGroup 1 0x400982ef00060bac002800d1bbe061402b8bd11e9e0264004847b0c4e027c44381e30d3a001c01d80310f520b0c44040078002000c00982ef000a) (ReplayFast.packedGroup 0 0x109de))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27204 : (runProg 6 (evenMask 217) (s27204,get4 s27204 0) p27204).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H4_R1_H4_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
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
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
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
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2878 := (m.sepC 55 (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [60] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  intro h10 h14 h20 h28 h30 h64 h78 h84 h90 h96 h107 h108 h116 h117 h120
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u74 := (R u10 Z440 10)
  have u32 := (R u96 Z1606 96)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u128 := (R u126 (R u120 (R u96 Z3305 96) 120) 126)
  have u118 := (R u126 (R u120 (R u117 Z2800 117) 120) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s27204 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3915,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u20 Z974 20),Z5302,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R Z1867 u116 116),(R Z6791 u116 116),(R Z1867 u116 116),(R Z1867 u116 116)⟩,Z2674⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4308 u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1171 71),Z5452,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2045,Z6924,Z2045,Z2045⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨(R u14 (R u10 Z446 10) 14),Z4628,(R u14 (R u10 Z446 10) 14),(R u14 (R u10 Z446 10) 14)⟩,⟨Z1476,Z5696,Z1476,Z1476⟩,⟨(R u108 Z2286 108),Z7299,(R u108 Z2286 108),(R u108 Z2286 108)⟩,Z3353⟩,⟨⟨(R u71 Z733 71),Z4851,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1715,(R Z6342 u116 116),Z1715,Z1715⟩,⟨Z2451,(R Z7537 u116 116),Z2451,Z2451⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4010,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u117 Z1053 117),(R Z5333 u90 90),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1924,Z6813,Z1924,Z1924⟩,(R u62 Z2790 62)⟩,⟨⟨(R u7 Z305 7),Z4376,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u57 Z1244 57),Z5486,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u120 Z2072 120),Z6963,(R u120 Z2072 120),(R u120 Z2072 120)⟩,(R u121 Z3045 121)⟩,⟨⟨Z531,Z4703,Z531,Z531⟩,⟨Z1568,Z5738,Z1568,Z1568⟩,⟨Z2339,(R Z7341 u116 116),Z2339,Z2339⟩,Z3430⟩,⟨⟨(R u96 Z790 96),Z4903,(R u96 Z790 96),(R u96 Z790 96)⟩,⟨Z1751,(R Z6538 u28 28),Z1751,Z1751⟩,⟨(R u108 Z2498 108),(R Z7596 u28 28),(R u108 Z2498 108),(R u108 Z2498 108)⟩,Z3753⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4200,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1101 u30 30),(R Z5367 u90 90),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1959,(R Z6843 u28 28),Z1959,Z1959⟩,(R u117 Z2862 117)⟩,⟨⟨(R u71 Z331 71),Z4470,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1363 u28 28),Z5540,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u121 Z2128 121),(R Z7007 u116 116),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R (R Z3119 u116 116) u128 128)⟩,⟨⟨(R u108 Z590 108),(R Z4787 u90 90),(R u108 Z590 108),(R u108 Z590 108)⟩,⟨Z1598,Z5781,Z1598,Z1598⟩,⟨(R u62 (R u14 Z2368 14) 62),Z7412,(R u62 (R u14 Z2368 14) 62),(R u62 (R u14 Z2368 14) 62)⟩,Z3546⟩,⟨⟨(R u65 Z853 65),Z5214,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1790 u43 43),(R Z6721 u28 28),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2581,(R (R Z7739 u28 28) u116 116),Z2581,Z2581⟩,Z3811⟩⟩,⟨⟨⟨(R u20 Z160 20),(R Z4260 u90 90),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u7 Z1132 7),(R Z5401 u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1995 7),(R Z6872 u116 116),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u57 Z2943 57)⟩,⟨⟨(R u71 Z363 71),Z4532,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1390,Z5656,Z1390,Z1390⟩,⟨(R u108 (R u107 Z2269 107) 108),(R Z7200 u116 116),(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,Z3257⟩,⟨⟨(R u14 (R u10 Z653 10) 14),Z4816,(R u14 (R u10 Z653 10) 14),(R u14 (R u10 Z653 10) 14)⟩,⟨(R (R u96 Z1658 96) u128 128),Z5986,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R Z2426 u43 43),Z7490,(R Z2426 u43 43),(R Z2426 u43 43)⟩,Z3611⟩,⟨⟨(R Z915 u90 90),Z5260,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1830,(R Z6769 u28 28),Z1830,Z1830⟩,⟨Z2635,(R Z7817 u116 116),Z2635,Z2635⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3966,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u20 Z982 20),(R Z5316 u90 90),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1893,(R Z6796 u28 28),Z1893,Z1893⟩,(R u20 Z2681 20)⟩,⟨⟨(R u14 Z267 14),Z4324,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1182,Z5457,Z1182,Z1182⟩,⟨(R Z2054 u56 56),(R Z6936 u28 28),(R Z2054 u56 56),(R Z2054 u56 56)⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u10 Z456 10),Z4648,(R u10 Z456 10),(R u10 Z456 10)⟩,⟨Z1487,Z5707,Z1487,Z1487⟩,⟨Z2310,Z7309,Z2310,Z2310⟩,Z3380⟩,⟨⟨(R u71 Z742 71),Z4861,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1726,(R Z6394 u116 116),Z1726,Z1726⟩,⟨(R (R Z2477 u44 44) u64 64),Z7567,(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4022,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u117 Z1064 117),(R Z5339 u90 90),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1931,Z6823,Z1931,Z1931⟩,Z2842⟩,⟨⟨(R u7 Z317 7),Z4384,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u57 Z1254 57),Z5498,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2078,Z6975,Z2078,Z2078⟩,(R u121 Z3055 121)⟩,⟨⟨Z540,Z4731,Z540,Z540⟩,⟨(R u96 Z1580 96),Z5752,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R Z2346 u125 125),(R Z7359 u28 28),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3458⟩,⟨⟨(R u96 Z804 96),(R Z5197 u90 90),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1756,Z6602,Z1756,Z1756⟩,⟨(R u121 Z2535 121),(R Z7625 u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4216,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1107,(R Z5374 u90 90),Z1107,Z1107⟩,⟨Z1968,Z6851,Z1968,Z1968⟩,(R u120 Z2914 120)⟩,⟨⟨(R u7 Z335 7),Z4490,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1369,Z5545,Z1369,Z1369⟩,⟨(R u108 Z2173 108),Z7017,(R u108 Z2173 108),(R u108 Z2173 108)⟩,(R u62 Z3181 62)⟩,⟨⟨Z599,(R Z4792 u90 90),Z599,Z599⟩,⟨(R u96 Z1635 96),Z5821,(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨(R u126 Z2386 126),(R Z7421 u116 116),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3568⟩,⟨⟨(R u20 Z866 20),Z5224,(R u20 Z866 20),(R u20 Z866 20)⟩,⟨(R u107 Z1799 107),Z6726,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2586,(R (R Z7746 u28 28) u116 116),Z2586,Z2586⟩,Z3825⟩⟩,⟨⟨⟨Z189,(R Z4275 u90 90),Z189,Z189⟩,⟨(R u7 Z1141 7),(R Z5407 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2010 71),Z6903,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u71 Z367 71),Z4560,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u96 Z1426 96),Z5664,(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R u108 (R u107 Z2273 107) 108),(R Z7252 u28 28),(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨(R (R u14 Z676 14) u30 30),Z4821,(R (R u14 Z676 14) u30 30),(R (R u14 Z676 14) u30 30)⟩,⟨(R u1 Z1674 1),Z6002,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2431,Z7501,Z2431,Z2431⟩,Z3642⟩,⟨⟨(R u20 Z919 20),Z5269,(R u20 Z919 20),(R u20 Z919 20)⟩,⟨(R Z1843 u44 44),Z6774,(R Z1843 u44 44),(R Z1843 u44 44)⟩,Z2655,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3988 u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R u20 Z992 20) u28 28),(R Z5321 u90 90),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨Z1899,(R Z6804 u116 116),Z1899,Z1899⟩,(R u117 Z2758 117)⟩,⟨⟨Z289,Z4340,Z289,Z289⟩,⟨(R u120 (R u96 Z1217 96) 120),Z5463,(R u120 (R u96 Z1217 96) 120),(R u120 (R u96 Z1217 96) 120)⟩,⟨(R u120 Z2059 120),Z6940,(R u120 Z2059 120),(R u120 Z2059 120)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨Z514,Z4674,Z514,Z514⟩,⟨(R Z1497 u125 125),Z5715,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2320,(R Z7318 u116 116),Z2320,Z2320⟩,Z3386⟩,⟨⟨(R u71 Z749 71),Z4877,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1735,(R Z6442 u116 116),Z1735,Z1735⟩,⟨Z2482,(R Z7586 u116 116),Z2482,Z2482⟩,Z3713⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z4031,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨Z1077,(R Z5356 u90 90),Z1077,Z1077⟩,⟨Z1948,Z6831,Z1948,Z1948⟩,(R u120 (R u117 Z2853 117) 120)⟩,⟨⟨(R u71 Z321 71),Z4399,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 Z1279 121),Z5524,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z6990 u116 116),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,(R u121 Z3059 121)⟩,⟨⟨Z551,Z4772,Z551,Z551⟩,⟨(R u96 Z1584 96),Z5767,(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R u62 Z2354 62),Z7378,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3512⟩,⟨⟨(R u1 Z817 1),(R Z5202 u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1760,(R Z6646 u116 116),Z1760,Z1760⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7692 u28 28),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3763⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4235,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1114,(R Z5381 u90 90),Z1114,Z1114⟩,⟨(R Z1976 u118 118),Z6858,(R Z1976 u118 118),(R Z1976 u118 118)⟩,(R (R u120 (R Z2929 u116 116) 120) u128 128)⟩,⟨⟨(R u7 Z339 7),Z4508,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1374,Z5564,Z1374,Z1374⟩,⟨(R u108 (R u107 Z2219 107) 108),(R Z7029 u116 116),(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,(R u126 Z3206 126)⟩,⟨⟨Z618,(R Z4798 u90 90),Z618,Z618⟩,⟨(R u96 Z1643 96),Z5830,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2401,(R (R Z7451 u28 28) u116 116),Z2401,Z2401⟩,Z3575⟩,⟨⟨(R u20 Z879 20),Z5234,(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1814,Z6749,Z1814,Z1814⟩,⟨(R Z2611 u118 118),(R Z7754 u28 28),(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3854⟩⟩,⟨⟨⟨Z194,(R Z4285 u90 90),Z194,Z194⟩,⟨(R u7 Z1148 7),Z5419,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2018 71),Z6912,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u121 Z2952 121)⟩,⟨⟨(R u10 (R u1 Z389 1) 10),Z4568,(R u10 (R u1 Z389 1) 10),(R u10 (R u1 Z389 1) 10)⟩,⟨(R (R Z1444 u84 84) u90 90),Z5670,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u108 (R u107 Z2277 107) 108),(R Z7270 u116 116),(R u108 (R u107 Z2277 107) 108),(R u108 (R u107 Z2277 107) 108)⟩,Z3323⟩,⟨⟨(R u7 Z713 7),Z4839,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1694 65),(R Z6062 u28 28),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2437,(R Z7512 u28 28),Z2437,Z2437⟩,Z3651⟩,⟨⟨Z961,Z5275,Z961,Z961⟩,⟨Z1848,Z6781,Z1848,Z1848⟩,(R Z2660 u116 116),Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3996,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1028,(R Z5328 u90 90),Z1028,Z1028⟩,⟨(R u117 Z1905 117),Z6809,(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R (R (R u117 Z2767 117) u118 118) u125 125)⟩,⟨⟨Z296,Z4351,Z296,Z296⟩,⟨(R u120 (R u96 Z1228 96) 120),Z5471,(R u120 (R u96 Z1228 96) 120),(R u120 (R u96 Z1228 96) 120)⟩,⟨(R u120 Z2068 120),Z6950,(R u120 Z2068 120),(R u120 Z2068 120)⟩,(R u57 Z3022 57)⟩,⟨⟨(R Z519 u43 43),Z4688,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u126 Z1535 126),Z5730,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2325,(R Z7330 u116 116),Z2325,Z2325⟩,Z3424⟩,⟨⟨(R u14 Z762 14),Z4887,(R u14 Z762 14),(R u14 Z762 14)⟩,⟨Z1744,Z6502,Z1744,Z1744⟩,⟨Z2489,(R Z7591 u28 28),Z2489,Z2489⟩,Z3737⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4191 u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1086,(R Z5362 u90 90),Z1086,Z1086⟩,⟨Z1952,(R Z6839 u28 28),Z1952,Z1952⟩,(R u120 Z2857 120)⟩,⟨⟨(R u71 Z326 71),Z4415,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1341,Z5531,Z1341,Z1341⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z6995 u28 28),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,(R (R Z3093 u28 28) u64 64)⟩,⟨⟨(R u108 Z579 108),Z4778,(R u108 Z579 108),(R u108 Z579 108)⟩,⟨(R u96 Z1589 96),Z5773,(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨(R u62 Z2362 62),Z7399,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3525⟩,⟨⟨(R u65 Z845 65),Z5208,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1764,Z6716,Z1764,Z1764⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7712,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3780⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4252,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1126 u118 118),(R Z5395 u90 90),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u7 Z1987 7),Z6864,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u57 Z2939 57)⟩,⟨⟨(R u7 Z343 7),Z4516,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1379,Z5576,Z1379,Z1379⟩,⟨(R u108 (R u107 Z2223 107) 108),(R Z7178 u28 28),(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,Z3231⟩,⟨⟨(R Z646 u78 78),Z4807,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R (R u96 Z1654 96) u128 128),Z5962,(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨Z2411,Z7469,Z2411,Z2411⟩,Z3593⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5253,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1822,Z6759,Z1822,Z1822⟩,⟨Z2620,(R Z7801 u116 116),Z2620,Z2620⟩,Z3861⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4292 u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1163 71),Z5444,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2023 71),Z6920,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u65 Z427 65),Z4584,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1470 u30 30),Z5686,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u108 Z2281 108),Z7294,(R u108 Z2281 108),(R u108 Z2281 108)⟩,Z3337⟩,⟨⟨(R u7 Z720 7),Z4844,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1703 65),(R Z6226 u116 116),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2441,(R Z7522 u28 28),Z2441,Z2441⟩,Z3668⟩,⟨⟨(R Z968 u84 84),Z5290,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u108 Z1855 108),Z6785,(R u108 Z1855 108),(R u108 Z1855 108)⟩,Z2665,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3931,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u20 Z976 20),Z5306,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1871,Z6792,Z1871,Z1871⟩,(R u20 Z2675 20)⟩,⟨⟨Z247,(R Z4311 u90 90),Z247,Z247⟩,⟨(R u71 Z1172 71),Z5453,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2048,Z6925,Z2048,Z2048⟩,Z2965⟩,⟨⟨(R u14 (R u10 Z447 10) 14),Z4631,(R u14 (R u10 Z447 10) 14),(R u14 (R u10 Z447 10) 14)⟩,⟨Z1481,Z5697,Z1481,Z1481⟩,⟨(R u108 Z2287 108),Z7300,(R u108 Z2287 108),(R u108 Z2287 108)⟩,Z3355⟩,⟨⟨(R u71 Z736 71),Z4853,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1720,(R Z6362 u28 28),Z1720,Z1720⟩,⟨Z2454,Z7547,Z2454,Z2454⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4011,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1054,(R Z5334 u90 90),Z1054,Z1054⟩,⟨Z1925,(R Z6816 u116 116),Z1925,Z1925⟩,(R u62 Z2792 62)⟩,⟨⟨(R u7 Z306 7),Z4379,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u57 Z1245 57),Z5487,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u120 Z2073 120),Z6964,(R u120 Z2073 120),(R u120 Z2073 120)⟩,(R u121 Z3046 121)⟩,⟨⟨(R u107 Z532 107),Z4704,(R u107 Z532 107),(R u107 Z532 107)⟩,⟨Z1571,Z5741,Z1571,Z1571⟩,⟨(R Z2342 u125 125),(R Z7343 u28 28),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3451⟩,⟨⟨(R u96 Z794 96),(R Z5193 u90 90),(R u96 Z794 96),(R u96 Z794 96)⟩,⟨Z1752,(R Z6542 u28 28),Z1752,Z1752⟩,⟨(R Z2504 u128 128),(R Z7610 u116 116),(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3754⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4212,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1102 u30 30),(R Z5368 u90 90),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1961,(R (R Z6846 u28 28) u116 116),Z1961,Z1961⟩,(R u117 Z2863 117)⟩,⟨⟨(R u71 Z332 71),Z4472,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1364 u28 28),Z5541,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u10 Z2145 10),Z7011,(R u10 Z2145 10),(R u10 Z2145 10)⟩,(R u62 (R u57 Z3125 57) 62)⟩,⟨⟨(R u108 Z591 108),(R Z4788 u90 90),(R u108 Z591 108),(R u108 Z591 108)⟩,⟨Z1605,Z5782,Z1605,Z1605⟩,⟨(R u126 Z2377 126),(R Z7413 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3563⟩,⟨⟨(R u65 Z854 65),Z5216,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1791 u43 43),Z6723,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2582,(R Z7741 u28 28),Z2582,Z2582⟩,Z3816⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z4266 u90 90),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R u7 Z1135 7),(R Z5402 u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1996 7),(R Z6876 u116 116),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u57 Z2944 57)⟩,⟨⟨(R u71 Z364 71),Z4535,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1391,Z5658,Z1391,Z1391⟩,⟨(R u108 (R u107 Z2270 107) 108),Z7203,(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨(R u14 Z654 14),Z4818,(R u14 Z654 14),(R u14 Z654 14)⟩,⟨(R u1 Z1663 1),(R Z5990 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u107 Z2428 107),(R Z7491 u28 28),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3613⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z5262,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1831,Z6771,Z1831,Z1831⟩,⟨Z2637,(R Z7821 u116 116),Z2637,Z2637⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3982,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u20 Z983 20),(R Z5317 u90 90),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R Z1894 u53 53),Z6799,(R Z1894 u53 53),(R Z1894 u53 53)⟩,(R u20 Z2682 20)⟩,⟨⟨Z270,Z4328,Z270,Z270⟩,⟨(R u20 Z1183 20),Z5458,(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨(R Z2055 u56 56),Z6937,(R Z2055 u56 56),(R Z2055 u56 56)⟩,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨(R u14 (R u10 Z458 10) 14),Z4652,(R u14 (R u10 Z458 10) 14),(R u14 (R u10 Z458 10) 14)⟩,⟨Z1490,Z5710,Z1490,Z1490⟩,⟨Z2316,(R Z7310 u28 28),Z2316,Z2316⟩,Z3382⟩,⟨⟨(R u71 Z745 71),Z4862,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1728,(R Z6395 u116 116),Z1728,Z1728⟩,⟨(R Z2478 u64 64),(R Z7568 u28 28),(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4023,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 Z1067 117),(R Z5352 u90 90),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1937,Z6824,Z1937,Z1937⟩,Z2843⟩,⟨⟨(R u71 Z318 71),Z4391,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 Z1274 121),Z5502,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2083,(R Z6980 u116 116),Z2083,Z2083⟩,(R u121 (R u107 Z3056 107) 121)⟩,⟨⟨Z546,Z4732,Z546,Z546⟩,⟨(R u96 Z1581 96),Z5761,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R Z2347 u125 125),(R (R Z7360 u28 28) u116 116),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3469⟩,⟨⟨(R Z806 u78 78),(R Z5198 u90 90),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1757,Z6610,Z1757,Z1757⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7636,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3759⟩⟩,⟨⟨⟨(R Z87 u74 74),Z4224,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨Z1108,(R Z5375 u90 90),Z1108,Z1108⟩,⟨(R Z1971 u118 118),(R Z6854 u116 116),(R Z1971 u118 118),(R Z1971 u118 118)⟩,(R (R u120 (R (R Z2925 u116 116) u118 118) 120) u128 128)⟩,⟨⟨(R u7 Z336 7),Z4492,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1370,Z5549,Z1370,Z1370⟩,⟨(R Z2187 u74 74),(R Z7020 u116 116),(R Z2187 u74 74),(R Z2187 u74 74)⟩,(R u62 Z3191 62)⟩,⟨⟨(R u14 Z605 14),(R Z4793 u90 90),(R u14 Z605 14),(R u14 Z605 14)⟩,⟨(R u96 Z1637 96),Z5823,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u126 Z2388 126),Z7437,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3570⟩,⟨⟨(R u20 Z875 20),Z5225,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R u107 Z1802 107),Z6728,(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨Z2596,(R Z7749 u28 28),Z2596,Z2596⟩,Z3830⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4276 u90 90),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u7 Z1143 7),(R Z5410 u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2012 71),(R Z6907 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u57 Z2948 57)⟩,⟨⟨(R u71 Z368 71),Z4564,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u96 Z1427 96),Z5665,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u108 (R u107 Z2274 107) 108),(R (R Z7255 u28 28) u116 116),(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,Z3319⟩,⟨⟨Z705,Z4824,Z705,Z705⟩,⟨(R u1 Z1675 1),Z6018,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u107 Z2433 107),(R Z7502 u28 28),(R u107 Z2433 107),(R u107 Z2433 107)⟩,Z3644⟩,⟨⟨(R u20 Z922 20),Z5270,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R Z1844 u44 44),(R Z6777 u116 116),(R Z1844 u44 44),(R Z1844 u44 44)⟩,Z2656,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3991,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R u20 Z994 20) u28 28),(R Z5322 u90 90),(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,⟨(R u117 Z1900 117),Z6806,(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u117 Z2761 117)⟩,⟨⟨Z292,Z4344,Z292,Z292⟩,⟨(R u96 Z1222 96),Z5465,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u120 Z2062 120),Z6946,(R u120 Z2062 120),(R u120 Z2062 120)⟩,Z3018⟩,⟨⟨(R Z515 u43 43),Z4675,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R Z1498 u125 125),Z5716,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2321,Z7320,Z2321,Z2321⟩,Z3388⟩,⟨⟨(R u71 Z751 71),Z4881,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1739,Z6450,Z1739,Z1739⟩,⟨Z2484,(R Z7588 u28 28),Z2484,Z2484⟩,Z3715⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4042,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1079,(R Z5357 u90 90),Z1079,Z1079⟩,⟨Z1949,Z6832,Z1949,Z1949⟩,(R u120 (R u117 Z2854 117) 120)⟩,⟨⟨(R u71 Z322 71),Z4400,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 Z1280 121),Z5525,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2115 121),(R Z6992 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u121 (R u107 Z3060 107) 121)⟩,⟨⟨(R u10 Z557 10),Z4773,(R u10 Z557 10),(R u10 Z557 10)⟩,⟨(R u96 Z1585 96),Z5768,(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R u62 Z2356 62),(R Z7381 u116 116),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3519⟩,⟨⟨(R u1 Z823 1),(R Z5203 u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1761,(R Z6702 u116 116),Z1761,Z1761⟩,⟨(R u121 Z2547 121),(R (R Z7695 u28 28) u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3775⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4236,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1116,(R Z5390 u90 90),Z1116,Z1116⟩,⟨(R u7 Z1981 7),Z6860,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R (R u120 (R (R Z2930 u116 116) u118 118) 120) u128 128)⟩,⟨⟨(R u7 Z340 7),Z4511,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1375,Z5565,Z1375,Z1375⟩,⟨(R u108 (R u107 Z2220 107) 108),(R Z7036 u116 116),(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,(R u126 Z3209 126)⟩,⟨⟨Z638,Z4799,Z638,Z638⟩,⟨(R u96 Z1644 96),Z5837,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2403,Z7454,Z2403,Z2403⟩,Z3579⟩,⟨⟨Z882,Z5247,Z882,Z882⟩,⟨Z1818,(R Z6754 u28 28),Z1818,Z1818⟩,⟨(R (R Z2612 u116 116) u118 118),(R (R Z7757 u28 28) u116 116),(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,Z3858⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4287 u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1149 7),Z5420,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2019 71),(R Z6915 u116 116),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u121 Z2953 121)⟩,⟨⟨(R u10 (R u1 Z392 1) 10),Z4570,(R u10 (R u1 Z392 1) 10),(R u10 (R u1 Z392 1) 10)⟩,⟨Z1447,Z5671,Z1447,Z1447⟩,⟨(R u108 (R u107 Z2278 107) 108),(R Z7276 u116 116),(R u108 (R u107 Z2278 107) 108),(R u108 (R u107 Z2278 107) 108)⟩,Z3325⟩,⟨⟨(R u7 Z714 7),Z4841,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1695 65),Z6074,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u107 Z2438 107),Z7513,(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3656⟩,⟨⟨(R Z964 u84 84),Z5276,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u108 Z1849 108),Z6782,(R u108 Z1849 108),(R u108 Z1849 108)⟩,(R Z2661 u116 116),Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4002,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1044,(R Z5329 u90 90),Z1044,Z1044⟩,⟨(R u117 Z1911 117),Z6810,(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R (R (R u117 Z2769 117) u118 118) u125 125)⟩,⟨⟨(R Z297 u78 78),Z4352,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1235,Z5472,Z1235,Z1235⟩,⟨Z2069,(R Z6957 u116 116),Z2069,Z2069⟩,(R u57 Z3029 57)⟩,⟨⟨Z525,Z4691,Z525,Z525⟩,⟨(R u126 (R u96 Z1541 96) 126),Z5731,(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,⟨Z2330,Z7332,Z2330,Z2330⟩,Z3425⟩,⟨⟨(R u14 Z771 14),Z4892,(R u14 Z771 14),(R u14 Z771 14)⟩,⟨Z1746,Z6506,Z1746,Z1746⟩,⟨(R u108 Z2491 108),(R Z7592 u28 28),(R u108 Z2491 108),(R u108 Z2491 108)⟩,Z3739⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),(R Z4192 u90 90),(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨Z1088,(R Z5363 u90 90),Z1088,Z1088⟩,⟨Z1954,(R Z6840 u28 28),Z1954,Z1954⟩,(R u120 Z2858 120)⟩,⟨⟨(R u71 Z327 71),Z4416,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1355,Z5532,Z1355,Z1355⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z6996 u28 28),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,(R (R (R Z3094 u28 28) u44 44) u64 64)⟩,⟨⟨(R u108 Z581 108),Z4782,(R u108 Z581 108),(R u108 Z581 108)⟩,⟨Z1591,Z5774,Z1591,Z1591⟩,⟨(R u62 (R u14 Z2364 14) 62),Z7400,(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,Z3528⟩,⟨⟨(R u65 Z847 65),Z5210,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1768,Z6718,Z1768,Z1768⟩,⟨Z2560,Z7713,Z2560,Z2560⟩,Z3782⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4255 u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1127 u118 118),(R Z5396 u90 90),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u7 Z1990 7),Z6866,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u57 Z2940 57)⟩,⟨⟨(R u7 Z344 7),Z4524,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1386,Z5586,Z1386,Z1386⟩,⟨(R u108 (R u107 Z2224 107) 108),(R Z7192 u28 28),(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,(R Z3232 u64 64)⟩,⟨⟨(R Z647 u78 78),Z4811,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R (R u96 Z1655 96) u128 128),Z5970,(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨Z2415,(R Z7472 u116 116),Z2415,Z2415⟩,Z3594⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5256,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1824,(R Z6762 u116 116),Z1824,Z1824⟩,⟨Z2623,(R Z7806 u116 116),Z2623,Z2623⟩,Z3862⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4294 u90 90),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1165 71),Z5447,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2030,Z6921,Z2030,Z2030⟩,(R u121 Z2961 121)⟩,⟨⟨(R u65 Z430 65),Z4588,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1471 u30 30),Z5691,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u108 Z2282 108),Z7295,(R u108 Z2282 108),(R u108 Z2282 108)⟩,Z3339⟩,⟨⟨(R u7 Z722 7),Z4847,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1704 65),Z6294,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2443,(R Z7523 u28 28),Z2443,Z2443⟩,Z3670⟩,⟨⟨Z969,Z5292,Z969,Z969⟩,⟨Z1857,Z6786,Z1857,Z1857⟩,Z2668,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3935,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u20 Z977 20),(R Z5313 u90 90),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1873,Z6793,Z1873,Z1873⟩,(R u20 Z2676 20)⟩,⟨⟨Z263,Z4315,Z263,Z263⟩,⟨(R u71 Z1174 71),Z5454,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2052,Z6926,Z2052,Z2052⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R u14 (R u10 Z452 10) 14),Z4643,(R u14 (R u10 Z452 10) 14),(R u14 (R u10 Z452 10) 14)⟩,⟨Z1484,Z5700,Z1484,Z1484⟩,⟨(R u108 Z2294 108),Z7307,(R u108 Z2294 108),(R u108 Z2294 108)⟩,Z3359⟩,⟨⟨(R u71 Z739 71),Z4857,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1723,(R Z6363 u28 28),Z1723,Z1723⟩,⟨Z2463,(R Z7550 u116 116),Z2463,Z2463⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4012,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u117 Z1056 117),(R Z5335 u90 90),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1928,Z6818,Z1928,Z1928⟩,(R (R Z2795 u53 53) u56 56)⟩,⟨⟨(R u7 Z314 7),Z4380,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u57 Z1248 57),Z5488,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u120 Z2075 120),Z6965,(R u120 Z2075 120),(R u120 Z2075 120)⟩,(R u121 (R u107 Z3047 107) 121)⟩,⟨⟨(R u107 Z535 107),Z4707,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1572,Z5742,Z1572,Z1572⟩,⟨(R Z2344 u125 125),(R Z7353 u28 28),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3452⟩,⟨⟨(R u96 Z801 96),(R Z5194 u90 90),(R u96 Z801 96),(R u96 Z801 96)⟩,⟨Z1754,(R (R Z6562 u28 28) u116 116),Z1754,Z1754⟩,⟨Z2507,Z7613,Z2507,Z2507⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4213,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1103,(R Z5371 u90 90),Z1103,Z1103⟩,⟨Z1963,Z6848,Z1963,Z1963⟩,(R u117 Z2864 117)⟩,⟨⟨(R u71 Z333 71),Z4474,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1365 u28 28),Z5543,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2157 u44 44),(R Z7014 u116 116),(R Z2157 u44 44),(R Z2157 u44 44)⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨(R u108 Z592 108),(R Z4789 u90 90),(R u108 Z592 108),(R u108 Z592 108)⟩,⟨(R u96 Z1633 96),Z5788,(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨(R u126 Z2380 126),Z7414,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3564⟩,⟨⟨(R u65 Z856 65),Z5221,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u107 Z1793 107),Z6724,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2584,(R Z7742 u28 28),Z2584,Z2584⟩,Z3823⟩⟩,⟨⟨⟨Z163,(R Z4272 u90 90),Z163,Z163⟩,⟨(R u7 Z1137 7),(R Z5403 u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1997 7),(R Z6881 u116 116),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u57 Z2945 57)⟩,⟨⟨(R u71 Z365 71),Z4547,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1392,Z5661,Z1392,Z1392⟩,⟨(R u108 (R u107 Z2271 107) 108),(R Z7213 u116 116),(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R u14 (R u10 Z657 10) 14),Z4819,(R u14 (R u10 Z657 10) 14),(R u14 (R u10 Z657 10) 14)⟩,⟨(R u1 Z1666 1),Z5994,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2429,Z7494,Z2429,Z2429⟩,Z3620⟩,⟨⟨Z917,Z5266,Z917,Z917⟩,⟨Z1834,Z6772,Z1834,Z1834⟩,⟨Z2638,(R Z7825 u116 116),Z2638,Z2638⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3983,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u20 Z986 20),(R Z5319 u90 90),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R Z1897 u53 53),Z6800,(R Z1897 u53 53),(R Z1897 u53 53)⟩,(R u20 Z2686 20)⟩,⟨⟨Z285,Z4331,Z285,Z285⟩,⟨(R (R Z1206 u32 32) u56 56),Z5459,(R (R Z1206 u32 32) u56 56),(R (R Z1206 u32 32) u56 56)⟩,⟨Z2057,Z6938,Z2057,Z2057⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u14 (R u10 Z459 10) 14),Z4655,(R u14 (R u10 Z459 10) 14),(R u14 (R u10 Z459 10) 14)⟩,⟨(R Z1495 u125 125),Z5711,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2318,Z7311,Z2318,Z2318⟩,Z3384⟩,⟨⟨(R u71 Z746 71),Z4866,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1729,Z6406,Z1729,Z1729⟩,⟨(R (R Z2480 u44 44) u64 64),(R Z7578 u28 28),(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4026,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1070,(R Z5353 u90 90),Z1070,Z1070⟩,⟨Z1945,(R Z6829 u28 28),Z1945,Z1945⟩,(R (R Z2848 u53 53) u56 56)⟩,⟨⟨(R u71 Z319 71),Z4392,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u121 Z1276 121),Z5521,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u57 Z2089 57),Z6983,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u121 Z3057 121)⟩,⟨⟨(R u10 Z547 10),(R Z4768 u90 90),(R u10 Z547 10),(R u10 Z547 10)⟩,⟨(R u96 Z1582 96),Z5762,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨Z2348,Z7372,Z2348,Z2348⟩,Z3471⟩,⟨⟨Z811,(R Z5200 u90 90),Z811,Z811⟩,⟨Z1758,(R Z6622 u116 116),Z1758,Z1758⟩,⟨(R u121 Z2541 121),(R (R Z7650 u28 28) u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3760⟩⟩,⟨⟨⟨Z88,Z4231,Z88,Z88⟩,⟨Z1110,(R Z5376 u90 90),Z1110,Z1110⟩,⟨(R Z1974 u118 118),Z6856,(R Z1974 u118 118),(R Z1974 u118 118)⟩,(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128)⟩,⟨⟨(R u7 Z337 7),Z4495,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1372,Z5550,Z1372,Z1372⟩,⟨(R u108 (R u107 Z2216 107) 108),Z7021,(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩,⟨⟨(R u14 Z609 14),(R Z4794 u90 90),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R u96 Z1638 96),Z5826,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u126 Z2391 126),(R Z7442 u116 116),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3572⟩,⟨⟨(R u20 Z877 20),Z5227,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R u107 Z1805 107),(R Z6729 u116 116),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R (R Z2607 u116 116) u118 118),(R (R Z7752 u28 28) u116 116),(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,Z3833⟩⟩,⟨⟨⟨(R Z191 u84 84),(R Z4283 u90 90),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u7 Z1145 7),(R Z5411 u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2013 71),Z6909,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u121 Z2949 121)⟩,⟨⟨(R u71 Z369 71),Z4566,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1430,Z5666,Z1430,Z1430⟩,⟨(R u108 (R u107 Z2275 107) 108),Z7266,(R u108 (R u107 Z2275 107) 108),(R u108 (R u107 Z2275 107) 108)⟩,Z3321⟩,⟨⟨(R u7 Z707 7),Z4825,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1689 65),(R Z6022 u116 116),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u107 Z2434 107),Z7503,(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3645⟩,⟨⟨(R u20 Z926 20),Z5271,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1845,Z6779,Z1845,Z1845⟩,Z2658,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3992,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1023,(R Z5325 u90 90),Z1023,Z1023⟩,⟨Z1902,Z6807,Z1902,Z1902⟩,(R u117 Z2764 117)⟩,⟨⟨(R Z294 u78 78),Z4347,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u120 (R u96 Z1223 96) 120),Z5466,(R u120 (R u96 Z1223 96) 120),(R u120 (R u96 Z1223 96) 120)⟩,⟨(R u120 Z2064 120),Z6947,(R u120 Z2064 120),(R u120 Z2064 120)⟩,(R u57 Z3019 57)⟩,⟨⟨(R Z517 u43 43),Z4676,(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R Z1499 u125 125),Z5725,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2322,(R Z7322 u28 28),Z2322,Z2322⟩,Z3390⟩,⟨⟨Z754,Z4882,Z754,Z754⟩,⟨Z1741,(R Z6494 u28 28),Z1741,Z1741⟩,⟨(R u108 Z2485 108),(R Z7589 u28 28),(R u108 Z2485 108),(R u108 Z2485 108)⟩,Z3733⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z4044,(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨Z1082,(R Z5358 u90 90),Z1082,Z1082⟩,⟨Z1950,Z6834,Z1950,Z1950⟩,(R u120 (R u117 Z2855 117) 120)⟩,⟨⟨(R u71 Z324 71),Z4403,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1282 u90 90),Z5526,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u121 Z2117 121),(R Z6993 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3071⟩,⟨⟨Z577,Z4774,Z577,Z577⟩,⟨(R u96 Z1586 96),Z5769,(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨(R u62 (R u14 Z2358 14) 62),(R Z7390 u116 116),(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,Z3521⟩,⟨⟨(R u65 Z840 65),(R Z5206 u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1762,Z6714,Z1762,Z1762⟩,⟨(R u121 Z2548 121),Z7698,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3776⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4247,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1119,(R Z5391 u90 90),Z1119,Z1119⟩,⟨(R u7 Z1984 7),(R Z6861 u116 116),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u57 Z2936 57)⟩,⟨⟨(R u7 Z341 7),Z4512,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1376,Z5566,Z1376,Z1376⟩,⟨(R u108 (R u107 Z2221 107) 108),Z7173,(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128)⟩,⟨⟨Z641,Z4801,Z641,Z641⟩,⟨(R u96 Z1646 96),Z5855,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2404,Z7461,Z2404,Z2404⟩,Z3589⟩,⟨⟨Z897,Z5248,Z897,Z897⟩,⟨Z1819,Z6756,Z1819,Z1819⟩,⟨Z2613,(R (R Z7761 u28 28) u116 116),Z2613,Z2613⟩,Z3859⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4288 u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1158 71),Z5421,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2021 71),Z6918,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u1 Z398 1),Z4571,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1461,Z5681,Z1461,Z1461⟩,⟨(R u108 Z2279 108),Z7278,(R u108 Z2279 108),(R u108 Z2279 108)⟩,Z3326⟩,⟨⟨(R u7 Z716 7),Z4842,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1698 65),Z6174,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u107 Z2439 107),Z7515,(R u107 Z2439 107),(R u107 Z2439 107)⟩,Z3663⟩,⟨⟨(R Z966 u84 84),Z5285,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1851,(R Z6783 u28 28),Z1851,Z1851⟩,(R Z2663 u116 116),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4004,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1046 u53 53),(R Z5330 u90 90),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u117 Z1914 117),Z6811,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R (R (R u117 Z2770 117) u118 118) u125 125)⟩,⟨⟨(R Z298 u78 78),Z4363,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u57 Z1239 57),Z5481,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u120 Z2070 120),Z6959,(R u120 Z2070 120),(R u120 Z2070 120)⟩,(R u57 Z3031 57)⟩,⟨⟨(R u107 Z526 107),Z4692,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1553,Z5732,Z1553,Z1553⟩,⟨Z2332,(R Z7333 u28 28),Z2332,Z2332⟩,Z3427⟩,⟨⟨(R u14 Z773 14),Z4893,(R u14 Z773 14),(R u14 Z773 14)⟩,⟨Z1749,Z6522,Z1749,Z1749⟩,⟨(R u108 Z2493 108),(R Z7594 u28 28),(R u108 Z2493 108),(R u108 Z2493 108)⟩,Z3741⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z4196,(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,⟨Z1092,(R Z5365 u90 90),Z1092,Z1092⟩,⟨Z1955,(R Z6841 u28 28),Z1955,Z1955⟩,(R u120 Z2859 120)⟩,⟨⟨(R u71 Z329 71),Z4419,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1358,Z5534,Z1358,Z1358⟩,⟨(R u121 (R u107 Z2125 107) 121),(R (R Z6999 u28 28) u116 116),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,(R (R (R Z3097 u28 28) u44 44) u64 64)⟩,⟨⟨(R u108 Z582 108),(R Z4784 u90 90),(R u108 Z582 108),(R u108 Z582 108)⟩,⟨Z1592,Z5777,Z1592,Z1592⟩,⟨(R u62 Z2365 62),(R Z7409 u116 116),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3531⟩,⟨⟨(R u65 Z849 65),Z5211,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1787 u43 43),Z6719,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2566,(R Z7716 u116 116),Z2566,Z2566⟩,Z3783⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4256 u90 90),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1128 u118 118),(R Z5397 u90 90),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u7 Z1992 7),(R Z6867 u116 116),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u57 Z2941 57)⟩,⟨⟨(R u71 Z361 71),Z4528,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1388,Z5653,Z1388,Z1388⟩,⟨(R u108 (R u107 Z2225 107) 108),Z7195,(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,(R Z3233 u64 64)⟩,⟨⟨(R Z649 u78 78),Z4814,(R Z649 u78 78),(R Z649 u78 78)⟩,⟨(R (R u96 Z1656 96) u128 128),Z5974,(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨Z2417,(R Z7481 u116 116),Z2417,Z2417⟩,Z3595⟩,⟨⟨(R Z913 u84 84),Z5257,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1825,Z6764,Z1825,Z1825⟩,⟨Z2632,(R Z7810 u116 116),Z2632,Z2632⟩,Z3863⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4295 u90 90),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1167 71),Z5448,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2035,(R Z6922 u28 28),Z2035,Z2035⟩,(R u121 Z2962 121)⟩,⟨⟨(R u65 Z431 65),Z4624,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1472 u30 30),Z5692,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u108 Z2283 108),(R Z7297 u28 28),(R u108 Z2283 108),(R u108 Z2283 108)⟩,Z3341⟩,⟨⟨(R u7 Z723 7),Z4848,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1706,Z6306,Z1706,Z1706⟩,⟨(R u107 Z2444 107),(R Z7525 u28 28),(R u107 Z2444 107),(R u107 Z2444 107)⟩,Z3672⟩,⟨⟨(R u20 Z971 20),Z5298,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u108 Z1859 108),Z6787,(R u108 Z1859 108),(R u108 Z1859 108)⟩,Z2669,Z3895⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3955,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u20 Z980 20),(R Z5315 u90 90),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1876,Z6795,Z1876,Z1876⟩,Z2680⟩,⟨⟨Z266,Z4316,Z266,Z266⟩,⟨(R u71 Z1175 71),Z5456,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2053 u56 56),Z6934,(R Z2053 u56 56),(R Z2053 u56 56)⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R u14 (R u10 Z453 10) 14),Z4644,(R u14 (R u10 Z453 10) 14),(R u14 (R u10 Z453 10) 14)⟩,⟨Z1485,Z5701,Z1485,Z1485⟩,⟨Z2295,Z7308,Z2295,Z2295⟩,Z3373⟩,⟨⟨(R u71 Z740 71),Z4860,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1724,Z6374,Z1724,Z1724⟩,⟨(R (R Z2475 u44 44) u64 64),(R Z7559 u116 116),(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4018,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u117 Z1058 117),(R Z5338 u90 90),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1930,Z6822,Z1930,Z1930⟩,Z2825⟩,⟨⟨(R u7 Z315 7),Z4383,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u57 Z1253 57),Z5494,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u120 Z2076 120),(R Z6969 u116 116),(R u120 Z2076 120),(R u120 Z2076 120)⟩,(R u121 Z3048 121)⟩,⟨⟨(R u107 Z538 107),Z4708,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R Z1574 u32 32),Z5746,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R Z2345 u125 125),(R Z7355 u28 28),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3456⟩,⟨⟨(R u96 Z803 96),(R Z5196 u90 90),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1755,(R Z6594 u116 116),Z1755,Z1755⟩,⟨(R u57 Z2509 57),(R Z7616 u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3757⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4215,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1105,(R Z5372 u90 90),Z1105,Z1105⟩,⟨Z1965,Z6849,Z1965,Z1965⟩,(R u117 Z2865 117)⟩,⟨⟨Z334,Z4476,Z334,Z334⟩,⟨Z1368,Z5544,Z1368,Z1368⟩,⟨(R u108 Z2164 108),Z7016,(R u108 Z2164 108),(R u108 Z2164 108)⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨(R Z593 u74 74),(R Z4791 u90 90),(R Z593 u74 74),(R Z593 u74 74)⟩,⟨(R u96 Z1634 96),Z5817,(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R u126 Z2382 126),Z7416,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3566⟩,⟨⟨Z864,Z5223,Z864,Z864⟩,⟨(R u107 Z1796 107),Z6725,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2585,(R Z7743 u28 28),Z2585,Z2585⟩,Z3824⟩⟩,⟨⟨⟨(R Z188 u84 84),(R Z4274 u90 90),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u7 Z1139 7),(R Z5406 u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2007 71),Z6901,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u57 Z2946 57)⟩,⟨⟨(R u71 Z366 71),Z4548,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1393,Z5662,Z1393,Z1393⟩,⟨(R u108 (R u107 Z2272 107) 108),(R Z7217 u28 28),(R u108 (R u107 Z2272 107) 108),(R u108 (R u107 Z2272 107) 108)⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨(R u14 (R u10 Z663 10) 14),Z4820,(R u14 (R u10 Z663 10) 14),(R u14 (R u10 Z663 10) 14)⟩,⟨(R u1 Z1672 1),Z5998,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2430,(R Z7499 u116 116),Z2430,Z2430⟩,Z3632⟩,⟨⟨(R u20 Z918 20),Z5267,(R u20 Z918 20),(R u20 Z918 20)⟩,⟨Z1837,Z6773,Z1837,Z1837⟩,⟨Z2651,(R Z7830 u116 116),Z2651,Z2651⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3986 u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u20 Z989 20),(R Z5320 u90 90),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z1898,Z6801,Z1898,Z1898⟩,(R u117 Z2757 117)⟩,⟨⟨Z286,Z4332,Z286,Z286⟩,⟨(R u120 Z1212 120),Z5462,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2058,Z6939,Z2058,Z2058⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨Z493,Z4667,Z493,Z493⟩,⟨(R Z1496 u125 125),Z5712,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2319,Z7313,Z2319,Z2319⟩,Z3385⟩,⟨⟨(R u71 Z748 71),Z4867,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1732,(R Z6410 u28 28),Z1732,Z1732⟩,⟨(R u108 Z2481 108),Z7581,(R u108 Z2481 108),(R u108 Z2481 108)⟩,Z3712⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4030,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1076,(R Z5355 u90 90),Z1076,Z1076⟩,⟨Z1946,Z6830,Z1946,Z1946⟩,(R u120 (R u117 Z2852 117) 120)⟩,⟨⟨(R u71 Z320 71),Z4396,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 Z1277 121),Z5522,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 Z2100 57),Z6985,(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R u121 (R u107 Z3058 107) 121)⟩,⟨⟨(R u10 Z548 10),Z4770,(R u10 Z548 10),(R u10 Z548 10)⟩,⟨(R u96 Z1583 96),Z5766,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R u62 Z2351 62),(R Z7375 u116 116),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3505⟩,⟨⟨(R u1 Z814 1),(R Z5201 u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1759,Z6634,Z1759,Z1759⟩,⟨(R u121 Z2542 121),(R Z7689 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3762⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4232,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1113,(R Z5380 u90 90),Z1113,Z1113⟩,⟨(R Z1975 u118 118),Z6857,(R Z1975 u118 118),(R Z1975 u118 118)⟩,(R (R u120 (R Z2928 u118 118) 120) u128 128)⟩,⟨⟨(R u7 Z338 7),Z4496,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1373,Z5560,Z1373,Z1373⟩,⟨(R u108 (R u107 Z2217 107) 108),(R Z7025 u116 116),(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,(R u126 Z3205 126)⟩,⟨⟨Z615,(R Z4797 u90 90),Z615,Z615⟩,⟨(R u96 Z1640 96),Z5827,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R Z2396 u78 78),(R Z7446 u28 28),(R Z2396 u78 78),(R Z2396 u78 78)⟩,Z3574⟩,⟨⟨(R u20 Z878 20),Z5229,(R u20 Z878 20),(R u20 Z878 20)⟩,⟨(R u107 Z1808 107),Z6748,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R (R Z2608 u116 116) u118 118),(R Z7753 u28 28),(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,Z3835⟩⟩,⟨⟨⟨(R Z192 u84 84),(R Z4284 u90 90),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u7 Z1146 7),(R Z5417 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2016 71),Z6911,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u121 Z2951 121)⟩,⟨⟨(R u71 Z370 71),Z4567,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u96 Z1439 96),Z5667,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u108 (R u107 Z2276 107) 108),Z7267,(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,Z3322⟩,⟨⟨(R u7 Z710 7),Z4838,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1692 65),Z6051,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2435,(R Z7510 u116 116),Z2435,Z2435⟩,Z3647⟩,⟨⟨Z943,Z5272,Z943,Z943⟩,⟨(R u108 Z1846 108),Z6780,(R u108 Z1846 108),(R u108 Z1846 108)⟩,Z2659,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3995,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1025,(R Z5326 u90 90),Z1025,Z1025⟩,⟨(R u117 Z1903 117),(R Z6808 u28 28),(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R (R (R u117 Z2766 117) u118 118) u125 125)⟩,⟨⟨(R Z295 u78 78),Z4348,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u120 Z1224 120),Z5467,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2067,(R Z6949 u28 28),Z2067,Z2067⟩,(R u57 Z3020 57)⟩,⟨⟨(R Z518 u43 43),Z4687,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R u126 (R u96 Z1530 96) 126),Z5726,(R u126 (R u96 Z1530 96) 126),(R u126 (R u96 Z1530 96) 126)⟩,⟨Z2323,Z7325,Z2323,Z2323⟩,Z3422⟩,⟨⟨Z758,Z4883,Z758,Z758⟩,⟨Z1743,Z6498,Z1743,Z1743⟩,⟨(R u108 Z2487 108),(R Z7590 u28 28),(R u108 Z2487 108),(R u108 Z2487 108)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4046,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1083,(R Z5361 u90 90),Z1083,Z1083⟩,⟨Z1951,(R Z6837 u116 116),Z1951,Z1951⟩,(R u120 Z2856 120)⟩,⟨⟨(R u71 Z325 71),Z4404,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1310 u28 28) u30 30),Z5530,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u121 Z2119 121),(R Z6994 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R (R Z3092 u44 44) u64 64)⟩,⟨⟨Z578,Z4776,Z578,Z578⟩,⟨(R u96 Z1588 96),Z5772,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R u62 Z2360 62),Z7398,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3524⟩,⟨⟨(R u65 Z843 65),(R Z5207 u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1763,Z6715,Z1763,Z1763⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7710 u116 116),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3778⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4248,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1124 u118 118),(R Z5392 u90 90),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u7 Z1986 7),Z6863,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u57 Z2938 57)⟩,⟨⟨(R u7 Z342 7),Z4514,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1378,Z5570,Z1378,Z1378⟩,⟨(R u108 (R u107 Z2222 107) 108),Z7174,(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,Z3211⟩,⟨⟨Z644,Z4803,Z644,Z644⟩,⟨(R u96 Z1649 96),Z5856,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2409,(R Z7466 u116 116),Z2409,Z2409⟩,Z3591⟩,⟨⟨Z909,Z5250,Z909,Z909⟩,⟨Z1821,Z6757,Z1821,Z1821⟩,⟨Z2619,Z7798,Z2619,Z2619⟩,Z3860⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4291 u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1161 71),Z5443,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2022 71),Z6919,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u65 Z424 65),Z4583,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1469 u30 30),Z5685,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u108 Z2280 108),(R Z7285 u116 116),(R u108 Z2280 108),(R u108 Z2280 108)⟩,Z3333⟩,⟨⟨(R u7 Z719 7),Z4843,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1700 65),Z6178,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u107 Z2440 107),(R Z7520 u116 116),(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3665⟩,⟨⟨(R Z967 u84 84),Z5286,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u108 Z1853 108),Z6784,(R u108 Z1853 108),(R u108 Z1853 108)⟩,(R Z2664 u116 116),Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4006,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1051,(R Z5332 u90 90),Z1051,Z1051⟩,⟨Z1919,Z6812,Z1919,Z1919⟩,(R u62 Z2789 62)⟩,⟨⟨(R u7 Z304 7),Z4364,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u57 Z1242 57),Z5482,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2071,(R Z6961 u28 28),Z2071,Z2071⟩,(R u57 Z3033 57)⟩,⟨⟨(R u107 Z529 107),Z4702,(R u107 Z529 107),(R u107 Z529 107)⟩,⟨Z1566,Z5736,Z1566,Z1566⟩,⟨Z2336,Z7337,Z2336,Z2336⟩,Z3428⟩,⟨⟨(R Z783 u32 32),Z4896,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1750,(R Z6526 u116 116),Z1750,Z1750⟩,⟨Z2495,(R (R Z7595 u28 28) u116 116),Z2495,Z2495⟩,Z3750⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4199,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1098 u30 30),(R Z5366 u90 90),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1957,(R Z6842 u28 28),Z1957,Z1957⟩,(R u120 Z2860 120)⟩,⟨⟨(R u71 Z330 71),Z4420,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1361,Z5536,Z1361,Z1361⟩,⟨(R u121 Z2126 121),Z7001,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u108 Z3107 108)⟩,⟨⟨Z589,(R Z4785 u90 90),Z589,Z589⟩,⟨Z1597,Z5778,Z1597,Z1597⟩,⟨(R u62 (R u14 Z2367 14) 62),Z7411,(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,Z3534⟩,⟨⟨(R u65 Z851 65),Z5212,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1788,Z6720,Z1788,Z1788⟩,⟨Z2576,(R Z7725 u116 116),Z2576,Z2576⟩,Z3789⟩⟩,⟨⟨⟨Z141,(R Z4259 u90 90),Z141,Z141⟩,⟨Z1129,(R Z5398 u90 90),Z1129,Z1129⟩,⟨(R u7 Z1993 7),Z6869,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u57 Z2942 57)⟩,⟨⟨(R u71 Z362 71),Z4530,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1389,Z5655,Z1389,Z1389⟩,⟨(R u107 Z2241 107),Z7197,(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R Z3234 u64 64)⟩,⟨⟨(R Z650 u78 78),Z4815,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R (R u96 Z1657 96) u128 128),Z5978,(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨(R Z2423 u43 43),Z7489,(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3596⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5258,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1828,Z6767,Z1828,Z1828⟩,⟨Z2634,(R Z7815 u116 116),Z2634,Z2634⟩,Z3864⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4307 u90 90),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1169 71),Z5449,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2041,Z6923,Z2041,Z2041⟩,(R u121 Z2963 121)⟩,⟨⟨(R Z436 u74 74),Z4627,(R Z436 u74 74),(R Z436 u74 74)⟩,⟨Z1475,Z5693,Z1475,Z1475⟩,⟨(R u108 Z2284 108),Z7298,(R u108 Z2284 108),(R u108 Z2284 108)⟩,Z3351⟩,⟨⟨(R u7 Z725 7),Z4849,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1712,(R Z6310 u28 28),Z1712,Z1712⟩,⟨(R u107 Z2446 107),(R (R Z7529 u28 28) u116 116),(R u107 Z2446 107),(R u107 Z2446 107)⟩,Z3675⟩,⟨⟨(R u20 Z973 20),Z5301,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u108 Z1862 108),Z6788,(R u108 Z1862 108),(R u108 Z1862 108)⟩,(R u20 Z2670 20),Z3914⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27204 ok27204)
