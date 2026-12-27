import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
private def s39529 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3441023) (lf 855780690921766960) (lf 90117)) (node (lf 11208532131) (lf 1144000075715215388) (lf 11208532131) (lf 11208532131)) (node (lf 129206375243971) (lf 8486403096093294919738) (lf 129206375243971) (lf 129206375243971)) (node (lf 69826572574823) (lf 6272613637970259607564) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 139275) (lf 126450682724363) (lf 139275) (lf 139275)) (node (lf 1053944579064422562) (lf 136347495432232) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 14698602707) (lf 8043699260418551283784) (lf 14698602707) (lf 14698602707)) (node (lf 8523800679) (lf 8560081965106489327636) (lf 8523800679) (lf 8523800679))) (node (node (lf 83417800140907063963435012) (lf 1144031962157006934) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12550824099) (lf 1053936877918748716) (lf 12550824099) (lf 12550824099)) (node (lf 8523604059) (lf 8855491115348650704982) (lf 8523604059) (lf 8523604059)) (node (lf 3178773) (lf 8191075029336124031002) (lf 3178773) (lf 3178773))) (node (node (lf 120407194820755) (lf 900803493190172696) (lf 120407194820755) (lf 120407194820755)) (node (lf 140200551866527) (lf 918844280247222324) (lf 140200551866527) (lf 140200551866527)) (node (lf 9076870068535266394278) (lf 828752500516749320) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3490125) (lf 828753601907441700) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1597587) (lf 1026904284635267083) (lf 999903583229689918) (lf 1597587)) (node (lf 88255274378863047984037892) (lf 1144000075715313692) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14027432139) (lf 1035937872303685696) (lf 14027432139) (lf 14027432139)) (node (lf 131407411994799) (lf 8560081960708442816524) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1302663) (lf 1053944574500093963) (lf 1302663) (lf 1302663)) (node (lf 95119165653132) (lf 1144030862041055272) (lf 95119165653132) (lf 95119165653132)) (node (lf 65427317907527) (lf 8855473093253559795784) (lf 65427317907527) (lf 65427317907527)) (node (lf 16712016057) (lf 828747003898052630) (lf 16712016057) (lf 16712016057))) (node (node (lf 10256777031044682629126) (lf 1144050653854679160) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12013854871) (lf 8043735273822407524396) (lf 12013854871) (lf 12013854871)) (node (lf 1144036915530023070) (lf 9150666049822886068324) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3211553) (lf 101165405093914) (lf 3211553) (lf 3211553))) (node (node (lf 88521223348365) (lf 9150485864056349065240) (lf 88521223348365) (lf 88521223348365)) (node (lf 13758963907) (lf 963886874261880884) (lf 13758963907) (lf 13758963907)) (node (lf 66528037642341) (lf 8191147077034557440008) (lf 66528037642341) (lf 66528037642341)) (node (lf 3408225) (lf 1071957877390688292) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1368199) (lf 116557292929064) (lf 936853181466984510) (lf 1368199)) (node (lf 15503581351) (lf 963864884028997672) (lf 15503581351) (lf 15503581351)) (node (lf 14027448523) (lf 1053958868151468096) (lf 14027448523) (lf 14027448523)) (node (lf 1657386792662138960) (lf 8560199054298754662412) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 5436088337) (lf 131948912050187) (lf 5436088337) (lf 5436088337)) (node (lf 16040468655) (lf 1080992560946429992) (lf 16040468655) (lf 16040468655)) (node (lf 712729) (lf 8855419052257054507084) (lf 712729) (lf 712729)) (node (lf 140204310257855) (lf 828753600967917590) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 18143619751945) (lf 954846689523728408) (lf 18143619751945) (lf 18143619751945)) (node (lf 34638576050203) (lf 8486529189186280128556) (lf 34638576050203) (lf 34638576050203)) (node (lf 15772475619) (lf 8559919828922833928200) (lf 15772475619) (lf 15772475619)) (node (lf 3195179) (lf 747685503771656224) (lf 3195179) (lf 3195179))) (node (node (lf 6375858207) (lf 9150611964845915668504) (lf 6375858207) (lf 6375858207)) (node (lf 98530627489893313900199942) (lf 1035947767908483124) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 136904835915977) (lf 8560199052099731406856) (lf 136904835915977) (lf 136904835915977)) (node (lf 3359083) (lf 101166210400294) (lf 3359083) (lf 3359083)))) (node (node (node (lf 106507) (lf 1053936877918584843) (lf 8560289160376162697290) (lf 106507)) (node (lf 90067113590792198824411146) (lf 139646432870440) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 114912724066449) (lf 1144034160575987776) (lf 114912724066449) (lf 114912724066449)) (node (lf 974947) (lf 828750302298767380) (lf 974947) (lf 974947))) (node (node (lf 1812127763) (lf 1144026463994478603) (lf 1812127763) (lf 1812127763)) (node (lf 91882494582086001678942224) (lf 1116987273641361452) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1558297154224275530) (lf 8634112170965712289876) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3227913) (lf 8191210135125922136086) (lf 3227913) (lf 3227913))) (node (node (lf 828750302635278484) (lf 837753097467363352) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 532509) (lf 1035930175722176564) (lf 532509) (lf 532509)) (node (lf 1892455) (lf 8191029983444245594120) (lf 1892455) (lf 1892455)) (node (lf 3408193) (lf 7674701306558673305632) (lf 3408193) (lf 3408193))) (node (node (lf 4362346521) (lf 774704902110019612) (lf 4362346521) (lf 4362346521)) (node (lf 15638077641) (lf 1144042956669141044) (lf 15638077641) (lf 15638077641)) (node (lf 1630363545428901930) (lf 7674512144379207122956) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3539313) (lf 936849888971980842) (lf 3539313) (lf 3539313))))) (node (node (node (node (lf 155655) (lf 702645113813434392) (lf 8781505959779352690736) (lf 155655)) (node (lf 11476983971) (lf 8855274910680699322396) (lf 11476983971) (lf 11476983971)) (node (lf 129207314800843) (lf 9150539925943575281722) (lf 129207314800843) (lf 129207314800843)) (node (lf 110621361578709332299202606) (lf 7453205258689818394636) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 253963) (lf 136348502523956) (lf 253963) (lf 253963)) (node (lf 26941055131661) (lf 1053952271081603112) (lf 26941055131661) (lf 26941055131661)) (node (lf 14698569875) (lf 9150539933640156676168) (lf 14698569875) (lf 14698569875)) (node (lf 16712130775) (lf 7674701299961603538964) (lf 16712130775) (lf 16712130775))) (node (node (lf 117108525670547) (lf 1080983764853276683) (lf 117108525670547) (lf 117108525670547)) (node (lf 1387137825643986964) (lf 7527172396562072010796) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 69825364451415) (lf 9372062999808240975958) (lf 69825364451415) (lf 69825364451415)) (node (lf 3211543) (lf 828753601236353050) (lf 3211543) (lf 3211543))) (node (node (lf 981871590655615122) (lf 981868287690801176) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 4362592305) (lf 1026930672914726964) (lf 4362592305) (lf 4362592305)) (node (lf 1108016365720846502) (lf 8560027915313891016712) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3342673) (lf 765702101304426532) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1409359877) (lf 774704900767711243) (lf 127555697705030) (lf 1409359877)) (node (lf 15302172834) (lf 8855392004271011168284) (lf 15302172834) (lf 15302172834)) (node (lf 114362968260748) (lf 1144024264971190336) (lf 114362968260748) (lf 114362968260748)) (node (lf 140203773452463) (lf 936849886958714892) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1695903) (lf 112155286831115) (lf 1695903) (lf 1695903)) (node (lf 3288719399) (lf 1026940568519524392) (lf 3288719399) (lf 3288719399)) (node (lf 135804653068439) (lf 9150639012831959007304) (lf 135804653068439) (lf 135804653068439)) (node (lf 69826438225983) (lf 6051252714582900473878) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 14429659287) (lf 702645109048705048) (lf 14429659287) (lf 14429659287)) (node (lf 16577257623) (lf 8855392013067104190508) (lf 16577257623) (lf 16577257623)) (node (lf 778273) (lf 9371999958209550696550) (lf 778273) (lf 778273)) (node (lf 3162407) (lf 909811792090808346) (lf 3162407) (lf 3162407))) (node (node (lf 86321998758028) (lf 8855392002071987912728) (lf 86321998758028) (lf 86321998758028)) (node (lf 15369609411) (lf 1053958868151468084) (lf 15369609411) (lf 15369609411)) (node (lf 66527500738601) (lf 909828288926007304) (lf 66527500738601) (lf 66527500738601)) (node (lf 3539297) (lf 1044925280483328036) (lf 3539297) (lf 3539297)))) (node (node (node (lf 40134926082057) (lf 136348502523944) (lf 8191291221909447508030) (lf 40134926082057)) (node (lf 57727112241189) (lf 1144008871808172072) (lf 57727112241189) (lf 57727112241189)) (node (lf 16040714443) (lf 981902372551442496) (lf 16040714443) (lf 16040714443)) (node (lf 1657386792259289136) (lf 8560289126291302236172) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 11879456909) (lf 139646432968715) (lf 11879456909) (lf 11879456909)) (node (lf 12819226791) (lf 1144050653250650152) (lf 12819226791) (lf 12819226791)) (node (lf 991317) (lf 8412679184486756958292) (lf 991317) (lf 991317)) (node (lf 2089201) (lf 8560054944608236683286) (lf 2089201) (lf 2089201))) (node (node (lf 88520954929301) (lf 1080947480969150488) (lf 88520954929301) (lf 88520954929301)) (node (lf 102816351084699) (lf 9371981911925203976236) (lf 102816351084699) (lf 102816351084699)) (node (lf 15772442787) (lf 6493920521460625080328) (lf 15772442787) (lf 15772442787)) (node (lf 3178801) (lf 7674611234566125731872) (lf 3178801) (lf 3178801))) (node (node (lf 14966595743) (lf 774704900767809564) (lf 14966595743) (lf 14966595743)) (node (lf 98531217821735768159698950) (lf 1144034160575987764) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 136905372803273) (lf 8781695088973470040072) (lf 136905372803273) (lf 136905372803273)) (node (lf 3506539) (lf 1044936279760633894) (lf 3506539) (lf 3506539)))) (node (node (node (lf 1155085) (lf 9060220980) (lf 1155085) (lf 1155085)) (node (lf 96218878664867) (lf 981886979388424232) (lf 96218878664867) (lf 96218878664867)) (node (lf 941365585509941392) (lf 1117018059967332416) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1666396739890462770) (lf 7674566191972782178324) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 14161191059) (lf 1080980467862077524) (lf 14161191059) (lf 14161191059)) (node (lf 132503030833297) (lf 7896044227642150830124) (lf 132503030833297) (lf 132503030833297)) (node (lf 12765570287405265141786) (lf 9371999948313946046548) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3178765) (lf 7674755344256643710998) (lf 3178765) (lf 3178765))) (node (node (lf 1269787) (lf 954846689523826712) (lf 1269787) (lf 1269787)) (node (lf 1564735) (lf 1144016568389681204) (lf 1564735) (lf 1564735)) (node (lf 56631493189671) (lf 693629114103578632) (lf 56631493189671) (lf 56631493189671)) (node (lf 3211591) (lf 936836688792567840) (lf 3211591) (lf 3211591))) (node (node (lf 725166411895472272) (lf 9150359765465805717532) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 127557309112456) (lf 900822184887844922) (lf 127557309112456) (lf 127557309112456)) (node (lf 131407411962027) (lf 5682272791614206427148) (lf 131407411962027) (lf 131407411962027)) (node (lf 3252619) (lf 1044928579018211370) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 286739) (lf 774702701744422923) (lf 1071953475719970864) (lf 286739)) (node (lf 15235113123) (lf 954848888547180572) (lf 15235113123) (lf 15235113123)) (node (lf 1053962173398221003) (lf 8486529196882861523002) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 132507192090799) (lf 828753600296828940) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 385055) (lf 102258876825611) (lf 385055) (lf 385055)) (node (lf 3288702989) (lf 1053954470104891432) (lf 3288702989) (lf 3288702989)) (node (lf 14295916693) (lf 9150548940839411433544) (lf 14295916693) (lf 14295916693)) (node (lf 2089207) (lf 999880487445512212) (lf 2089207) (lf 2089207))) (node (node (lf 116558434312338) (lf 1080989263955099748) (lf 116558434312338) (lf 116558434312338)) (node (lf 12819308711) (lf 8486403088396713525292) (lf 12819308711) (lf 12819308711)) (node (lf 122610245099679) (lf 9372063002007264231514) (lf 122610245099679) (lf 122610245099679)) (node (lf 3326231) (lf 7674611231267590848538) (lf 3326231) (lf 3326231))) (node (node (lf 18143888236557) (lf 1080947480969347096) (lf 18143888236557) (lf 18143888236557)) (node (lf 1597507) (lf 1117002666804314164) (lf 1597507) (lf 1597507)) (node (lf 57731273498697) (lf 7674593206973476683784) (lf 57731273498697) (lf 57731273498697)) (node (lf 3359067) (lf 8191147092427720228900) (lf 3359067) (lf 3359067)))) (node (node (node (lf 2483200005) (lf 85766202163211) (lf 1044946176573243466) (lf 2483200005)) (node (lf 10846892702916925472774) (lf 8855419025868775440412) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 6376005711) (lf 1053954470104891456) (lf 6376005711) (lf 6376005711)) (node (lf 9372026984762365821102) (lf 7674701295563557027852) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 1140957193) (lf 117656804573248) (lf 1140957193) (lf 1140957193)) (node (lf 4228243499) (lf 1035953265466703912) (lf 4228243499) (lf 4228243499)) (node (lf 135254360342678) (lf 9372062992111659581512) (lf 135254360342678) (lf 135254360342678)) (node (lf 1720444884026638398) (lf 7674566193072293806102) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 7895918115861830975622) (lf 8486204919017992585240) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1107986675349635222) (lf 8412679162496524402732) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 1859683) (lf 9150666053121420951658) (lf 1859683) (lf 1859683)) (node (lf 3309863) (lf 8560226083593100328986) (lf 3309863) (lf 3309863))) (node (node (lf 2214846487) (lf 8412679151501408124952) (lf 2214846487) (lf 2214846487)) (node (lf 15369674953) (lf 981902372551442484) (lf 15369674953) (lf 15369674953)) (node (lf 62129453998121) (lf 1071957875511640072) (lf 62129453998121) (lf 62129453998121)) (node (lf 3457381) (lf 8560289139485441769508) (lf 3457381) (lf 3457381)))) (node (node (node (lf 79791760605869319544422404) (lf 94567060209708) (lf 1044949469739221062) (lf 79791760605869319544422404)) (node (lf 26940786647049) (lf 116553870114856) (lf 26940786647049) (lf 26940786647049)) (node (lf 5436448841) (lf 1080981565829988416) (lf 5436448841) (lf 5436448841)) (node (lf 16175194321) (lf 828744804740546580) (lf 16175194321) (lf 16175194321))) (node (node (lf 14026940553) (lf 963880280480464968) (lf 14026940553) (lf 14026940553)) (node (lf 1450033) (lf 918828887084269612) (lf 1450033) (lf 1450033)) (node (lf 8120868889) (lf 9150548947436481200212) (lf 8120868889) (lf 8120868889)) (node (lf 3195139) (lf 8781442895090918227990) (lf 3195139) (lf 3195139))) (node (node (lf 101715631349911) (lf 7822194189957278826520) (lf 101715631349911) (lf 101715631349911)) (node (lf 102816283967642) (lf 9372062976718496792620) (lf 102816283967642) (lf 102816283967642)) (node (lf 1603338648727339044) (lf 8559955857719852957704) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3309873) (lf 8560081971703559094304) (lf 3309873) (lf 3309873))) (node (node (lf 12819095703) (lf 954848888546983964) (lf 12819095703) (lf 12819095703)) (node (lf 44535120453641) (lf 1117018059967332404) (lf 44535120453641) (lf 44535120453641)) (node (lf 1117020816129425608) (lf 6051198665889813790732) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3309935) (lf 1044926379994955814) (lf 3309935) (lf 3309935)))) (node (node (node (lf 95118293082253) (lf 116557292929076) (lf 95118293082253) (lf 95118293082253)) (node (lf 129204227498147) (lf 112155286831144) (lf 129204227498147) (lf 129204227498147)) (node (lf 1080978823225868432) (lf 1117019159478976576) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 1859795) (lf 6494001592850987663380) (lf 1859795) (lf 1859795))) (node (node (lf 12013756563) (lf 1144030862041055243) (lf 12013756563) (lf 12013756563)) (node (lf 1080961229026328720) (lf 9371783753541599313964) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 120410684874907) (lf 8412697199984778100822) (lf 120410684874907) (lf 120410684874907)) (node (lf 3293453) (lf 8781587010278994346006) (lf 3293453) (lf 3293453))) (node (node (lf 85232590957989897410068490) (lf 1035911484024455192) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 69823216705567) (lf 117653516058676) (lf 69823216705567) (lf 69823216705567)) (node (lf 131407277777123) (lf 828750301493461000) (lf 131407277777123) (lf 131407277777123)) (node (lf 3342663) (lf 7674755349754201849888) (lf 3342663) (lf 3342663))) (node (node (lf 88521290481808) (lf 954848888547082268) (lf 88521290481808) (lf 88521290481808)) (node (lf 99739700883462732043010058) (lf 981886979388473402) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 130857656139946) (lf 7674521151578461880332) (lf 130857656139946) (lf 130857656139946)) (node (lf 3449251) (lf 8560289142783976652842) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1204359) (lf 900803497418096664) (lf 8560226095687728234544) (lf 1204359)) (node (lf 55528357437477) (lf 1035913683047809052) (lf 55528357437477) (lf 55528357437477)) (node (lf 44535388921869) (lf 954873077803057216) (lf 44535388921869) (lf 44535388921869)) (node (lf 140203907735759) (lf 828755799320117260) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1187975) (lf 963872583899070522) (lf 1187975) (lf 1187975)) (node (lf 97318390243469) (lf 1026937269984591912) (lf 97318390243469) (lf 97318390243469)) (node (lf 6376054855) (lf 8486529204579442917448) (lf 6376054855) (lf 6376054855)) (node (lf 2039929) (lf 8191291198819703324692) (lf 2039929) (lf 2039929))) (node (node (lf 10256524826167014998022) (lf 1080992560946429959) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 16577405095) (lf 8855355984270085161004) (lf 16577405095) (lf 16577405095)) (node (lf 140202699579551) (lf 9371981942711529554020) (lf 140202699579551) (lf 140202699579551)) (node (lf 3277083) (lf 7010555466210603302938) (lf 3277083) (lf 3277083))) (node (node (lf 1946329101) (lf 7896107267041817853976) (lf 1946329101) (lf 1946329101)) (node (lf 1728707) (lf 1053954470104891444) (lf 1728707) (lf 1728707)) (node (lf 62129454243881) (lf 765686708141637640) (lf 62129454243881) (lf 62129454243881)) (node (lf 3490139) (lf 909828290805055524) (lf 3490139) (lf 3490139)))) (node (node (node (lf 319495) (lf 1116978478555529244) (lf 1071971072872398928) (lf 319495)) (node (lf 10847144907794593103878) (lf 94562295316520) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 7449731147) (lf 963886874261880896) (lf 7449731147) (lf 7449731147)) (node (lf 62129856913489) (lf 1044912086343794700) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 2214731785) (lf 125351036977159) (lf 2214731785) (lf 2214731785)) (node (lf 7449600047) (lf 1144039658134208552) (lf 7449600047) (lf 7449600047)) (node (lf 5839167561) (lf 8634031101774372962380) (lf 5839167561) (lf 5839167561)) (node (lf 17114718399) (lf 828752501456273430) (lf 17114718399) (lf 17114718399))) (node (node (lf 1677910037) (lf 774702701744554008) (lf 1677910037) (lf 1677910037)) (node (lf 16644513944) (lf 9371909854331165917228) (lf 16644513944) (lf 16644513944)) (node (lf 15504023779) (lf 6493884492663606050824) (lf 15504023779) (lf 15504023779)) (node (lf 3424553) (lf 738678304516898848) (lf 3424553) (lf 3424553))) (node (node (lf 4228112411) (lf 9150566928849641881624) (lf 4228112411) (lf 4228112411)) (node (lf 125358554284226) (lf 1080981565829988404) (lf 125358554284226) (lf 125358554284226)) (node (lf 136904835916005) (lf 936823494653034504) (lf 136904835916005) (lf 136904835916005)) (node (lf 3408231) (lf 7674638259462424887334) (lf 3408231) (lf 3408231)))) (node (node (node (lf 900803498022609030) (lf 954857688062918700) (lf 1071984262045827142) (lf 900803498022609030)) (node (lf 10920688686960707141640) (lf 126450682724392) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 114912858317001) (lf 1035947767908483136) (lf 114912858317001) (lf 114912858317001)) (node (lf 16175145137) (lf 7010456383720266088468) (lf 16175145137) (lf 16175145137))) (node (node (lf 7674638256168252833928) (lf 981896874993221643) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 62126769446957) (lf 1026915279751774252) (lf 62126769446957) (lf 62126769446957)) (node (lf 8120770585) (lf 8486529211176512684116) (lf 8120770585) (lf 8120770585)) (node (lf 3350935) (lf 999900282413105174) (lf 3350935) (lf 3350935))) (node (node (lf 101715094446217) (lf 8633850929201975492632) (lf 101715094446217) (lf 101715094446217)) (node (lf 483373) (lf 954865381221548084) (lf 483373) (lf 483373)) (node (lf 15638241507) (lf 6493929528659879837704) (lf 15638241507) (lf 15638241507)) (node (lf 3162431) (lf 936849888300892192) (lf 3162431) (lf 3162431))) (node (node (lf 1318945) (lf 1116978477548240924) (lf 1318945) (lf 1318945)) (node (lf 7047094345) (lf 1117019159478976564) (lf 7047094345) (lf 7047094345)) (node (lf 61030076604459) (lf 828743704692031500) (lf 61030076604459) (lf 61030076604459)) (node (lf 3441009) (lf 8781695105466144456742) (lf 3441009) (lf 3441009)))) (node (node (node (lf 94568470151309) (lf 119852807651339) (lf 94568470151309) (lf 94568470151309)) (node (lf 837765199746654370) (lf 125351036977192) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 14430150867) (lf 1144042956669141056) (lf 14430150867) (lf 14430150867)) (node (lf 2023543) (lf 828755799856988180) (lf 2023543) (lf 2023543))) (node (node (lf 29139004497941) (lf 1053959967663112203) (lf 29139004497941) (lf 29139004497941)) (node (lf 3959857203) (lf 963864884029161516) (lf 3959857203) (lf 3959857203)) (node (lf 120410617757850) (lf 8855464093750886432854) (lf 120410617757850) (lf 120410617757850)) (node (lf 3244303) (lf 828750302701420570) (lf 3244303) (lf 3244303))) (node (node (lf 102814874558611) (lf 1143997876691959832) (lf 102814874558611) (lf 102814874558611)) (node (lf 12819325103) (lf 128649974513716) (lf 12819325103) (lf 12819325103)) (node (lf 135805324288167) (lf 8191075019440519381000) (lf 135805324288167) (lf 135805324288167)) (node (lf 3375437) (lf 8781587015776552484896) (lf 3375437) (lf 3375437))) (node (node (lf 2885984291) (lf 1035913683047710748) (lf 2885984291) (lf 2885984291)) (node (lf 113813212455107) (lf 1080966172667019322) (lf 113813212455107) (lf 113813212455107)) (node (lf 1957999) (lf 7010456379322219577356) (lf 1957999) (lf 1957999)) (node (lf 3416479) (lf 936849889374634032) (lf 3416479) (lf 3416479)))))) (node (node (node (node (node (lf 155653) (lf 3473791) (lf 7453340386469849055280) (lf 155653)) (node (lf 11476967587) (lf 837755296893321244) (lf 11476967587) (lf 11476967587)) (node (lf 129207314784459) (lf 7822338323837052616762) (lf 129207314784459) (lf 129207314784459)) (node (lf 69826438324327) (lf 828750301761896460) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 253969) (lf 128651921014836) (lf 253969) (lf 253969)) (node (lf 1417261) (lf 139646432968744) (lf 1417261) (lf 1417261)) (node (lf 14430134467) (lf 7896161336625625464904) (lf 14430134467) (lf 14430134467)) (node (lf 8523800663) (lf 936849887495585812) (lf 8523800663) (lf 8523800663))) (node (node (lf 83418980732527781374738436) (lf 1144031961552699403) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12550824083) (lf 1080958476085624876) (lf 12550824083) (lf 12550824083)) (node (lf 8523604055) (lf 9150639020528540401750) (lf 8523604055) (lf 8523604055)) (node (lf 3195157) (lf 8560009910810986151962) (lf 3195157) (lf 3195157))) (node (node (lf 120409073901723) (lf 918817891968090136) (lf 120409073901723) (lf 120409073901723)) (node (lf 17114325167) (lf 954873077803057204) (lf 17114325167) (lf 17114325167)) (node (lf 1071984270166999206) (lf 738665110377365512) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3178833) (lf 747687702794911780) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1597603) (lf 1080947482513244184) (lf 111063023042630) (lf 1597603)) (node (lf 125905692565667) (lf 8855355975473992138780) (lf 125905692565667) (lf 125905692565667)) (node (lf 114912724082829) (lf 1053952271081603136) (lf 114912724082829) (lf 114912724082829)) (node (lf 140203773485263) (lf 8781442889593360089100) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1433735) (lf 1080966172666970123) (lf 1433735) (lf 1433735)) (node (lf 96768634421388) (lf 1026938369496236072) (lf 96768634421388) (lf 96768634421388)) (node (lf 52232641372183) (lf 9150620998433449492552) (lf 52232641372183) (lf 52232641372183)) (node (lf 136905708339384) (lf 7010456384819777716246) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 10268893331) (lf 702645107438092312) (lf 10268893331) (lf 10268893331)) (node (lf 12819161239) (lf 8412670155297269645356) (lf 12819161239) (lf 12819161239)) (node (lf 1144036915261587614) (lf 9372026978707803340900) (lf 1144036915261587614) (lf 1144036915261587614)) (node (lf 3244321) (lf 936849887898239002) (lf 3244321) (lf 3244321))) (node (node (lf 720662262378037388) (lf 8412634115505134338072) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 14295834819) (lf 981901273039798324) (lf 14295834819) (lf 14295834819)) (node (lf 62129454227529) (lf 8560081958509419560968) (lf 62129454227529) (lf 62129454227529)) (node (lf 3473761) (lf 855774093852000292) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1122313) (lf 117656804573224) (lf 999903577189695550) (lf 1122313)) (node (lf 1035923583015338118) (lf 981879282806915112) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14966989007) (lf 1080980466318344256) (lf 14966989007) (lf 14966989007)) (node (lf 1657386792662138928) (lf 8781559983183671934988) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 5436219409) (lf 136348502523968) (lf 5436219409) (lf 5436219409)) (node (lf 11745452199) (lf 1117021358502264872) (lf 11745452199) (lf 11745452199)) (node (lf 8120885321) (lf 9371972922318135263308) (lf 8120885321) (lf 8120885321)) (node (lf 140203773386943) (lf 747680006213517334) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 2214797333) (lf 963853888912687128) (lf 2214797333) (lf 2214797333)) (node (lf 105015911276715) (lf 8855464070661142249516) (lf 105015911276715) (lf 105015911276715)) (node (lf 15504007363) (lf 5534689829625983565832) (lf 15504007363) (lf 15504007363)) (node (lf 3244331) (lf 8560036935707285307424) (lf 3244331) (lf 3244331))) (node (node (lf 10805829787) (lf 9371972893730832941080) (lf 10805829787) (lf 10805829787)) (node (lf 98531217785703672605851654) (lf 1053962166686400564) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136905372803301) (lf 8191291192222633558024) (lf 136905372803301) (lf 136905372803301)) (node (lf 3391851) (lf 909828290939273254) (lf 3391851) (lf 3391851)))) (node (node (node (lf 221195) (lf 1080958477629521964) (lf 8560289163674697580624) (lf 221195)) (node (lf 90068884478223274941366282) (lf 102258876825640) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 132505178579089) (lf 1035953265466703936) (lf 132505178579089) (lf 132505178579089)) (node (lf 974931) (lf 7010483405318030360596) (lf 974931) (lf 974931))) (node (node (lf 10134659219) (lf 963886877550231636) (lf 10134659219) (lf 10134659219)) (node (lf 91882494649641645491191824) (lf 1144008871808237612) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1558297154224275482) (lf 8855473099850629562452) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3260681) (lf 8560145016600784257046) (lf 3260681) (lf 3260681))) (node (node (lf 828746454143238280) (lf 83567179104280) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 434221) (lf 1053944574500094004) (lf 434221) (lf 434221)) (node (lf 61029942616135) (lf 8559964864919107715080) (lf 61029942616135) (lf 61029942616135)) (node (lf 3522881) (lf 8191210140623480274976) (lf 3522881) (lf 3522881))) (node (node (lf 87045020344130017658339344) (lf 7379472334386467536924) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 14027399305) (lf 1117024657037197364) (lf 14027399305) (lf 14027399305)) (node (lf 1630361895557480490) (lf 8191020978444014092300) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3359091) (lf 999900283755282474) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 155659) (lf 83571943735320) (lf 936845484885590064) (lf 155659)) (node (lf 12013854883) (lf 9150422815860589019164) (lf 12013854883) (lf 12013854883)) (node (lf 129207314768067) (lf 9371900854828492554298) (lf 129207314768067) (lf 129207314768067)) (node (lf 132507192090855) (lf 7674566187574735667212) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 385035) (lf 136347495333899) (lf 385035) (lf 385035)) (node (lf 24741897609229) (lf 1080973869248479272) (lf 24741897609229) (lf 24741897609229)) (node (lf 8043744303020015894674) (lf 9371900862525073948744) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2040055) (lf 8560145015501272629268) (lf 2040055) (lf 2040055))) (node (node (lf 117108525703317) (lf 1144034161180262490) (lf 117108525703317) (lf 117108525703317)) (node (lf 12819308723) (lf 7822320301741961707564) (lf 12819308723) (lf 12819308723)) (node (lf 105785658223678075989245982) (lf 9150612001129799385178) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3227927) (lf 7453232287984164061210) (lf 3227927) (lf 3227927))) (node (node (lf 981886983952621714) (lf 1026904284635594776) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 35738356162593) (lf 1035937872303685684) (lf 35738356162593) (lf 35738356162593)) (node (lf 1908841) (lf 6494001586253917896712) (lf 1908841) (lf 1908841)) (node (lf 3391829) (lf 828759099465662500) (lf 3391829) (lf 3391829)))) (node (node (node (lf 2483101701) (lf 85770967089180) (lf 130854232637510) (lf 2483101701)) (node (lf 125355869642914) (lf 9150539909450900865052) (lf 125355869642914) (lf 125355869642914)) (node (lf 1695823) (lf 954875276826345536) (lf 1695823) (lf 1695823)) (node (lf 9372026984762366017742) (lf 999900281742016524) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1695919) (lf 116553870213127) (lf 1695919) (lf 1695919)) (node (lf 4228259887) (lf 1035947767908483112) (lf 4228259887) (lf 4228259887)) (node (lf 135254830145746) (lf 9371999941716876279880) (lf 135254830145746) (lf 135254830145746)) (node (lf 1720444884563640414) (lf 828750302432985110) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 10671546515) (lf 7822122132363240767512) (lf 10671546515) (lf 10671546515)) (node (lf 855785096216887446) (lf 9150539918246993887276) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 6376005665) (lf 9150666050922397696102) (lf 6376005665) (lf 6376005665)) (node (lf 3211559) (lf 936833390257684506) (lf 3211559) (lf 3211559))) (node (node (lf 87971467526284) (lf 9150539907251877609496) (lf 87971467526284) (lf 87971467526284)) (node (lf 15369674947) (lf 1080980466318344244) (lf 15369674947) (lf 15369674947)) (node (lf 57731139051561) (lf 936849886690279432) (lf 57731139051561) (lf 57731139051561)) (node (lf 3375461) (lf 8191291207615796346916) (lf 3375461) (lf 3375461)))) (node (node (node (lf 79790579942186610048679940) (lf 139646432772107) (lf 1044946171204288582) (lf 79790579942186610048679940)) (node (lf 26940786663433) (lf 102258474123304) (lf 26940786663433) (lf 26940786663433)) (node (lf 16040845519) (lf 1026938369496236096) (lf 16040845519) (lf 16040845519)) (node (lf 16175194345) (lf 8781695091172493295628) (lf 16175194345) (lf 16175194345))) (node (node (lf 14026940557) (lf 918844284206678088) (lf 14026940557) (lf 14026940557)) (node (lf 16040452263) (lf 837764092583641132) (lf 16040452263) (lf 16040452263)) (node (lf 696345) (lf 8486466160781729382484) (lf 696345) (lf 696345)) (node (lf 2040049) (lf 828759098526138390) (lf 2040049) (lf 2040049))) (node (node (lf 84122774184073) (lf 774702702281457688) (lf 84122774184073) (lf 84122774184073)) (node (lf 104466155454634) (lf 8855491092258906521644) (lf 104466155454634) (lf 104466155454634)) (node (lf 8634112179769926238370) (lf 828743704423596040) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3211569) (lf 828759099197227040) (lf 3211569) (lf 3211569))) (node (node (lf 10671579287) (lf 85765396955164) (lf 10671579287) (lf 10671579287)) (node (lf 1646665) (lf 1035953265466703924) (lf 1646665) (lf 1646665)) (node (lf 9150666052579048063176) (lf 5534689831825006821388) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3162479) (lf 1071957877524906022) (lf 3162479) (lf 3162479)))) (node (node (node (lf 80999653353768227677749252) (lf 4295393291) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 102816082665643) (lf 1035930175722176552) (lf 102816082665643) (lf 102816082665643)) (node (lf 8855378520966094717072) (lf 1144039658134208576) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 2023651) (lf 8560009907512451268628) (lf 2023651) (lf 2023651))) (node (node (lf 10403111059) (lf 1080980466318344203) (lf 10403111059) (lf 10403111059)) (node (lf 97318457409680) (lf 8043618180232095678508) (lf 97318457409680) (lf 97318457409680)) (node (lf 122610245066955) (lf 9150666041026793046100) (lf 122610245066955) (lf 122610245066955)) (node (lf 3195149) (lf 8560199059796312801302) (lf 3195149) (lf 3195149))) (node (node (lf 50031738724379) (lf 963853888912785432) (lf 50031738724379) (lf 50031738724379)) (node (lf 35738356244511) (lf 109955995140148) (lf 35738356244511) (lf 35738356244511)) (node (lf 61029808136231) (lf 7674539163777948139528) (lf 61029808136231) (lf 61029808136231)) (node (lf 3227975) (lf 999887084515278880) (lf 3227975) (lf 3227975))) (node (node (lf 725166411895472272) (lf 837755296490618908) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 1663051) (lf 918836583665762362) (lf 1663051) (lf 1663051)) (node (lf 131407411765419) (lf 828744804203675660) (lf 131407411765419) (lf 131407411765419)) (node (lf 3375481) (lf 8191264189316566958122) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 548883) (lf 83571943833624) (lf 7674755358550294872112) (lf 548883)) (node (lf 8338730055520019054755) (lf 963856087936139292) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1053962173263995074) (lf 8855464078357723643962) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 140203907735783) (lf 747674508655378444) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 647199) (lf 900822189115768890) (lf 647199) (lf 647199)) (node (lf 97318390292645) (lf 1117004865827602472) (lf 97318390292645) (lf 97318390292645)) (node (lf 14295908500) (lf 9371909869724328706120) (lf 14295908500) (lf 14295908500)) (node (lf 16577781975) (lf 1071938082557181972) (lf 16577781975) (lf 16577781975))) (node (node (lf 116558702747794) (lf 1080989262411497483) (lf 116558702747794) (lf 116558702747794)) (node (lf 12819308695) (lf 9150485875051465343020) (lf 12819308695) (lf 12819308695)) (node (lf 140202699612367) (lf 8634112179761805312100) (lf 140202699612367) (lf 140202699612367)) (node (lf 3162395) (lf 8191120065332397817882) (lf 3162395) (lf 3162395))) (node (node (lf 15944730714125) (lf 1116976278525181976) (lf 15944730714125) (lf 15944730714125)) (node (lf 5033746499) (lf 1144024264971190324) (lf 5033746499) (lf 5033746499)) (node (lf 57731273498665) (lf 8191102041038283653128) (lf 57731273498665) (lf 57731273498665)) (node (lf 3391835) (lf 8560081973902582349860) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1105927) (lf 918820090991050763) (lf 1071967774337515594) (lf 1105927)) (node (lf 88859811084653856798556166) (lf 8486529180390187106332) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7449747535) (lf 1080976068271767616) (lf 7449747535) (lf 7449747535)) (node (lf 9372026984762097385646) (lf 909804095509413900) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 2214731789) (lf 117653516058635) (lf 2214731789) (lf 2214731789)) (node (lf 7449468971) (lf 1053967664244621352) (lf 7449468971) (lf 7449468971)) (node (lf 135254830145686) (lf 7896161338824648720460) (lf 135254830145686) (lf 135254830145686)) (node (lf 17114783983) (lf 8191075027137100775446) (lf 17114783983) (lf 17114783983))) (node (node (lf 1253401) (lf 8855139800492854706200) (lf 1253401) (lf 1253401)) (node (lf 1107989974287171734) (lf 8634040091381441675308) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 6913040483) (lf 9372026982006338224234) (lf 6913040483) (lf 6913040483)) (node (lf 3326247) (lf 8781587012478017601562) (lf 3326247) (lf 3326247))) (node (node (lf 4228128799) (lf 8634040080386325397528) (lf 4228128799) (lf 4228128799)) (node (lf 15369674957) (lf 1026938369496236084) (lf 15369674957) (lf 15369674957)) (node (lf 66527500509225) (lf 855758700689211400) (lf 66527500509225) (lf 66527500509225)) (node (lf 3506533) (lf 828755801064947750) (lf 3506533) (lf 3506533)))) (node (node (node (lf 79791760605869320014209030) (lf 94562295316491) (lf 1071971067906097222) (lf 79791760605869320014209030)) (node (lf 57727649128485) (lf 117653515960360) (lf 57727649128485) (lf 57727649128485)) (node (lf 7583965261) (lf 1117010363385823296) (lf 7583965261) (lf 7583965261)) (node (lf 16175194289) (lf 7674521155976508391444) (lf 16175194289) (lf 16175194289))) (node (node (lf 11879587985) (lf 1053952271081603083) (lf 11879587985) (lf 11879587985)) (node (lf 62125695688745) (lf 954857684640104492) (lf 62125695688745) (lf 62125695688745)) (node (lf 991305) (lf 9371909876321398472788) (lf 991305) (lf 991305)) (node (lf 3227907) (lf 101165136658454) (lf 3227907) (lf 3227907))) (node (node (lf 101715094462601) (lf 7895981166252251250712) (lf 101715094462601) (lf 101715094462601)) (node (lf 855786745484361882) (lf 102258876825652) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1603338648727339044) (lf 5903633718300100444168) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3326257) (lf 8781442900588476366880) (lf 3326257) (lf 3326257))) (node (node (lf 14966579351) (lf 963856087935942684) (lf 14966579351) (lf 14966579351)) (node (lf 7047028807) (lf 1144039658134208564) (lf 7047028807) (lf 7047028807)) (node (lf 1117024664621465800) (lf 6124985642184786214924) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3342703) (lf 8560226090190170095654) (lf 3342703) (lf 3342703)))) (node (node (node (lf 112710479126669) (lf 116553870114827) (lf 112710479126669) (lf 112710479126669)) (node (lf 129205167038635) (lf 116553870213160) (lf 129205167038635) (lf 129205167038635)) (node (lf 1728595) (lf 1144040757645852736) (lf 1728595) (lf 1728595)) (node (lf 1859763) (lf 828753600833699860) (lf 1859763) (lf 1859763))) (node (node (lf 14161240211) (lf 981902375571374166) (lf 14161240211) (lf 14161240211)) (node (lf 131953275027600) (lf 900814488306450476) (lf 131953275027600) (lf 131953275027600)) (node (lf 122060489244874) (lf 9150566962934502342742) (lf 122060489244874) (lf 122060489244874)) (node (lf 3326221) (lf 8560289131788860375062) (lf 3326221) (lf 3326221))) (node (node (lf 87421711769747) (lf 1053925882802372632) (lf 87421711769747) (lf 87421711769747)) (node (lf 11732417495893935505438) (lf 119852807749684) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 128108608643239) (lf 720650711867850760) (lf 128108608643239) (lf 128108608643239)) (node (lf 3162443) (lf 8560199065293870940192) (lf 3162443) (lf 3162443))) (node (node (lf 88521156264080) (lf 963856087936040988) (lf 88521156264080) (lf 88521156264080)) (node (lf 99740291179273090748661770) (lf 1026922976333267002) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 130857655943338) (lf 8559964867118130970636) (lf 130857655943338) (lf 130857655943338)) (node (lf 3473785) (lf 855785096081817648) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 1335431) (lf 954846692946640920) (lf 8781587024572645507120) (lf 1335431)) (node (lf 55528894308389) (lf 1053928081825726492) (lf 55528894308389) (lf 55528894308389)) (node (lf 182524299550794) (lf 963880277192015936) (lf 182524299550794) (lf 182524299550794)) (node (lf 140203907735727) (lf 7453250294686092181516) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1302673) (lf 981886979388424203) (lf 1302673) (lf 1302673)) (node (lf 792728653582860428) (lf 1035944469373550632) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6376054807) (lf 8855464086054305038408) (lf 6376054807) (lf 6376054807)) (node (lf 206716307161192) (lf 8560226080294565445652) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 84023517438318590189256710) (lf 1080992560946429963) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 16577405079) (lf 9150503889449974857772) (lf 16577405079) (lf 16577405079)) (node (lf 1144036915530088654) (lf 8855491123045232099428) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 3293467) (lf 792718201510559770) (lf 3293467) (lf 3293467))) (node (node (lf 88521223397525) (lf 8043681219631762702360) (lf 88521223397525) (lf 88521223397525)) (node (lf 1859779) (lf 1080976068271767604) (lf 1859779) (lf 1859779)) (node (lf 66527500755017) (lf 828759097586614280) (lf 66527500755017) (lf 66527500755017)) (node (lf 3277151) (lf 936849888569327652) (lf 3277151) (lf 3277151)))) (node (node (node (lf 581639) (lf 102263641554984) (lf 1044957171689521246) (lf 581639)) (node (lf 11745419427) (lf 900814488306286632) (lf 11745419427) (lf 11745419427)) (node (lf 6375989319) (lf 981901273039798336) (lf 6375989319) (lf 6375989319)) (node (lf 62129856913457) (lf 1071933684510670860) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 3288473609) (lf 125351036977163) (lf 3288473609) (lf 3288473609)) (node (lf 11879702699) (lf 1053968763756265512) (lf 11879702699) (lf 11879702699)) (node (lf 8120885333) (lf 9150539935839179931724) (lf 8120885333) (lf 8120885333)) (node (lf 17114587327) (lf 738672806958759958) (lf 17114587327) (lf 17114587327))) (node (node (lf 18143619768329) (lf 83566373699608) (lf 18143619768329) (lf 18143619768329)) (node (lf 1531963) (lf 8634058105779951190060) (lf 1531963) (lf 1531963)) (node (lf 15772459235) (lf 828739306377019400) (lf 15772459235) (lf 15772459235)) (node (lf 3457321) (lf 8560027928508030550048) (lf 3457321) (lf 3457321))) (node (node (lf 6375596059) (lf 9371927857734559154200) (lf 6375596059) (lf 6375596059)) (node (lf 125358554316994) (lf 1117010363385823284) (lf 125358554316994) (lf 125358554316994)) (node (lf 128108608659657) (lf 999873890375745544) (lf 128108608659657) (lf 128108608659657)) (node (lf 3424615) (lf 8191147093527231856678) (lf 3424615) (lf 3424615)))) (node (node (node (lf 109960827576454) (lf 954857684640038923) (lf 8191291228506517274698) (lf 109960827576454)) (node (lf 10920940892388331929636) (lf 128649974415400) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 132505178595533) (lf 1053962166686400576) (lf 132505178595533) (lf 132505178595533)) (node (lf 132506789224625) (lf 693635711173345300) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1204243) (lf 1026932874287022156) (lf 1204243) (lf 1204243)) (node (lf 62125695672337) (lf 1035922479140732972) (lf 62125695672337) (lf 62125695672337)) (node (lf 12691900401952093700120) (lf 8634103163766457532500) (lf 12691900401952093700120) (lf 12691900401952093700120)) (node (lf 3482023) (lf 1071957876451164182) (lf 3482023) (lf 3482023))) (node (node (lf 101715631349897) (lf 8855211858086892765208) (lf 101715631349897) (lf 101715631349897)) (node (lf 483357) (lf 963872580610506804) (lf 483357) (lf 483357)) (node (lf 15369789605) (lf 828744803935240200) (lf 15369789605) (lf 15369789605)) (node (lf 3244351) (lf 999900283084193824) (lf 3244351) (lf 3244351))) (node (node (lf 35736342749213) (lf 1144000075715117084) (lf 35736342749213) (lf 35736342749213)) (node (lf 5436416009) (lf 1144040757645852724) (lf 5436416009) (lf 5436416009)) (node (lf 58830516477995) (lf 7010429357724455305228) (lf 58830516477995) (lf 58830516477995)) (node (lf 3457393) (lf 792726997603581994) (lf 3457393) (lf 3457393)))) (node (node (node (lf 112160656195725) (lf 125353386082356) (lf 112160656195725) (lf 112160656195725)) (node (lf 1053937981860438178) (lf 126450682822696) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 14698586323) (lf 1117024657037197376) (lf 14698586323) (lf 14698586323)) (node (lf 8523817079) (lf 828759098391920660) (lf 8523817079) (lf 8523817079))) (node (node (lf 46731190542357) (lf 1080981567373705302) (lf 46731190542357) (lf 46731190542357)) (node (lf 1532083) (lf 981879282807078956) (lf 1532083) (lf 1532083)) (node (lf 999919527894007962) (lf 9150611998930776129622) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3260687) (lf 7010483408616565243930) (lf 3260687) (lf 3260687))) (node (node (lf 120407060603027) (lf 837753097870065688) (lf 120407060603027) (lf 120407060603027)) (node (lf 12819325087) (lf 131948912050228) (lf 12819325087) (lf 12819325087)) (node (lf 131407143526567) (lf 8560009900915381501960) (lf 131407143526567) (lf 131407143526567)) (node (lf 3391821) (lf 8560289137286418513952) (lf 3391821) (lf 3391821))) (node (node (lf 2886000675) (lf 1053928081825628188) (lf 2886000675) (lf 2886000675)) (node (lf 120410416455883) (lf 1116994970222854202) (lf 120410416455883) (lf 120410416455883)) (node (lf 62129856929895) (lf 693631313126834188) (lf 62129856929895) (lf 62129856929895)) (node (lf 3359103) (lf 999900284157935664) (lf 3359103) (lf 3359103)))))) (node (node (node (node (node (lf 286725) (lf 3506559) (lf 7674701315354766327856) (lf 286725)) (node (lf 12013838499) (lf 7822257242551085383708) (lf 12013838499) (lf 12013838499)) (node (lf 120410416439491) (lf 7896161328929044070458) (lf 120410416439491) (lf 120410416439491)) (node (lf 110620845065368920025317422) (lf 7010483400919983849484) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 385041) (lf 128649974415371) (lf 385041) (lf 385041)) (node (lf 26941055131685) (lf 1026930672914726952) (lf 26941055131685) (lf 26941055131685)) (node (lf 14430134419) (lf 8486457146985404858440) (lf 14430134419) (lf 14430134419)) (node (lf 17114800375) (lf 999900282278887444) (lf 17114800375) (lf 17114800375))) (node (node (lf 86321931657363) (lf 1026940568519524363) (lf 86321931657363) (lf 86321931657363)) (node (lf 3557187621) (lf 1116987273641459756) (lf 3557187621) (lf 3557187621)) (node (lf 6376054815) (lf 9150666042126304673878) (lf 6376054815) (lf 6376054815)) (node (lf 3227925) (lf 738675005982015514) (lf 3227925) (lf 3227925))) (node (node (lf 120409073868947) (lf 954846689523925016) (lf 120409073868947) (lf 120409073868947)) (node (lf 17114325151) (lf 963880277192015924) (lf 17114325151) (lf 17114325151)) (node (lf 1108013067185963174) (lf 7674584199774221926408) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3211601) (lf 7674593222366639472676) (lf 3211601) (lf 3211601)))) (node (node (node (lf 106663500726406) (lf 1116976279532273688) (lf 114361557975110) (lf 106663500726406)) (node (lf 11544076450) (lf 7896161312436369653788) (lf 11544076450) (lf 11544076450)) (node (lf 13758980237) (lf 1080973869248479296) (lf 13758980237) (lf 13758980237)) (node (lf 140203773485231) (lf 101164465569804) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1695879) (lf 1116994971229945914) (lf 1695879) (lf 1695879)) (node (lf 1433647) (lf 1080981565829988392) (lf 1433647) (lf 1433647)) (node (lf 65426780905495) (lf 9371981927318366765128) (lf 65426780905495) (lf 65426780905495)) (node (lf 2089087) (lf 7674539171474529533974) (lf 2089087) (lf 2089087))) (node (node (lf 118207768879251) (lf 6346382606463792283672) (lf 118207768879251) (lf 118207768879251)) (node (lf 16577454247) (lf 8486457131592242069548) (lf 16577454247) (lf 16577454247)) (node (lf 9371950412022486253726) (lf 9372063007504822370404) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3277089) (lf 999900282681540634) (lf 3277089) (lf 3277089))) (node (node (lf 87971467575444) (lf 7896161310237346398232) (lf 87971467575444) (lf 87971467575444)) (node (lf 15369576643) (lf 1026937269984591924) (lf 15369576643) (lf 15369576643)) (node (lf 62129454227497) (lf 855785093397463048) (lf 62129454227497) (lf 62129454227497)) (node (lf 3490145) (lf 936838887815823396) (lf 3490145) (lf 3490145)))) (node (node (node (lf 22541666230281) (lf 126452897726504) (lf 1044939574134489150) (lf 22541666230281)) (node (lf 26940786663461) (lf 1026915279751708712) (lf 26940786663461) (lf 26940786663461)) (node (lf 16040730831) (lf 1117009263874179136) (lf 16040730831) (lf 16040730831)) (node (lf 1657386792661942320) (lf 8560226075896518934540) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 9731940489) (lf 136347495432203) (lf 9731940489) (lf 9731940489)) (node (lf 12819226795) (lf 1117024657037197352) (lf 12819226795) (lf 12819226795)) (node (lf 8120885273) (lf 8855473095452583051340) (lf 8120885273) (lf 8120885273)) (node (lf 1148553160883421374) (lf 8191102048734865047574) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 1677893641) (lf 1026904284635398168) (lf 1677893641) (lf 1677893641)) (node (lf 105015911276699) (lf 9371972904725949218860) (lf 105015911276699) (lf 105015911276699)) (node (lf 15504007331) (lf 5903624711100845686792) (lf 15504007331) (lf 15504007331)) (node (lf 3309867) (lf 828755800662294560) (lf 3309867) (lf 3309867))) (node (node (lf 10805829783) (lf 8855473066865280729112) (lf 10805829783) (lf 10805829783)) (node (lf 98531217821732469624815622) (lf 1080983764853276724) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 132506789388489) (lf 8560226073697495678984) (lf 132506789388489) (lf 132506789388489)) (node (lf 3441003) (lf 936849888703545382) (lf 3441003) (lf 3441003)))) (node (node (node (lf 352267) (lf 102263641554996) (lf 8781695128555888640080) (lf 352267)) (node (lf 90068884532267570048622602) (lf 954865381221548072) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 132505178546321) (lf 1053967664244621376) (lf 132505178546321) (lf 132505178546321)) (node (lf 811091) (lf 720657308937617428) (lf 811091) (lf 811091))) (node (node (lf 10403094675) (lf 1026937272333533268) (lf 10403094675) (lf 10403094675)) (node (lf 91882494649641645491159056) (lf 837764092986343468) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 1558297154224209946) (lf 9371981933915436531796) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3293449) (lf 936831191234428950) (lf 3293449) (lf 3293449))) (node (node (lf 828750302635278472) (lf 900803493190074392) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 434205) (lf 1080966172666970164) (lf 434205) (lf 434205)) (node (lf 61029942616103) (lf 5903651732698609958920) (lf 61029942616103) (lf 61029942616103)) (node (lf 3547567) (lf 8560145022098342395936) (lf 3547567) (lf 3547567))) (node (node (lf 88521357631641) (lf 7822194192156302082076) (lf 88521357631641) (lf 88521357631641)) (node (lf 15638012041) (lf 1144046255204073524) (lf 15638012041) (lf 15638012041)) (node (lf 13355938164155175485482) (lf 8559955859918876213260) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3391859) (lf 1044936280029069354) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 286731) (lf 83565568262155) (lf 999895880608301104) (lf 286731)) (node (lf 15235080355) (lf 9371783744745506291740) (lf 15235080355) (lf 15235080355)) (node (lf 981897982156300482) (lf 8855401027962940342330) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 140203907735787) (lf 8560009903114404757516) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 647179) (lf 139646432870411) (lf 647179) (lf 647179)) (node (lf 3288703013) (lf 1117002666804314152) (lf 3288703013) (lf 3288703013)) (node (lf 1744981) (lf 8043744296414825070664) (lf 1744981) (lf 1744981)) (node (lf 17114783975) (lf 909808493555925012) (lf 17114783975) (lf 17114783975))) (node (node (lf 85772108734610) (lf 1144034160575987723) (lf 85772108734610) (lf 85772108734610)) (node (lf 12416606375) (lf 7896107278036934131756) (lf 12416606375) (lf 12416606375)) (node (lf 122610245099727) (lf 9371972930014716657754) (lf 122610245099727) (lf 122610245099727)) (node (lf 3277079) (lf 828755800259641370) (lf 3277079) (lf 3277079))) (node (node (lf 1286173) (lf 1035911484024553496) (lf 1286173) (lf 1286173)) (node (lf 4362477601) (lf 1053952271081603124) (lf 4362477601) (lf 4362477601)) (node (lf 62129454243941) (lf 828753600028393480) (lf 62129454243941) (lf 62129454243941)) (node (lf 3424597) (lf 792723699068698660) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1409392645) (lf 85765396856843) (lf 936859785516154954) (lf 1409392645)) (node (lf 15302230181) (lf 9371900838335818137628) (lf 15302230181) (lf 15302230181)) (node (lf 5436465227) (lf 963882476215304256) (lf 5436465227) (lf 5436465227)) (node (lf 9372026984762366017710) (lf 1044936278015803404) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 927837191354318982) (lf 116557292929088) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 7449485359) (lf 1080983764853276712) (lf 7449485359) (lf 7449485359)) (node (lf 122060220809366) (lf 9150666034429723279432) (lf 122060220809366) (lf 122060220809366)) (node (lf 1720444884563640382) (lf 7010483406417541988374) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 14429642899) (lf 7895909108658213191704) (lf 14429642899) (lf 14429642899)) (node (lf 1107989974287270054) (lf 9371900847131911159852) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 663585) (lf 9372026979807314968678) (lf 663585) (lf 663585)) (node (lf 3227943) (lf 1044919782925189146) (lf 3227943) (lf 3227943))) (node (node (lf 1302559) (lf 9371900836136794882072) (lf 1302559) (lf 1302559)) (node (lf 14295867593) (lf 1117009263874179124) (lf 14295867593) (lf 14295867593)) (node (lf 66528037642313) (lf 999900281473581064) (lf 66528037642313) (lf 66528037642313)) (node (lf 3391845) (lf 8560226089090658467876) (lf 3391845) (lf 3391845)))) (node (node (node (lf 79791760533807327459983364) (lf 94561490010123) (lf 1071967769371164742) (lf 79791760533807327459983364)) (node (lf 57727649128487) (lf 4295393320) (lf 57727649128487) (lf 57727649128487)) (node (lf 1071978771065200842) (lf 1035945568885194816) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 132507192074449) (lf 5682272796012252938260) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10805715081) (lf 918844280247222283) (lf 10805715081) (lf 10805715081)) (node (lf 16040583343) (lf 94562295382060) (lf 16040583343) (lf 16040583343)) (node (lf 8120868937) (lf 8634040113371674230868) (lf 8120868937) (lf 8120868937)) (node (lf 17047683312) (lf 7674638250666331865110) (lf 17047683312) (lf 17047683312))) (node (node (lf 101715094462613) (lf 774702703086764056) (lf 101715094462613) (lf 101715094462613)) (node (lf 104466155454618) (lf 9150666019036560490540) (lf 104466155454618) (lf 104466155454618)) (node (lf 1876069) (lf 666607516339306504) (lf 1876069) (lf 1876069)) (node (lf 3244337) (lf 792721500045443104) (lf 3244337) (lf 3244337))) (node (node (lf 12819095707) (lf 837755296490520604) (lf 12819095707) (lf 12819095707)) (node (lf 5436416071) (lf 1053967664244621364) (lf 5436416071) (lf 5436416071)) (node (lf 1117024664621465828) (lf 5682263784414951669772) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3244399) (lf 936839987327451174) (lf 3244399) (lf 3244399)))) (node (node (node (lf 81000833945388945089052676) (lf 109960223064116) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 129204361732267) (lf 1053944574500093992) (lf 129204361732267) (lf 129204361732267)) (node (lf 1080978823360118928) (lf 1053968763756265536) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 2023635) (lf 828752501322055700) (lf 2023635) (lf 2023635))) (node (node (lf 12013723795) (lf 1117009264881107028) (lf 12013723795) (lf 12013723795)) (node (lf 131953275027628) (lf 8412553061706957799468) (lf 131953275027628) (lf 131953275027628)) (node (lf 122610245066907) (lf 9372026969911710318676) (lf 122610245066907) (lf 122610245066907)) (node (lf 3244301) (lf 8191291199919214952470) (lf 3244301) (lf 3244301))) (node (node (lf 85231410240267290920763402) (lf 981868287690702872) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 69823350956091) (lf 112155286831156) (lf 69823350956091) (lf 69823350956091)) (node (lf 108203214782563847118798918) (lf 8559982879317617229832) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3260743) (lf 1044923081460072480) (lf 3260743) (lf 3260743))) (node (node (lf 88521290514584) (lf 85766202359836) (lf 88521290514584) (lf 88521290514584)) (node (lf 58829979623499) (lf 954865381221597242) (lf 58829979623499) (lf 58829979623499)) (node (lf 129207851638955) (lf 675616914617319436) (lf 129207851638955) (lf 129207851638955)) (node (lf 3408249) (lf 8560199070791429079082) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 548899) (lf 83571943931928) (lf 8560199074089963962416) (lf 548899)) (node (lf 1351717) (lf 981870486714056732) (lf 1351717) (lf 1351717)) (node (lf 1053962173398212802) (lf 8855473085556978401338) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 132507192058063) (lf 7453232280287582666764) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 647215) (lf 918836583665713163) (lf 647215) (lf 647215)) (node (lf 97318390292621) (lf 963886874261880872) (lf 97318390292621) (lf 97318390292621)) (node (lf 1761367) (lf 8855419050058031251528) (lf 1761367) (lf 1761367)) (node (lf 2023655) (lf 7674755343157132083220) (lf 2023655) (lf 2023655))) (node (node (lf 116558702772373) (lf 1117018060974129252) (lf 116558702772373) (lf 116558702772373)) (node (lf 16577454265) (lf 9371846803936382615596) (lf 16577454265) (lf 16577454265)) (node (lf 140202699612319) (lf 8855473108646722584676) (lf 140202699612319) (lf 140202699612319)) (node (lf 3195163) (lf 8560054946807259938842) (lf 3195163) (lf 3195163))) (node (node (lf 1946378253) (lf 1143997876692058136) (lf 1946378253) (lf 1946378253)) (node (lf 6644359235) (lf 954875276826345524) (lf 6644359235) (lf 6644359235)) (node (lf 66528037642343) (lf 8560036922513145774088) (lf 66528037642343) (lf 66528037642343)) (node (lf 3440987) (lf 855785095276511268) (lf 3440987) (lf 3440987)))) (node (node (node (lf 73735) (lf 963856091224653852) (lf 999913478834339920) (lf 73735)) (node (lf 10847144904496058220550) (lf 8855464061865049227292) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 5302214727) (lf 1117004865827602496) (lf 5302214727) (lf 5302214727)) (node (lf 9372022478413690945710) (lf 936825693676290060) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 3288473613) (lf 119852807749639) (lf 3288473613) (lf 3288473613)) (node (lf 4228243495) (lf 1080989262411497512) (lf 4228243495) (lf 4228243495)) (node (lf 1108007568553951382) (lf 8412670172889455689804) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 17114783935) (lf 8560009908611962896406) (lf 17114783935) (lf 17114783935))) (node (node (lf 18143619768341) (lf 9150287705672744402968) (lf 18143619768341) (lf 18143619768341)) (node (lf 1107989973884518550) (lf 8855401020266358947884) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 7181475939) (lf 5460866824533992112136) (lf 7181475939) (lf 7181475939)) (node (lf 3375401) (lf 6125057710773940551712) (lf 3375401) (lf 3375401))) (node (node (lf 6375612447) (lf 9150548914451132366872) (lf 6375612447) (lf 6375612447)) (node (lf 116561924391106) (lf 1035945568885194804) (lf 116561924391106) (lf 116561924391106)) (node (lf 108807456308923179341512744) (lf 8560145008904202862600) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3539301) (lf 828759099599880230) (lf 3539301) (lf 3539301)))) (node (node (node (lf 110511187435657) (lf 900814492534374444) (lf 1044957166320730182) (lf 110511187435657)) (node (lf 57727112224777) (lf 119852807651368) (lf 57727112224777) (lf 57727112224777)) (node (lf 7583965257) (lf 1144031961552699456) (lf 7583965257) (lf 7583965257)) (node (lf 132507191877809) (lf 8559964871516177481748) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14027071633) (lf 1117002667811340360) (lf 14027071633) (lf 14027071633)) (node (lf 35737416605737) (lf 963864884029063212) (lf 35737416605737) (lf 35737416605737)) (node (lf 598041) (lf 8634058127770183745620) (lf 598041) (lf 598041)) (node (lf 3252619) (lf 909828289865531414) (lf 3252619) (lf 3252619))) (node (node (lf 88520954912905) (lf 8412490000317058220056) (lf 88520954912905) (lf 88520954912905)) (node (lf 532539) (lf 900822184887795764) (lf 532539) (lf 532539)) (node (lf 195719848542244) (lf 6051207670890045292552) (lf 195719848542244) (lf 195719848542244)) (node (lf 3391797) (lf 101165807747104) (lf 3391797) (lf 3391797))) (node (node (lf 14966841503) (lf 1026906483658653724) (lf 14966841503) (lf 14966841503)) (node (lf 4899528713) (lf 1053968763756265524) (lf 4899528713) (lf 4899528713)) (node (lf 1117024664621449416) (lf 6272559594774731063308) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3375473) (lf 8560289140584953397286) (lf 3375473) (lf 3375473)))) (node (node (node (lf 112711552868493) (lf 117656804573236) (lf 112711552868493) (lf 112711552868493)) (node (lf 129205167055019) (lf 117653516058664) (lf 129205167055019) (lf 129205167055019)) (node (lf 6107603027) (lf 1080992560946430016) (lf 6107603027) (lf 6107603027)) (node (lf 1728691) (lf 7674593213570546450452) (lf 1728691) (lf 1728691))) (node (node (lf 7748434236364146507923) (lf 1026938371845161046) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 131953275011216) (lf 918828887084367916) (lf 131953275011216) (lf 131953275011216)) (node (lf 122060489244826) (lf 8486529212276024311894) (lf 122060489244826) (lf 122060489244826)) (node (lf 3162383) (lf 8781695096670051434518) (lf 3162383) (lf 3162383))) (node (node (lf 102815008792731) (lf 1080947480969248792) (lf 102815008792731) (lf 102815008792731)) (node (lf 11732696719620923834398) (lf 125351036977204) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 135805726957799) (lf 7453205256490795139080) (lf 135805726957799) (lf 135805726957799)) (node (lf 3195211) (lf 8191291205416773091360) (lf 3195211) (lf 3195211))) (node (node (lf 1335331) (lf 981870486713958428) (lf 1335331) (lf 1335331)) (node (lf 99740291233317385855918090) (lf 1035930175722225722) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 129207784521898) (lf 6272586616372495335436) (lf 129207784521898) (lf 129207784521898)) (node (lf 3187075) (lf 101166881488944) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1597575) (lf 963853892201398296) (lf 8560289146082511536176) (lf 1597575)) (node (lf 55528894341157) (lf 1080949679992602652) (lf 55528894341157) (lf 55528894341157)) (node (lf 1495239061920104460) (lf 981894675969933376) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 140203773485287) (lf 8191120057635816423436) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 1433745) (lf 1026922976333217803) (lf 1433745) (lf 1433745)) (node (lf 96768634470564) (lf 1053958868151468072) (lf 96768634470564) (lf 96768634470564)) (node (lf 5839052823) (lf 9150611991234194735176) (lf 5839052823) (lf 5839052823)) (node (lf 16712130793) (lf 8781587009179482718228) (lf 16712130793) (lf 16712130793))) (node (node (lf 10256777027746147745798) (lf 1144042956669141003) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 12819259559) (lf 9371864818334892130348) (lf 12819259559) (lf 12819259559)) (node (lf 1004422578034032798) (lf 9150639028225121796196) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3326235) (lf 7453277323980437848090) (lf 3326235) (lf 3326235))) (node (node (lf 88521223397517) (lf 8412616101106624823320) (lf 88521223397517) (lf 88521223397517)) (node (lf 14161633475) (lf 1117004865827602484) (lf 14161633475) (lf 14161633475)) (node (lf 66527500754985) (lf 792708305905909768) (lf 66527500754985) (lf 66527500754985)) (node (lf 3318163) (lf 999900283352629284) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1122439) (lf 109960223064104) (lf 1071978769453793374) (lf 1122439)) (node (lf 127005338427555) (lf 918828887084204072) (lf 127005338427555) (lf 127005338427555)) (node (lf 7449731143) (lf 1026937269984591936) (lf 7449731143) (lf 7449731143)) (node (lf 62129856716849) (lf 7674755338759085572108) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 5435957257) (lf 126450682822667) (lf 5435957257) (lf 5435957257)) (node (lf 11879702695) (lf 1080990361923141672) (lf 11879702695) (lf 11879702695)) (node (lf 712777) (lf 8412679180088710447180) (lf 712777) (lf 712777)) (node (lf 140204310388959) (lf 7674584207470803320854) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 2214797335) (lf 837753097467265048) (lf 2214797335) (lf 2214797335)) (node (lf 4228341803) (lf 8855419034664868462636) (lf 4228341803) (lf 4228341803)) (node (lf 15369789635) (lf 630578719320277000) (lf 15369789635) (lf 15369789635)) (node (lf 3522857) (lf 6494001599448057430048) (lf 3522857) (lf 3522857))) (node (node (lf 4228112407) (lf 8486529178191163850776) (lf 4228112407) (lf 4228112407)) (node (lf 125358554317000) (lf 1144031961552699444) (lf 125358554317000) (lf 125358554317000)) (node (lf 136905372803303) (lf 1044909887320539144) (lf 136905372803303) (lf 136905372803303)) (node (lf 3457383) (lf 8560081975002093977638) (lf 3457383) (lf 3457383)))) (node (node (node (lf 109961364447366) (lf 963864884028997643) (lf 8560226109981379395658) (lf 109961364447366)) (node (lf 10920940892388331913224) (lf 131948911951912) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 132505178595529) (lf 1080983764853276736) (lf 132505178595529) (lf 132505178595529)) (node (lf 16174948529) (lf 7674539170375017906196) (lf 16174948529) (lf 16174948529))) (node (node (lf 1543675923) (lf 1053954470104891403) (lf 1543675923) (lf 1543675923)) (node (lf 62126769446953) (lf 1053936877918650412) (lf 62126769446953) (lf 62126769446953)) (node (lf 1794139) (lf 9150611997831264501844) (lf 1794139) (lf 1794139)) (node (lf 3178761) (lf 855766397270605846) (lf 3178761) (lf 3178761))) (node (node (lf 6789122479188201341064) (lf 9150359763266782461976) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 532533) (lf 981886979388424244) (lf 532533) (lf 532533)) (node (lf 15638241445) (lf 675614715594063880) (lf 15638241445) (lf 15638241445)) (node (lf 3309887) (lf 1044936279357980704) (lf 3309887) (lf 3309887))) (node (node (lf 2214830105) (lf 774704901304713244) (lf 2214830105) (lf 2214830105)) (node (lf 57729796874249) (lf 1080992560946430004) (lf 57729796874249) (lf 57729796874249)) (node (lf 1630363545429098570) (lf 666609715362562060) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3482023) (lf 8781442906086034505770) (lf 3482023) (lf 3482023)))) (node (node (node (lf 112161729937549) (lf 125351036878859) (lf 112161729937549) (lf 112161729937549)) (node (lf 1053944579064430763) (lf 128649974513704) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 14295916739) (lf 1144046255204073536) (lf 14295916739) (lf 14295916739)) (node (lf 8121147495) (lf 792714902975676436) (lf 8121147495) (lf 8121147495))) (node (node (lf 46732801155093) (lf 1080981565829988363) (lf 46732801155093) (lf 46732801155093)) (node (lf 1466531) (lf 1026915279751872556) (lf 1466531) (lf 1466531)) (node (lf 1826911) (lf 9371972927815693402198) (lf 1826911) (lf 1826911)) (node (lf 3293455) (lf 720660607472500762) (lf 3293455) (lf 3293455))) (node (node (lf 120409073885339) (lf 7896044216647034552344) (lf 120409073885339) (lf 120409073885339)) (node (lf 17114325179) (lf 136347495432244) (lf 17114325179) (lf 17114325179)) (node (lf 135805726941351) (lf 6125057697579801018376) (lf 135805726941351) (lf 135805726941351)) (node (lf 3440973) (lf 8781695102167609573408) (lf 3440973) (lf 3440973))) (node (node (lf 3422871587) (lf 1080949679992504348) (lf 3422871587) (lf 3422871587)) (node (lf 129206509478091) (lf 1144016568389730362) (lf 129206509478091) (lf 129206509478091)) (node (lf 69826572574827) (lf 7453178237092054122508) (lf 69826572574827) (lf 69826572574827)) (node (lf 3383707) (lf 1044936280431722544) (lf 3383707) (lf 3383707)))))) (node (node (node (node (node (lf 548869) (lf 9060024331) (lf 8191210149419573297200) (lf 548869)) (node (lf 15235063971) (lf 7896044218846057807900) (lf 15235063971) (lf 15235063971)) (node (lf 129206509461699) (lf 8043735281518988918842) (lf 129206509461699) (lf 129206509461699)) (node (lf 110621361578709332567638062) (lf 720652910891106316) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 647185) (lf 131948911951883) (lf 647185) (lf 647185)) (node (lf 3288703019) (lf 1035937872303685672) (lf 3288703019) (lf 3288703019)) (node (lf 14698569923) (lf 8634031099575349706824) (lf 14698569923) (lf 14698569923)) (node (lf 16712130791) (lf 1044936278552674324) (lf 16712130791) (lf 16712130791))) (node (node (lf 117108257235091) (lf 1053962166686400523) (lf 117108257235091) (lf 117108257235091)) (node (lf 3557072917) (lf 1144008871808335916) (lf 3557072917) (lf 3557072917)) (node (lf 8523603999) (lf 9372026971011221946454) (lf 8523603999) (lf 8523603999)) (node (lf 3162391) (lf 7453223280784909303834) (lf 3162391) (lf 3162391))) (node (node (lf 837756402579759250) (lf 963853888912883736) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1144019321196232862) (lf 981894675969933364) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 1108016365787996326) (lf 8191093033839028895752) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3244369) (lf 8560036937906308562980) (lf 3244369) (lf 3244369)))) (node (node (node (lf 872488965) (lf 1143997877296545816) (lf 122058139484230) (lf 872488965)) (node (lf 125355869642914) (lf 8486457122796149047324) (lf 125355869642914) (lf 125355869642914)) (node (lf 14027432077) (lf 1117002666804314176) (lf 14027432077) (lf 14027432077)) (node (lf 140203773452495) (lf 909828289194442764) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1433759) (lf 109960223064128) (lf 1433759) (lf 1433759)) (node (lf 3288719403) (lf 1117010363385823272) (lf 3288719403) (lf 3288719403)) (node (lf 122609976631447) (lf 8855491107652069310536) (lf 122609976631447) (lf 122609976631447)) (node (lf 69826975227967) (lf 8559982887014198624278) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 10671562903) (lf 702645108243398680) (lf 10671562903) (lf 10671562903)) (node (lf 16577454231) (lf 8634031084182186917932) (lf 16577454231) (lf 16577454231)) (node (lf 778321) (lf 9150639029324633423974) (lf 778321) (lf 778321)) (node (lf 3195173) (lf 7674701303260138422298) (lf 3195173) (lf 3195173))) (node (node (lf 87971467575436) (lf 8486457120597125791768) (lf 87971467575436) (lf 87971467575436)) (node (lf 14295867587) (lf 1035944469373550644) (lf 14295867587) (lf 14295867587)) (node (lf 66527500738633) (lf 101164197134344) (lf 66527500738633) (lf 66527500738633)) (node (lf 3514795) (lf 999889283538534436) (lf 3514795) (lf 3514795)))) (node (node (node (lf 40134926016521) (lf 131950455947304) (lf 8560199081786545356862) (lf 40134926016521)) (node (lf 22542605918217) (lf 1080958476085461032) (lf 22542605918217) (lf 22542605918217)) (node (lf 14966972619) (lf 1144030862041055296) (lf 14966972619) (lf 14966972619)) (node (lf 13577312605488242360368) (lf 8781587004781436207116) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 10805715085) (lf 139647037456448) (lf 10805715085) (lf 10805715085)) (node (lf 16040452267) (lf 1144046255204073512) (lf 16040452267) (lf 16040452267)) (node (lf 696393) (lf 9372026965513663807564) (lf 696393) (lf 696393)) (node (lf 2089209) (lf 7674611229068567592982) (lf 2089209) (lf 2089209))) (node (node (lf 2214797321) (lf 1035911484024356888) (lf 2214797321) (lf 2214797321)) (node (lf 105015911211163) (lf 8855473077860397006892) (lf 105015911211163) (lf 105015911211163)) (node (lf 15772442819) (lf 6124985639985762959368) (lf 15772442819) (lf 15772442819)) (node (lf 3326251) (lf 765699902281170976) (lf 3326251) (lf 3326251))) (node (node (lf 12819112095) (lf 9150638986443679940632) (lf 12819112095) (lf 12819112095)) (node (lf 98531217821735768226848774) (lf 1117012562409111604) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 136904835899593) (lf 8560289124092278980616) (lf 136904835899593) (lf 136904835899593)) (node (lf 3457387) (lf 999900283486847014) (lf 3457387) (lf 3457387)))) (node (node (node (lf 614411) (lf 102258474123275) (lf 8781695136252470034526) (lf 614411)) (node (lf 90068884532267569981440010) (lf 963872580610506792) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1080978823360118984) (lf 1080989262411497536) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 811059) (lf 7453205263087864905748) (lf 811059) (lf 811059))) (node (node (lf 12013707411) (lf 1026937269984591883) (lf 12013707411) (lf 12013707411)) (node (lf 132503030849709) (lf 7379535393577343860780) (lf 132503030849709) (lf 132503030849709)) (node (lf 1558295504352788506) (lf 8855491114249139077204) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3326217) (lf 1044917583901933590) (lf 3326217) (lf 3326217))) (node (node (lf 828750302635262088) (lf 918817891967991832) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 368669) (lf 1116994970222805044) (lf 368669) (lf 368669)) (node (lf 57731273252903) (lf 828747002958528520) (lf 57731273252903) (lf 57731273252903)) (node (lf 3162439) (lf 909815090625691680) (lf 3162439) (lf 3162439))) (node (node (lf 88521223381137) (lf 8412490002516081475612) (lf 88521223381137) (lf 88521223381137)) (node (lf 128107132035209) (lf 1144050653250650164) (lf 128107132035209) (lf 128107132035209)) (node (lf 131407411962059) (lf 8781316788803793485836) (lf 131407411962059) (lf 131407411962059)) (node (lf 3424627) (lf 936842186350706730) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 548875) (lf 774702707851493400) (lf 1044931877553094704) (lf 548875)) (node (lf 12013887651) (lf 900805692213428252) (lf 12013887651) (lf 12013887651)) (node (lf 1053955576194228418) (lf 9150548933142830039098) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 132507192090831) (lf 6494001588452941152268) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 385031) (lf 102263641604154) (lf 385031) (lf 385031)) (node (lf 26941055082509) (lf 1026932871938015272) (lf 26941055082509) (lf 26941055082509)) (node (lf 186922681647124) (lf 8634040106774604464200) (lf 186922681647124) (lf 186922681647124)) (node (lf 17114783959) (lf 936830091722801172) (lf 17114783959) (lf 17114783959))) (node (node (lf 954848893111279762) (lf 1053967664244621323) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 12416606359) (lf 8043681230626878980140) (lf 12416606359) (lf 12416606359)) (node (lf 140202699612375) (lf 9150639022727563657306) (lf 140202699612375) (lf 140202699612375)) (node (lf 3293463) (lf 7453250302382673575962) (lf 3293463) (lf 3293463))) (node (node (lf 18143888236565) (lf 1053925882802470936) (lf 18143888236565) (lf 18143888236565)) (node (lf 1441187619047604256) (lf 1080973869248479284) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 66527500755045) (lf 747672309632122888) (lf 66527500755045) (lf 66527500755045)) (node (lf 3178841) (lf 7674638258362913259556) (lf 3178841) (lf 3178841)))) (node (node (node (lf 2483134469) (lf 85770967187484) (lf 999910180299456586) (lf 2483134469)) (node (lf 1368103) (lf 9150548916650155622428) (lf 1368103) (lf 1368103)) (node (lf 5436465223) (lf 981896874993221696) (lf 5436465223) (lf 5436465223)) (node (lf 8855513644349823500462) (lf 7453340366678639755276) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1187857) (lf 116553870213131) (lf 1187857) (lf 1187857)) (node (lf 3154468903) (lf 1117012562409111592) (lf 3154468903) (lf 3154468903)) (node (lf 1108007568553951382) (lf 9372026963314640552008) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1720444884563509310) (lf 720658408449245206) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 14429708439) (lf 8412417942723020161048) (lf 14429708439) (lf 14429708439)) (node (lf 1107989974287270038) (lf 8043744281021662281772) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 193520355377184) (lf 9372063008604333998182) (lf 193520355377184) (lf 193520355377184)) (node (lf 3260711) (lf 7674755346455666966554) (lf 3260711) (lf 3260711))) (node (node (lf 2214846491) (lf 8043744270026546003992) (lf 2214846491) (lf 2214846491)) (node (lf 15369609417) (lf 1144030862041055284) (lf 15369609417) (lf 15369609417)) (node (lf 66528037642281) (lf 1044936277747367944) (lf 66528037642281) (lf 66528037642281)) (node (lf 3424613) (lf 8781587017975575740452) (lf 3424613) (lf 3424613)))) (node (node (node (lf 79791760605864921497911300) (lf 837764092583575563) (lf 999913472794427462) (lf 79791760605864921497911300)) (node (lf 57727112241161) (lf 109955995041832) (lf 57727112241161) (lf 57727112241161)) (node (lf 1712209) (lf 1053959967663112256) (lf 1712209) (lf 1712209)) (node (lf 132507192074417) (lf 5903633724897170210836) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 11879456905) (lf 954873081225707592) (lf 11879456905) (lf 11879456905)) (node (lf 8781505959783715651750) (lf 900814488306352172) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5704851481) (lf 8855401042256591503444) (lf 5704851481) (lf 5704851481)) (node (lf 3187075) (lf 8560081966206000955414) (lf 3187075) (lf 3187075))) (node (node (lf 88520954929289) (lf 7379472332187444281368) (lf 88520954929289) (lf 88520954929289)) (node (lf 104466155389082) (lf 9372026947921477763116) (lf 104466155389082) (lf 104466155389082)) (node (lf 195720049893474) (lf 7674512142180183867400) (lf 195720049893474) (lf 195720049893474)) (node (lf 3260721) (lf 7674638256163890004000) (lf 3260721) (lf 3260721))) (node (node (lf 14966579355) (lf 85766202261532) (lf 14966579355) (lf 14966579355)) (node (lf 57729796874311) (lf 1080989262411497524) (lf 57729796874311) (lf 57729796874311)) (node (lf 1080992019110461640) (lf 5903624713299868942348) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3285391) (lf 999890383050162214) (lf 3285391) (lf 3285391)))) (node (node (node (lf 81000834017446539126980612) (lf 112155286732811) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 102815948431523) (lf 109955995140136) (lf 102815948431523) (lf 102815948431523)) (node (lf 1080978823360086160) (lf 1080990361923141696) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 2023603) (lf 7674584206371291693076) (lf 2023603) (lf 2023603))) (node (node (lf 14161207443) (lf 1144030862645379156) (lf 14161207443) (lf 14161207443)) (node (lf 1080961229026328720) (lf 9150422824656682041388) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 122610245001371) (lf 9372062998708729348180) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260685) (lf 8560226081394077073430) (lf 3260685) (lf 3260685))) (node (node (lf 85232590831888008332066826) (lf 1026904284635496472) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 69823350956063) (lf 116553870213172) (lf 69823350956063) (lf 69823350956063)) (node (lf 108203214782563847118798886) (lf 6051252706886319079432) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3293511) (lf 1071944679626948640) (lf 3293511) (lf 3293511))) (node (node (lf 88521290514576) (lf 900805692213329948) (lf 88521290514576) (lf 88521290514576)) (node (lf 58829979639883) (lf 963872580610555962) (lf 58829979639883) (lf 58829979639883)) (node (lf 130857656139978) (lf 7453160222693544607756) (lf 130857656139978) (lf 130857656139978)) (node (lf 3424633) (lf 8560226092389193351210) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 77978150488493595035746308) (lf 83567178874891) (lf 8191291214212866113584) (lf 77978150488493595035746308)) (node (lf 29140078370853) (lf 1026906483658850332) (lf 29140078370853) (lf 29140078370853)) (node (lf 1679437) (lf 918844280247222336) (lf 1679437) (lf 1679437)) (node (lf 132507192058031) (lf 8560036924712169029644) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 81605370723245044590002182) (lf 954865381221548043) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 95119232770189) (lf 981901273039798312) (lf 95119232770189) (lf 95119232770189)) (node (lf 5839151175) (lf 9371927884122838220872) (lf 5839151175) (lf 5839151175)) (node (lf 2023639) (lf 8191264177221939052564) (lf 2023639) (lf 2023639))) (node (node (lf 1237015) (lf 1144039658134208523) (lf 1237015) (lf 1237015)) (node (lf 12416508055) (lf 7896125292435443646508) (lf 12416508055) (lf 12416508055)) (node (lf 140202699579599) (lf 9150621013826612281444) (lf 140202699579599) (lf 140202699579599)) (node (lf 3244315) (lf 828759098794573850) (lf 3244315) (lf 3244315))) (node (node (lf 18143888187405) (lf 7822320290746845429784) (lf 18143888187405) (lf 18143888187405)) (node (lf 1663171) (lf 963882476215304244) (lf 1663171) (lf 1663171)) (node (lf 62129454243913) (lf 828755799051681800) (lf 62129454243913) (lf 62129454243913)) (node (lf 3473755) (lf 101166076182564) (lf 3473755) (lf 3473755)))) (node (node (node (lf 188423) (lf 1053928081825431563) (lf 1044949475108126800) (lf 188423)) (node (lf 10847144907794660253702) (lf 94561490010152) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 6375989323) (lf 1144026463994478656) (lf 6375989323) (lf 6375989323)) (node (lf 1974385) (lf 999876089399001100) (lf 1974385) (lf 1974385))) (node (node (lf 5435957261) (lf 119852807749643) (lf 5435957261) (lf 5435957261)) (node (lf 7449468967) (lf 1117018059967332392) (lf 7449468967) (lf 7449468967)) (node (lf 712789) (lf 8486457149184428113996) (lf 712789) (lf 712789)) (node (lf 17114718431) (lf 6493992586751244533782) (lf 17114718431) (lf 17114718431))) (node (node (lf 13745439023113) (lf 9371648634557661675544) (lf 13745439023113) (lf 13745439023113)) (node (lf 16711622809) (lf 9150548925446248644652) (lf 16711622809) (lf 16711622809)) (node (lf 7181492323) (lf 6124949611188743929864) (lf 7181492323) (lf 7181492323)) (node (lf 3408169) (lf 6493992592248802672672) (lf 3408169) (lf 3408169))) (node (node (lf 2080595991) (lf 9371909843336049639448) (lf 2080595991) (lf 2080595991)) (node (lf 125358017413314) (lf 1053959967663112244) (lf 125358017413314) (lf 125358017413314)) (node (lf 132506789404901) (lf 909801896486158344) (lf 132506789404901) (lf 132506789404901)) (node (lf 3359079) (lf 792724798580326438) (lf 3359079) (lf 3359079)))) (node (node (node (lf 83572548509830) (lf 918828887084204043) (lf 1071978764487606342) (lf 83572548509830)) (node (lf 57727649128457) (lf 125351036878888) (lf 57727649128457) (lf 57727649128457)) (node (lf 101553901283135817486237712) (lf 1026940568519524416) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16175145169) (lf 828747003763834900) (lf 16175145169) (lf 16175145169))) (node (node (lf 14027202705) (lf 1144024264971190283) (lf 14027202705) (lf 14027202705)) (node (lf 62125695672361) (lf 981879282806980652) (lf 62125695672361) (lf 62125695672361)) (node (lf 991257) (lf 9371927890719907987540) (lf 991257) (lf 991257)) (node (lf 3318163) (lf 936849887629803542) (lf 3318163) (lf 3318163))) (node (node (lf 101715631349909) (lf 8486276976612030644248) (lf 101715631349909) (lf 101715631349909)) (node (lf 483381) (lf 918836583665713204) (lf 483381) (lf 483381)) (node (lf 195720049893412) (lf 6124994647185017716744) (lf 195720049893412) (lf 195720049893412)) (node (lf 3473717) (lf 909828290536620064) (lf 3473717) (lf 3473717))) (node (node (lf 8191210140627843104918) (lf 1035913683047612444) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 57729259986953) (lf 1080990361923141684) (lf 57729259986953) (lf 57729259986953)) (node (lf 1925227) (lf 6493920523659648335884) (lf 1925227) (lf 1925227)) (node (lf 3408241) (lf 8781650069469870669862) (lf 3408241) (lf 3408241)))) (node (node (node (lf 112711552966797) (lf 117653515960331) (lf 112711552966797) (lf 112711552966797)) (node (lf 129205167022243) (lf 119852807749672) (lf 129205167022243) (lf 129205167022243)) (node (lf 6107619411) (lf 1117021358502264896) (lf 6107619411) (lf 6107619411)) (node (lf 135255098540210) (lf 8560036929110215540756) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 1220629) (lf 1026938369496236043) (lf 1220629) (lf 1220629)) (node (lf 1466419) (lf 954857684640202796) (lf 1466419) (lf 1466419)) (node (lf 122060489179290) (lf 8634103164865969160278) (lf 122060489179290) (lf 122060489179290)) (node (lf 3211535) (lf 6272613645666841002010) (lf 3211535) (lf 3211535))) (node (node (lf 120407194837147) (lf 1116976278525083672) (lf 120407194837147) (lf 120407194837147)) (node (lf 11732696719070832476190) (lf 126450682822708) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 131407277777063) (lf 7674566185375712411656) (lf 131407277777063) (lf 131407277777063)) (node (lf 3342667) (lf 8560226086891635212320) (lf 3342667) (lf 3342667))) (node (node (lf 2617548835) (lf 1026906483658752028) (lf 2617548835) (lf 2617548835)) (node (lf 99740291233317385788735498) (lf 1053944574500143162) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1071985919098699946) (lf 828747003226963980) (lf 1071985919098699946) (lf 1071985919098699946)) (node (lf 3219847) (lf 909828291610361904) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1335443) (lf 1026904286984699928) (lf 936853188446388286) (lf 1335443)) (node (lf 88253503491431971867082756) (lf 1116978477548437532) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 182524098199564) (lf 1026930672914726976) (lf 182524098199564) (lf 182524098199564)) (node (lf 131407411994831) (lf 792710504929165324) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1695889) (lf 1035930177937129530) (lf 1695889) (lf 1695889)) (node (lf 96768634470540) (lf 1117009263874179112) (lf 96768634470540) (lf 96768634470540)) (node (lf 52232641470535) (lf 8634112164368642523208) (lf 52232641470535) (lf 52232641470535)) (node (lf 16712130745) (lf 5903651740395191353366) (lf 16712130745) (lf 16712130745))) (node (node (lf 10256777031044749778950) (lf 1144046255204073483) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 12819259543) (lf 7896161321232462676012) (lf 12819259543) (lf 12819259543)) (node (lf 1144036915530088606) (lf 9371999957110039068772) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 3178785) (lf 7674638252865355120666) (lf 3178785) (lf 3178785))) (node (node (lf 86322065875085) (lf 8633977029991542095896) (lf 86322065875085) (lf 86322065875085)) (node (lf 15235375299) (lf 1144026463994478644) (lf 15235375299) (lf 15235375299)) (node (lf 57731273269289) (lf 7674638242969750470664) (lf 57731273269289) (lf 57731273269289)) (node (lf 3375457) (lf 1044936279626416164) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1237127) (lf 112159246352424) (lf 1071984267011932264) (lf 1237127)) (node (lf 15503515811) (lf 954857684640038952) (lf 15503515811) (lf 15503515811)) (node (lf 7449862223) (lf 1035944469373550656) (lf 7449862223) (lf 7449862223)) (node (lf 62129454063665) (lf 8191264172823892541452) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 3288604689) (lf 128649974513675) (lf 3288604689) (lf 3288604689)) (node (lf 12819243183) (lf 1117019159478976552) (lf 12819243183) (lf 12819243183)) (node (lf 991319) (lf 9150548943038434689100) (lf 991319) (lf 991319)) (node (lf 140204310388927) (lf 8191093041535610290198) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1677910025) (lf 83567179005976) (lf 1677910025) (lf 1677910025)) (node (lf 34638576115755) (lf 9150566939844758159404) (lf 34638576115755) (lf 34638576115755)) (node (lf 15369789603) (lf 7453115184498247565320) (lf 15369789603) (lf 15369789603)) (node (lf 3162411) (lf 828753601639006240) (lf 3162411) (lf 3162411))) (node (node (lf 6375596055) (lf 8855464059666025971736) (lf 6375596055) (lf 6375596055)) (node (lf 56630687899719) (lf 1026940568519524404) (lf 56630687899719) (lf 56630687899719)) (node (lf 132506789404873) (lf 7674755336560062316552) (lf 132506789404873) (lf 132506789404873)) (node (lf 3309929) (lf 855785095410728998) (lf 3309929) (lf 3309929)))) (node (node (node (lf 900803498022609030) (lf 981879282806915083) (lf 8781587038866296668234) (lf 900803498022609030)) (node (lf 1400875) (lf 136347495333928) (lf 1400875) (lf 1400875)) (node (lf 132505178579145) (lf 1117012562409111616) (lf 132505178579145) (lf 132505178579145)) (node (lf 1085498367650955440) (lf 8559982885914686996500) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 1812111379) (lf 1080976068271767563) (lf 1812111379) (lf 1812111379)) (node (lf 91880723694654925561987088) (lf 1080958476085526572) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 52232909840411) (lf 9371972926716181774420) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211529) (lf 7674701301061115166742) (lf 3211529) (lf 3211529))) (node (node (lf 720660063086346376) (lf 9371720692151699734552) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 532525) (lf 1026922976333217844) (lf 532525) (lf 532525)) (node (lf 127558718603428) (lf 7674521149379438624776) (lf 127558718603428) (lf 127558718603428)) (node (lf 3350935) (lf 855771894828744736) (lf 3350935) (lf 3350935))) (node (node (lf 4362346525) (lf 6862963500321660567580) (lf 4362346525) (lf 4362346525)) (node (lf 7047028745) (lf 1117021358502264884) (lf 7047028745) (lf 7047028745)) (node (lf 1630363545429098538) (lf 7453151215494289850380) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3506545) (lf 101166478835754) (lf 3506545) (lf 3506545)))) (node (node (node (lf 112161730035853) (lf 126452897726516) (lf 112161730035853) (lf 112161730035853)) (node (lf 1053944578930204834) (lf 131948912050216) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 14295916691) (lf 1144050653250650176) (lf 14295916691) (lf 14295916691)) (node (lf 8121147479) (lf 7674638249566820237332) (lf 8121147479) (lf 8121147479))) (node (node (lf 46732801187861) (lf 1117010364392734806) (lf 46732801187861) (lf 46732801187861)) (node (lf 1466515) (lf 1035922479140831276) (lf 1466515) (lf 1466515)) (node (lf 6376087639) (lf 9371981935014948159574) (lf 6376087639) (lf 6376087639)) (node (lf 3326223) (lf 7674566195271317061658) (lf 3326223) (lf 3326223))) (node (node (lf 102815008776339) (lf 8486340027006813945880) (lf 102815008776339) (lf 102815008776339)) (node (lf 140200551866543) (lf 139646432968756) (lf 140200551866543) (lf 140200551866543)) (node (lf 1108016365787996386) (lf 6493992579054663139336) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 3457357) (lf 6494001601647080685604) (lf 3457357) (lf 3457357))) (node (node (lf 6644097059) (lf 1116978477548339228) (lf 6644097059) (lf 6644097059)) (node (lf 120410282221763) (lf 7896107285733515526202) (lf 120410282221763) (lf 120410282221763)) (node (lf 62129856929871) (lf 7674539165976971395084) (lf 62129856929871) (lf 62129856929871)) (node (lf 3408255) (lf 1071957878195994672) (lf 3408255) (lf 3408255)))))))
set_option maxRecDepth 524288 in
private def p39529 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x148c8f5c48109f147a68a7875d8f3a1d72597c503165d1dde3af87768e271fd438951e780c202d4147802f00d5479606e81350231478e0e791d0a3c3086c84051df838a02b28eec0230775476e1008228a3b3048c07a51d78402089a3a0c74104cd4756163863480b700f402d51d386b2280a37dc59721bd025e37d8096a3a3035c8e7c44301591ca6394806ea2db00fc8b65143806a025c01a9142a39b18f422b51cb8716078a8e4c06522bd471e3b386dc8daf00d403386d7235d1f9638a87688f731f943dc51c58726468a8a2d145012d446e157911aa387035c8a351c18ed21dd63fb8774a28f0aec056476b85d202b2285c6a90a151be604b914702351bd604b86f50df21fd43f486dd0ed6013400383c0a37f03248de4ac1957a2b043018ac6a37b010415e80aca37306e403191b8a377087c1ae82dea37303848af51b7813e0bca8d5d1ab082946d6013806ea3671b843a151a1817610d48d051af885a00d41c991aea36300d48d7c3d1078546a68d48096a35b1e0c22b51ab803a02b2891d123012d46a637c86e1009d1bfe37f8096a34f1aa41bb51a5806a04ec08d51a38bb20fda3c3c6e10f0d468612b83d70dab00d436a519f8dea025a88ed11d04651f963fc87e50cd1467632d82f2a33700d4123802b00954666213807aa32f109c2345195827602e412582a90e61464e1c582e4a253026c05386a90c1218dc1794731806a453c3ce8731046200440029128a29f00d4372870f229d45168a28236a323196c177518f8e161c5a3a2c79d0e894636114918b84060a7a3b8c75f0ee11ca63948096a313080c11246f78dee025a897c341012e44bc0b6518782ae0ce28c2c035016201ac02691838dc21bb28c0c0e1023109861a08260a2ff11dc27f84e2a2fb07348bdc2bf070d45e6032826097ef0d5c1ae8bf68de71e243af86f28de31d143ce86f0a2ef032414c82eaa2eb032414c80788e771f7439d40578136028402b51738cf61a6a863c7ff0f271fe43c947ef8fe21fba37ec6fd012d1e2e3fc878a8e7f1cfc86382dea2e31a0c28186aea2df163c84047fb8ffa1fec883516d819a053c02b516b888a02b28b4c44b0a4144b610082248e83025c8968740a2cf1fd439f516586ae2b8a8b1c1fb0ad608e2396c7e90e591b863f486e0a2bb00e4125915ca2c304ec0f1515f806e025c8a381208e971d043a582e0a2bb00a402546eb8fee1baa88ad11505c1456e83b87aaa2a71fdc3a05145a28a1cb289fc03922a51ca637a87f50dd11b662fe8b468daf1dc404b86d90dfd1b3e39487310d9e1b5c36e876f227d456637c80968dab025c37a86f90d9e1b5436e876b227f44fc02751578fd21daa8aac7310f3a1dba8a9c1fb046545461c984a30791453e0258003023145068a080968e971fdc3a5514d888202b28a5d147012d45268a180968e171fa438551478e1645163f486f8a2871bec8608118a2831bf417187518dae1d4289fc00707851c1e3fa8706a27b00dc01580b9027644ee0259113812e444c36e47198f9e1c62864d0c905bd44968928728a27306dc08c513785920cc289ac7f50e5144ce01e80568e2b1fdc38a513184060a023b3c7f50ecd44be38a912d8fee1bda891d1230df944ae04d82ea8e1b1c343e7872ea253046402591278e0e44963fa86dc8e071fdc38151238462448636b8730a23f1ffc3e1c7f90f85447639880970dae1bf288dc1fb04614466075818aa22f0b7c88ac0970e92444e3fa86f480bb00f402e511180820b2410082428fb7200c32186db8db61f6a887c023044941e633d9078a21b02a41c3510b8416083433b510982520cc2883c67b0d5d1d563fc8754a20b02ac291510385fa0092880d0bb004943fe16e8b42a1fb080c11350fb83ce43e608581a4a1ef11dc27150f588f243ce0858492a1e32bf4877c35d15b11f9e3f386688f1b1fc43c647918ffa1e42876c7910ffa1faa875c0d305d543a61a6834f060209ea873c67721cb007c010854aa1c70b1413c50e1858609ea86fc6ab0c8211c63fd87fd0fa9119e233809f08e1437601083b4a1b708141018350a1b30d341a8820321af0b1413d50d5807a434e0678056a1a342fc6e283d31b71433e08690cd803e08a2865c2e121931ca4863c7f50e91431685b86a28eb31fd43ac50bf87b20f346de50ada15a42fc2584059807a03340aa8058a1871db4860c7cf0e1942fe0e490ad0d1e148285ec0a5004942ee10282070ced42e62238414a16f1a14344851aa16b112c05650b381d2122a858c671095d42be22190ad83921472855c6870d4542a60108112a14f140429750a5819a07140a781eaa147033401e815b00ad043e0a480e3021d07ce04c80a103dd07b60f9809b03d9428601e83e700b5427e221846ea13b029c0f7509b807a033c02d5099807a0f9402d509781a60bc284ac0d305e5424e342868d0b9542461608632896712cc33684aca113110c237809b0a41147e1cb90888a37147c054851aa11f00f406883e300b542360e484430a41422e01e80d107c60162844c42108821032843c2c704f942161048278a1070fb42f050818d36154483fc7ed0f5b1fe43d6507d87da139a83dc0e901e6069283cc69b0d5a1fac83bc7fd0ff541d60798188a0e712fc2648ccea0e311f423f8024a0df13fc836c47709c141ae25f84d3183541a662984bd184d) (ReplayFast.packedGroup 6 0x17f42ee86610d550bd61c38345247d0bb617a809d05d94c6617d834aa62f01dc0d55315a62a4c5c52f85a517a14c5e2d785a114ad4c565f18a5d0b522f3a989c07b053d4c4630085990c852bc65b4836315e14c3e2998550a61b15bc3db87aaa6171e944024bf586ba2fd2984c48109e94c1e0728186a60b17f43565303889618ca980c0cb08d94bfe2a792fd8f5e1f1297dc0cb00f94be621292f7872e0ed297ac77f083d4bce23d8492a5e3142427452ef80ee4bb60be81a8a5d71a5c25a52e98d2e0cba96ad2d525b54b9e3e085e2a5cb0e641da52e388f2124a970c4fd220d4b7e34b8129065d4b761398350a5b717f42f052d98a7617ba96bc40309e54b563df8778895f1a5c09484aea5a705f427a52d18a7e0092967c50109c94b361628386a59714fc29e8024a59311ec27952c780ce01942f0476b85ce1daa30dc61b015922f613985f0910322f41ae8880a58b14ec2af52c384e60d2a960c77f0f2d4afe101827aa57b019c030841ca577019c03292b6a5731fbc3e2441d88a6107295bc5350bc54ad623a84e6a56700e43b79157224245640068232a563019c21c87a6a55f031c05647b98f7215ba919c1e3246601aa956c34106ed4aae1cb8414a5530f6c02652a781aa07ba952c6eb0ed14a8e1c983d725430f0c94fd1c7009d4a760e480d5239d4a6e01b84a30fee430c0905299805a00dc05992970fce1ba638386e8a52f065c035529585560e2c1b952938a8217ba948c2ab07161bf43ae8372a51f471c026528d9c8615ac719528b857e4672944c2c10caa111431752878a1a4a1624084f2a507072c0758186a50318e42b18604a4ff033c84c527d837a04628dcc0bb04960abc0fd91b8a4f7157424983baa4f303940e1819b030d1d2e14281f90e9549de0318039056a06e48915275838a07c2939c1c703e147ce2a491f2a4e31954179526f8a9619da936d1f9034549ae3b883c0a25f0194158912e8e83019415883410e8149a68a98266a4cf44941195265a3021c341185263a34a0ed2930c65d05e60bd4055807708d9497e3e3879509c1497623a84e0a4b7436c114512b814e44aa92cc1f723364494118410186c604028cec0d72339495e32c82f2a4ab00fc0e880aca4a70afc1755251a30601b2927c0e3029a0432926c1c70159492e32e82f2a4930b0432782eea1a700f40a990d2a413052490451df807e477a923c41700d949161599158a48702ac2345241868206e40b6523f870e48f617d8350a477056486a50b583aa42d291cc6330c6215042fa52378c1e02b291ac75f0e6548ce3758720a46346941dc52278896489a917c327063e19da85ac2cd216948b629d85f4a45715042c252298e06040a913c6c3242146c637087050e1646c402651b5804e02c48da5225817e065c01682892369488e0118228a44342ec114521f8cae031c237521d89f2149290dc023076d485e3d386ff0dba1dc490b521987b6014a90bc04f000e0f0290ac11b0e0e1c02909c4a3024146b63d391aca4230b34319520fa1b60892906c159226546e614480272371482e3618524a41306840f45207a17608aa902d1252235468605d83db2341480e0999201819a44ca3a5c2a70e96098a35cc2cd0d720e1a8ffc55d077147f61e59196a3cb15741145199819646628e2c0cb084e01f28dcc2632366012a8dac06b0de2098a39fc065050a07e439f51b1820612e408d51a587360e6433b51a38096449c89c51a18c7a10cc22b519f819a0554899519581aa11a28c9c3330261461609d9138a2c70d5c08043338d2e0cb2195c32b0cde0cca894c43f22511cfe153873e8e530184394511d807244728a2c0392289454603391a08daf10d436b46cf80761b3a89ec1b1227909860328260a1a30aac8c950bf80ce468a834c0672389142e21f850a8ffb0ad48dc47f98076458a3fbc43722a11fd603091848fe3162c86847e9a0d641a23f3c1b123c91f8e0d891a48fbb06c48ca47d3885e46c23e8c06123691f3e1ed90be809f00d4027404b806a012a028c03500a1013601a804c80a700d4029416d80c605b2118c039046101be030806e84c70194131416f80c605ba0b8c06302e10f1601d83c4878700ec1e1406b80c201aa1f9c06707e50f0601d83c0879300ec1e443c780760f1a11ac039046908e601c8238846700e41194237807208da090c0370241046e01b811a823b00dc08e411f806e047a08cc03702310fc603383f087eb019c1fa406d80c201b23e5c4530835099e032826687ef019c1fb426580ca09923e3c7f10fcd1eee3f887ba8e731fc439c47af8fe21eba3bdc7f90ef5005e3f480168e0b1fa438247a78fea467a3b9c7f50f951d963fa87728ec71d943b1473d8eca1cf23d2c7a70f491e663d387988f031e9c3c047c18fba1f1a3dec7dd0f791dfe3ee877e8f631f743d846698ffa19a23dfc7fd0f811ede3fe87b68ebf1d7c3e947898ebe1e223cec79d0fa11e6e3ce87be8e4f1f3c3cd47258f9e1c92368c7f70da11b4e3fb87268cd31f8c33440178da6005a368c6d1002d47ee1a081b905620dca88dc039223544e60708037227147e60629132a3ef035484f42438082090a02fc03d00bd04c601f8130a1430344850473f8e7e098a8fac283044947ce2a38024a2bb02ec8ae51f1855602fc1c582dea30306e401c9180a3df1c2c3ad51ed8a42)) (q (ReplayFast.packedGroup 6 0x160a9ffc2f509a6131c25e88ed25c623fa9bcc3d5205147fe00e91fe91cb00f41e688e507b6369a952c55d27fd37ee6fd8efd0326381a6fdc197031e37ea950c707023123961ed88e49d6f028404c81f0922300fc75781371cc923ee33d86aa91eb100c2f748e5879a0bd401e84d3098e135429684bd11fe23b44128d7302ae4b8a46dc68d281d224e8e083f0908f0db4883484187260fc241fc1b726f120f600a80052541208e299854e903f21b41ab889290274a9403642f59046113c01f803d05ea50942598843096e12f4420883d07d217241d6884708a620fa17ac823089e028404c8041007a006c34582f503e2206440983e90b92236c10d85c70452207c2968f3485eb1a2c05180a1008200fc19b832b06621b1c1c3834305e9204e40984c1099621d4762887091b7113c01e83e90b8e244422988db075a239425b88f5284a4d6240fc21b0132028c179844f007e00f41f4881f1afe3adc7c5813f066e0d7440a481f8d16028404c803f007a092c6c08d551b060cdc24e81f111f635bc762813d103d23ee45882dd11f550a6020803d1b1e509e7c182511f6d35863448ec4919f010401e83cd07b6363a40cc8191f9e3b144674823a84a358240ccfcf10323b14263881a903f202c40a80a3013200f400d881b098e204c40c86cb0b8e0bcc4118229103e0b7410d8d7ea8430294050803f0a4650842904fcf9f9e130426a88d09f9f206425e881c9d8b00fc23c84b0919f132c26a88ce9ac350b46b0803f1f9e3bb476286cb28513b1601f80411d8a3584052809907c23bcc12784b70d9621041d6846c9f9f50b424e904f1ac204fca138fcf1015509e19b94269f9f01047e780a3049e092c82a919d2019358601f803d1ac212746dd542d807e12cca15c8b106ba21d2a13d425284d50a601f84b3014a02642378eed209e0f5424e88d0a84f40d43459027007e3b6424e84b301461a8c36588fb1162467442182dd1ff5509605280a1007e1b1c291852128471a24a10c4810961507e09e8d5a9ca3507c09d81411ca1507e73081371d55507611c870d0241506e6af81351a9d415e04c80a50cae11ba7ebd0571faa3f3c2b18fd6a0af506482a856520ad50662b3856b20cd505e813856b207950561228da2a82720640f088a6a82304ec0a08e52a81f01043098586a81b01041eb824f1f9949c6051809924e13a0614982ea9a933a046a4824f1ce1223e1ab888ea817010401f837d05f60cd2a04c24b048e3e2aa03c041280b14e42c25403807a369ca00c24b1fe94ffe00d8228a7fb1b8c3b683d10782001c02653fb8bd617b42bf529583664a52367c6cf04654fe6338867504254fde07880e703494fd614093f385f60d329f8c2b704654fbe062805ea7db187c2a0857ea7d710949f4c39708194f9e06f819302dd4f96276818a8de30d0414493e502da000c00886f0a7cb1c6c38c87450dde0984002806aa7c7137c0b851a783820ae48d346f1854e1bc29f0c1b701c204829efc39f0ced4f7604c93db872e00929ecc14902614f5e1578238a7ab06f409053d3818a016a9e8c35d16c94f3e22485e7073e103a9e6c7c10f2d4f2e02080aca7931fb49e3c7ad0a9d4f1623c93c38d2e19da9e0c47d076d199e3338308a77f14d42a753bd838e4cfa98dc5012636199433185dd223e1aaa98dc50126364ec23d9c7810f654eee29d826d0be14ee634b84aaa76f0ff421453b58bfa4ece29a92ff0bb94ec628084e0a75f17ec29b85dca75b01dc14f53ab874a00929d4c2d10c854e9e7d98fc30bb23f2a3ecc7af0fb1499e933804ea74b1a3c28e53a38bf21ab272bce611cae06446ec53a18b5242023abc7b10ead4e7e34984b0a73b14d42a8539b87da17729ccc5a50aa14e5e1f684e09c9b39346e581911c9d4e4e1f685e2a54711ec27c4de99d3e065c6f44e63804e012a2b8c5710ced381621a92a29bf337e49c98e63032638126fccdf91df54e5628084e29cb3009c02691830fa137fe0cb818f1bfd37e672c81971bf14e4e0c781911bb54e46161820904854e3e15e9384a71b083c1088676a7170c049c4c67704220d429c3c065054e1bf29c2c20104854e0e291809b08d94e0621a8393079247041fb537f81ae11b29bec439072615ac1e4537b8ad60f1a9bcc0e10df14dde03384370f4d4dd612b8fc8a6e70ad40e09158a6e304fc08f536f839a0d1c0c3536d8d021ab29b5c0d324994da60699367839202b29b2c2bb05264d8e1018278a6c3169c2d08ca0a6bf16542cd858f19351fee3fd87eaa6bb11d4271535b8b42155c83fd07f0d354d6601f84b2a6af120496953558a6a15529a9d2b90bbd4d46321934f8db61fca947d28f07814d3609f8dcaa697431c271534981aa031c6f0529f885e0f4494f83c6a68f106403646f185121bc23a3c75f0e8d1bc603586f122f14d160db80e102d91e1e3c38456a687460c035534182ae06a2923c0b1004e4a9c234818d248d4cfe16280aca67b147c6ef533b81ba03846e6533981e2062a99bc6d10dbd1be601b86f8a66b03740c981b702da463c08d5333a36645e2998c28903f645e2997c1f9051645e2996c54326571a5433b5329813e02743618630a64f01d414f5325854e07e41428262a64710f42b183c2a64318f4172514b8362452c08f50e3868e438a98fc5df263b0da412f834aa6371e6440287970f82) (q (ReplayFast.packedGroup 6 0xf2c052809912221f440a283db07be402c80784691e72387c05880411f6e105c42186df23364a947c64843816201047db80290dd601b4952818d032635747c68f1b1b6649623e8c3cb1012353401880bb1bda04dc3e888431e72233c12582a9254a4964a1a48438796029404c88e508d250ca3e8cded026e0f2c05280a1013201043e8943310860f7c7e8915d0dbe1bac9234d998842147c97983b490870f7c71c47d19bda04dc05d891100520f2c3e888cf0496457436e86df0e0e1bac36992a5286a210c1ed8e34908707dc00e8d99051e105c110854d076d1f4607b80a5013200743e8846b076a0edc97185c30aba357442184bf10911f463e892a51ab91f462108417026e02ec014804b0dba1b7c38386eb254a1f441548d991c6e195c8fb4d99803601b4037819328920a0c1448d991e0a438c7c44e37806638dc71981bf26ed37b605d80290796010401f801b1d86092c1ed814507be3b940258ee70dbe1b9437587511e7237b47a0841700de0a0c147942d1d753d0601f80411d860aa40528099003a11ac1db86370aba0b841478eba9e73029490f4f2b86be0b826ccc03f1d763e8c06e927c9223511c1e59433014a026432e846e91cb109ca194809806220244728f4d07be511c7b648e59a9a00fc4048eaf01ba01047a080f700622444050801922ba0aa436e91670e0e49f47af88e5031a36647038dfb26de061c7a3833b266136666a68031101223940c680f7122201047a0915d0dca1d44154824b0176026403c828306c20b7a472c03f1d5e037407b891100823d048ae86dd0e0e49f47af86df0da61c0c37580bb00520f2c081848d11ca3da400e83b5082e109c0368e0691cb01047a0824b01760f2c04c801d00360f747b691ff076a0ee479c84170a9a07dc03682211c0e0a0c14280791e8e438c0d248099b3220240188d4d0282010401f88e51f9a3b9480580dd22ba1b7438384bd0fc5384e24681029013384c4048f2b1b3200c46a680f7007e3b9406e8141017200a41e580a3013200741759317288e4144a06804b076a1b7c246922890133cac0188d4d028203dc01f803d10113e961ae81e29e5736640188d4d028202e40508099008200fc00c818d032e063c7098fcd1dca38d479581b100f2061c141833b1fb645d414a8fa51fce466c0fb82af26653f6e01f8ee500823f348058db304961cc2709c3db006136ce00c82a9056a0abc800936f1fb536666cc81b10062353401f80411d86050405c80290796029404c846908de105c32b8ee7049e012c21386df1bda1bac42c4d99806235341e580a5013211a42378d991b66105c0a080b9005200cc32b865d0ca2384c127804b0dba1b7c37588591c3e38ec1548421256238ca709c141005238e48078859230645726d9c0a5013247f26ccc0a501320f2c23480311a9a01046cc84271c25366601f80411d860374052809908d2105c0a080b90052065c42c91b10dd93576a2094291a7b091c7c6480982be2022018cd4d097a00c2472c52b11c921660cb885891d301940fd86d090b302cc036481b8d2e0cd2018c4c7007a00fc6ae813901ee028400c944f1b3234f40188d690312067440d403181ee513c1e5803103e600f401f8d5d027203dc6b9815f031e2022018c03d007e357409c80dd036e046c38487030e2a366469e80f7014a0634081816f0062360c9f58db709be21646dd481b82be206c971881c90b300f405280a3014200748bb851d0a42367497186c911d20ed403b88589b3300f401f8d5d01ba36646b481b7242a51326ccc02d007a00fc6ae80dd0146028400c81890316063408187010e0a1c1c376927d023636cc04181b1068e01ac6b98d9905060a248758d9ca89f00fc97988e3096613f417a84d311d9513601681930205512e02086930b095126147806ea88f1964a1d542d8aba089aa01c1f70461492e300856ca0af19d433784b49a9b236c9258d4d287e50b482b940309fa4d641e5803d079a3f3c0ab9448a80700f42938db8a0af13f49ac803f07aa233c1ed8ee52016126c82b4d4d91b6500c6a654318176092c15487a70df21b74001804aa80713f49ac8ed3897a50c26a6cd4d24963b4a82bc24b10853b4e46d84fd26b2010401f83d51da63f04a01849b1085353601e8d4d1b4e0f4c82b8dae9a9b353446d84fd26b20f2c7e78157288e1264a185447807a511a6a6c8db09fa4d6401f803d1a9a352c6a184a328630f2c7e784d3066e23faa16d42d07aa50c2a16c03d285a3532a24c5291aed511e2948d72a87f50fca22c3d507b64092925c03d249650ec32c944528661fc46de5445807a0f543f883cd1b89492e0518099249520d61b28834a88707ec88e513f855e44fa7c1c24724b123a645682d911d11f46a2080bb00823e0c709802b051e1f448c1804aa8830b4412594288ff71fec8b9543f807a50f66d383cd1b5550ee051809905e550e60be93f2a8171a44a0548a586ae2292a1bc2471f35233e02088cf1f9950d61ed8fa4a8670f6c1ef9050a8630f6c74741fd83fe07f4334542f8cd21faaa16c3cd1a9d50963b6915721824564005811aa82b14e42af540f8ce219ac2584d95a82a365282bc3cb20ad4ffe15a873091b74ffc17a84d3098e1354476882502162224449c3651071161e1c98435014a02842b088db0a46148424a84dd11260f222c1c5870cd6) (ReplayFast.packedGroup 6 0x12fc5d050eda1da1a6a977c79125694b9e29a92e70f2d20be977882ea9270d745fd52ef87fe0fec03b92ef292606a40d384f5091252dca5580d3228e07940885493a9264bbc1ff817b09e252d403b94b9296f52dc15154b98d9a0aec140868b271952d603b94b7296a0a8aa5bc203294552d615d82810d224e32a55c01b01460a02977c07707fe05f413792ef26ae069c27a80e927b219b433a80250082329c088549387f60ffca559492a96352c4a59c35706ba2fb2a58cb59295b0d545b75493a92601dc0d481a709ea03a4a5654af814e07c2a56d4a302220794a5254ab87fe0feca49807702f605dca5294a2a9532dfc1aa8b68a94b006c101876b0545524e03b817d04de4bbc9ab81a709ea03a49ec866d0cea524c1a693bd038e07c40208ca782ae0cc250dc5fb19c920be4178a1a8bcb14dc30185e4981b0db46064a1b9436280c50d945a993f327c65354a38502518e0518024a61341dca484a1b89ea19d4984834d28c6097ca5194a506ba0d9450d83eb06d2288450e8a1322e2447c96d54a7898e12dc64754a58d8e5282a51c6cb294351eca4ec36506ba132450f546389ea19d41a6930904be5274a31549f93fa0d845bd5463a93e0da4a3d83eb28ee525ca4c836128c627cc3e0880322e1527e363949aa93b4c24365949ba8c251eaa4cc4b716e1525e500836116fd52563f79172a927026401254918c024db2a47c1c30159452e01b914a90db00c4436548da5fa1542a45c67b210152264f7836116d520be4179480a90f0aec17954858cb2157aa41c2a30aba197aa40ca0328b551fe0ee898aa5734ae496d547d96ea0d844fb547ba8f20d941ae8a10a8f327c41b08b6ea8ef27ec1b08b78905f09bc0c283ff004a20ae417882a999b12f466644ad895a1fa2a3ac1e1124d51ce10482c3050151c65b2835b13f951be0728112a8db131c26484b7192151ae26384b7133151a625f89a4905f0d941ae882e94070d741b283571405519e1ae8365143551961638630a8c727f496d8a00a8b727aca2d5461899212dc5dd49eb86c20d544f5545f8b522932a2ec4c709922e42a2dc9ed06b62d4aa2ccb6b06aa2d52a2bc4c9099625da415c82b06c221a2a2ac1c303dd1bc615586f0a25f06e4897474183721d026f6c58d1bd924462c78910a4971a0492553fd817a4ff2a29c481095d4c860619320a6e700e49b9538388864e0a94fc0bd253d4a6e0df929aa55b0ac49565281887a4a02932c2b524c9489615392248daf02f436b544d81be5132a24c02f28914c6e2fe931aa7c706ec9f1537b887a4dea9b0c58f26c14dae15f936aa323035c8c85297805a4a5a978c47725e109861588260a1a302fc86850bf887242fa834c43520d1142e0e0850a8ff30acc3fc47f780761fda3fac0270fe93b0e0e78ec290b300b442c53d9838a4f62a28c58d261d4a9e0e492a68fcf00dc3f34fe7839e3f9a6d9c5731b6542161619084a81b503403e544f872e103aa20c411081e008c1ce92d304fd50fe13d94358156103aa19c5370bc550be2b586cea85b05f427b542982fa509e27a867506a1503604e809f04f6008c20753f188960b1c05653e586ba0d5c448506f86ba0d8c42948f980ce23e48378906a7af1fbc34d53c982fa3e229ccc2fb06594dde10d9398a6bf1ebc2a8483d8b26086498747378f5a1cda37ac6f50002003c9474235907a08d29a1c69506624cce3398584a61b04ec9ff52b181761b3a952c675066149f622482c70bd618ba367c83d0d9d496622581d50d861482923c1fb27ad48ce34784810a1e12aa914c50f2611487e1ab835512c54856818903f0bb23f92728ce511ab6394409e8d70a2eb168c8ba52098b46165c2d68d16a3ff1e543cc87af100a154433086ae994b327c65285fb1955327e30085fd193d46c634a85390afd1fc68d887f0a3fb033c17951f786a20a4c86c47cfa3621f3c6e251b187aa50ca8bbd175193a16bc54251758b6216b455b515d8b1a168c2d08ca2a1c732749af8c989e37009c78d50e18aae40063ec86429fcf03cc9f24fdb83ee0ad41184fcd818a01ea7d1c2930aba43f27c4c47b09e93d7e0e793069e8f19dc8d28f418a8a009279cc20921c13c6e058934300953c1607984f1031534f6a13824b1a793b4e0e280c724113b0e22384ef0a413aee2a384010bdd279e75d8ec313ba086c4f34ec3842e08644fb4ebb9392275410e89ca9c73034c0f8462d896e12fc622462b8c5602ac3164e3784e60a726f6c533261e18049864db38cd619c48858d5d857a090a6a6d18f02e134ee1f2805e922319f429993c90d35238e26484bf11c523a6a17869a80df15ac9f84031806201bc76948db833a01ea3e8c4dd0a391b460d880bf0df1161e8bc8745270d0fce059923280df00fc25984fd11b500ce3368675066900c66a68033027200c401f803d07aa356a019d43f1a9a00f401f87d11ab603740208d8d00620f2c052809911ca34ec0168911082e10846d48435072611bc01987091aba06fc6d686570cba36bc2c38d9b0ace0934422403380c2010401e8d8d014600cc00d87750dd61b4447483f303ee365c2eb8d8104f60a0c149806f016a366a6aec7d1007a353401f8d5b0062037424e811a92230f2c052809908d123960528099232d233e81e902f0bb23f8a421c1bf1013128c08d47d187aa00c640480311a9a)))) (q (q (ReplayFast.packedGroup 6 0x7c010828101561052a92c0a701525482a85c2c52a0b07341c354db81a2016aa49c4c90d8e0d5ca4954cd80420442a54c35516b9520e264948296c30d545b05483aa52097c1f594a92a4a162ca66953d290628d42e3950b17ca2f6c5c98a610bf64ebcaa4953aa95354a4a39825f07d65334a82954d0f921e64a5494cb29b554165e18be12a6a2f34a8294cb0d0e160c3ca85890b161ebca97c5310a9d53363638b6706aa2df2636c9c7296220bc4e384c918d92ff61ae8bfc98db31b41ae86cb17f70d5c5fd4bfd86ae2ff2a50c35d25cf0d5c5f84c6d899231b4364825f07d65284a5492e72a5e549436585b7299a2f62a97c6cb17a152865ae8c7586aa2dca636d52f09920d743658c76938f1794417825f07d652844e38c6d18ea5554a99954b2aae0d7462392db0f8a1fbc8b985ad075e3062aadc55d0545552eaab835d187a552c623555786ba310aaaac4c918e9554e1ae8994aa8f0d7462b554386ba317263acc6d29420fac63a954306ba310c61d931b188d550e63a94a10d8e554a63acc7518da528412f83eb2a86555caa3955525b60d7495b8c66aaaf0d7462e8c5718c214d496d87c50f5e4ddc53b554384be0fac36395412a8e178c29a8c6986ba31a2a9dc4550b621902636d4a12a22132463654d588c202b263ac26f2a6d007600e953a98db5284aa194f72a2209aca6a83eb18f21404a658799100a0d7463a8c772a0631b434384c7096e308c62785c129ea553e338857e98f30d7463c55438d8e33ee1ae8c76938f20bc2f294a104de09ac12f83eb2a6e1b244e3954f19f6555c26495432ab30d7461e554384be550aaabd55706ba311aaabc3eb2a8e55561ae85e30a6a31aa67dc6cb19f6554e1ae8c4499f70facaa392b70d96132c25b89c12a2e33eaaa8c35d18fd553eaa784c906ba30eaaa7c6cb2a830d7462f49c7905e1794a50951109921b2c26584b7138e545c68154f786ba316aa50c26f2a6e5282a41d48317c55286135825f2a8254cca5094f6aa9b178c29a8bd325b62f3aaa5c5a1276955263df87d4a9430faca5b94db2a8e178c29a94a1179d551e23a807707d6551aa6dcbbf178a2f249da85a529b553de03b8bcd2a6a2f0c5d4847517c22f74a6a83eb16f2541428093b10f2a1e5c3d786db29ee53ac1cf841514b6027c2d282dd05e64072a99d5332a55551e3e287c90f1a1e6495a8169035203dc247554583ca02b2aa0c26f04d6097c1f586cb0d9254bcaa08ba517462ebc5d695438a6a178c3e487c10f32200c28092cf220e05a41b493f4aa831b2c1f5954109922f449738be6aa831b2c2648bc6aa5f54bc5d4553f83ce0442a9ed535146a5412a9bc077075254dca9dc0a5082954e61cf8414aa570df4a95553787521054012809f015205e40d481a7020a07c2a9ad4c5175154ce22492aaaa631e6440286aaaa5f1b2ca6245e58bca5202a96c693095523a629b867d11d154ae34886c4aa531124163952089cf4f3427355278d1a1622a92d523050202ac95555238422080c2af55218502008c20a54b7974652dc5d4551f93f20d845bb551da9de5382a8dc5952a065256a4a8800aa3312140125517825212caa89c6710cd612aaa83c47529961e543c6848eaa030cbca7fc1cb01d60622650c0d508dd17962f28ca0a9df0d941ae8a1ea9c7168432154e193fe0d845be549fa9c2527aa6ac4490c6152dea7f8baea7af4f5c3e254a1977e4c6c5e95483978e4c6c5f352e7a5ce532a650d4a128f628c6518836109922df2518c4c913fd1796a41882f04be0fac36394b7089228c451a83af2a265454a6a947b146a538ca7794cb0f2e1f042f284c7194153be2638c94a9ab5404a6a94ef2a0d5456a6e9496aa2728d436383eb28ce5412a78c36902d20d3251ac5b90a7253aa518c6c704be0faca7394f128f65374a718a3106ca28d2a88c35d1881543e3e1950d8fae1902a85d4d12a0e4b6c98d87c3170e1f5ca84c4550c81541e5e294cd17ad54165ee8be117522f0c5ea85012996431ca81c6810c021aaaa80cba329ff4c6c5d554fd8a6a4ddaa66d4cb279a1792518c5350bc60d943e494cd146153eea288643048a15ba670cce119cd53de2c594f705a20a8ca7cc2150aad53de2c586490c8611543008b8d0b822f52a7ac689095553ce06b82f2a9cb5394a78d497293e5354a77d31b29db0d845b954eb8d0e15faa74cc750c0231b2a73d46728ed5396a6e94e129c74c6ca6fc36529bd53861b2835d143933863008ce0a9bf0d7450a54dd86ca0d7451054db94ba4c6c52a54d99ff23d2c2958ffaa9af17f43018ca0a9ab27d498d89fc99c717f43018ce2a9a703fc07e8936a8d7132ca3554d18bfa180c5eb5483a90652daa67c4bf09a6320aa66c799299711d49d850ed96e62dbc5be8b7f08ea4ec433d90eca993009418194c7890a19daa41c44907f2116c04f80a50d92520aa5fcbbf17a62f44a5f8bb2a907520c36587f1298e519ca6483af00b619641ae94c10f9e306c25b8c18a9930d741b294b9143e28844e785350cf64782a63c6cb28f65304a3054c589922f7a3f8c26f00491f3e3f887cea90709bca4154c389a62e0aa60c485025a4baaa5fc5090ff552f607f80fd125152ee28087faa8eb0d84a3a5483884a520c11482a2a9730d9450b54b7905e4aaaa4dd49b06ba0d9450f84bf142547862d491e0a96b) (q (ReplayFast.packedGroup 6 0x1794a888ba8a23f180c653911f26d9179636585e4a7430bec316c68b0ced17963648cfb0c5a0fac9d085e51876311c28095c92b86571aae4c3eb08221124a0695c7ab7e30faae1d40d08920ea420a45e586ba17929ebc67b0b1e4f5c65353a199f617949d0835d188e311433d95c2ab8b134c60c55c399f629cc2d4907eab830bec1a9554faa9e12aa83fd07f277d4e8667d95590bcb1b243168cfb17460fac5d785010bca0e5c20a8449281a56fc5d345e599f618b45d18baf0a022eb433d8b6f07d62e9429a95bf174e57042f28e4b86be2b4a2f2ccfb1c96179403b82a114a208549d055c18c5a104c1ce9568ab7f329c88f95b899f71b2467d55bdaade27c2a1fc21d043628e24f8c9f1287d55be1ae83652add56ee3ce876ea98b0d7457d50ed96ee0d7c56d4cfb8d9633ea59dcb3b06c62f0a67dd0ed298a132467d50ed8d9643b2adbc35d2b6d54de1af8a1ea1db18b48769537072e1054224940d2b560facade84c92b765502aded5af29961404264879917b22014adc55bba99614043cc88052b720d7463855b98c061a043555537a1da18b4acf95371c9555461ae8c36aa6f18b4a9b85e500ee088c1504b3f86c62cfa876d5510c5a43b2adbc363160943b61f590ed06ba0d8cadac4c9160956ce1ae945f86c62bea876d5b316ea43b4a2f8b7cab671324ad8c35f15c156be5b995ad86be2b5aad5d5a52b530d74ad3c363160d5696571835f16fd554631695512b4a567c264862d07d6392c2f280770542085463495412b46532aad2d5510c5a0facacf8e4b0bca132403b8bd1178e0a84a6582152b471e543d79354ab432efc52a85352741567e1cb8412aaa3567c2649550ab3f13245f3559d8d1219daacdc0fb12f156661af8b74ab2f097c95b479b8f361dbaacac21b149155fe1af8b6ca5a3140c35547b78f6e1faa8b7c5330cfa45ba518d2d10abd18b6aca8a310c5a564cabf956f06ba5656518862d2b2655fca1f5593aae60fec0be942909ea19d41a682c5084a09ec0d3953f00364ef2ac8c2fb0d2a0cc2ac7c4f10ced563605381e8ab172c14ac4c36316f927de1ae89f6ab070d74ac1558786c62bf2ac2cadd06be2de2abec0c90cbd54fe03981a72a7e06a2ab7c36313c11ece20f87b30aa9510633e956e8c5b28c431694292afe50fc1b1835d13c150fe4ee835f13d94f7e1ce93dea81b16dc8d84ca78a6e180c2ee49f186c255f23c6d43f281a3ce4a20817d26ae069c20290bd09ea06a4107866d02224f64653462d946218b43c689f12b030d74abdc36315ed27c6518943f2af627c4a20840507751e361b28a310c5a0d9c569462daafe28c4365943f2af6503412f83eb2b0218b43c6958386c62c023c6c36315fa1e344f0462d93da4d5c3165581aafe28c4a1f957b281a097c1ae83eb2b020d7c56e558186be2b644ee878da56e05f40d487c509ea03dc3c68473091d55fe518836106ca55f61b38acca87f007c010943eaaf70e5c20790bd0422080cabcc55f0b8a0ed2ab1c2d10539557e33f8c54a93b0d744944a31aabe1b2c518956328f528c6aaf8a312ac65272abbc35d143155861cb9560aaeb14e42db855e9463557cab18a30aae712240c284f4aae301a4151556f8b1e1a6aab6c21b139d55ae349857eaad30bec996462d8c5a2dc2ab3cbcd0b52296aab2c6750699558e0be84f5284e12241ce826f2ac342f4207555f8bca50a4725523d831248f2aaec2fb2aab0dec1a54e4b9c96555405492aaaaab1794aaa923caaaf08a414e55558d96392c0c494c1293555361a8834b039a0622a33c76b004a088c14e4e4b905617941fd9427030606141ff876b1c96009414e8205264f0de41a54e4b8ed64c9c0564bfd97fa2232442d4671109391e1ce80f3217a1052711ce471c4618fc725554b8d1e19daa92c6870b11548604e809f2a4153962d9859b156131b63498588895b31b400e826f095a52268388493072e042401244ad876612b24e0c50909c112b61378c6d1382007483883ad09260e5c01280e329120d742565489aa3a134ca4449c184de31b400e90711382539c1f586c729c927061378c6d04be1b2c4e094e6aa0f041c8ec49c1803a0fac1d6849308420e5c20a8025013e041c02f89c1256e1f143d793bf26aa162c3e79489294b0d7410d8a6e938326744e0547fa8fe285a4cec4d309ae26724e0cc9d09aa27024cfd4a509a6135c4cf54a5995212f468154a3892603949ed545b80421052849c50319e131b623d83ff07f613d463694ab2126516c03b817b02ee0eb4a51820304d24e34a5282a3015a033c06b86cd0d3a52de3e79459aa0e5162a2dd45b08f613d46368a02a8b711ec27a8c6d28b5524e3e287af277d520e23d84f518da4a0c1d686cb2905424e23d84f518da52ac1fd83ff292601dc0bd81770d920eb4a51820304d24e34a5b83b3054602b484980cf01ae1f3ca83c35d06ae2fa2a5bc6c900ee52ac1018269271a0ecc15180ad2126033c06b87cf28b1524e23d84f518da4a0c36383ad2907280c4f584ac98db0ffc0be882b105d271e01888d4914f00c4453482f830a1fc22f2c82f0bca01dc4e38c6d2a4a54cc0c581a9034e04440a484b3290652cc1f594b717421b1c25f8baca907520ca499506aa7b1a64366550780ee5494a99818b035203dc1f58bfd2a0e52825fcc35717f154d615d8280aa67) (ReplayFast.packedGroup 6 0x579629b85fb0bbd578e567835f16d5447e56a835f16e1416e82d896509822e1282dc4d5097a25aa51ad5e1223e416c3438a34a0b72e6c5e28bdd171e0fb482d55e1abc22f2427f8bbca23f2ee45cd8bc517ba2f945eb84ff223d578628185011761577e526835f146d577619c832aabb72ee48b88be4abb32b7c1af8b7aabab135c25f896aab9b2d341a681c70349570e15d80c905dd569ead385ad0b5e293aad3ca5d0b662e3aab0c5af0b3a2f5aa70c79329c20d7c5bc8b6d20fa2dcaa70cadd15a241f456b486390c61b1c1ae83b10756218ca7084790d1e568445390c6a9c30d741d887e8966f42dc1a6495d92ba130459b499989ae12fc2698998a83311e4aa550c7a16e0094824c17921ad3d8e86390490a5a3d8a863c5290a4e3d8285bc30106060092692c53f04252d360d281a9018e07c259fc2bb04f5218e4318b1b88f605f427c93c9088e2c3e1d9944e961317f447d4863ab522c241d9851b076242dcac1941910c62c3c59f83ed26360d8c5a64b0f86c62c6a431c3b1075611e458783632ac20fb498d8d2510c614e434990c6a8335384a0c50b78756146c23c84fd216e0bd42498109004a5686180853f0ced559e1f6931a961356a4ab3958328322c24ad94c9588a6114464a50c7a18e1792584c3b107660d741b18b0326360fb458d8b09095a12f458b556787625382587c36309a62c3aab0c4d3161153be29b8603263e4db2a70c35d2ba952fe2dc86a2a8331b2cadb505b88a2416a8dac5031891447e1f695bea1d34d448b950c7860619da849c6010b2a1902724c23f0b09349e05381d521d128d629c85b914693496280931b2b7e2d1a51aca350b0a11241658630938311dc4e049f18d160bec1a5834d1e7205d40bc89f09a3b0bec1be834c9a1f097c654c2fb06fa0d2a63cd4292b261e32346c68d1e8d179601283011e8d12b623c94f4803b12b484984130046007441785e52912539a256d093105e179488f8c7917862de41af8add095a1b245f0850129ce17944178add21261b2c5ef801d031a01dc9d682a10ca60ba432c83ad2912559c02d81f5040239247ea8ff11b8e419c15b91b498f31b24692882f18f252fc03b85e52126447c41786cb003a431c6878d1d0a0212b4150829f0ca619641d69489158632a410085ab0b063f5482a94191a4d431ea5f85e5212620bc00e83eb0cf65224180826f06a20d2c0b4836929ee140486354dd86ba308aa5fc82f2b05447e1d985e4a12717949e48d25a9ce20be365882e942b140484949f1866a4e6419b8130905f20bcacf86c913e220bc50a8bc70bca00741f58be70a02349425694e100ee4eb415086530cb2522410095bf0b062f62692c9f1142a342ead88b7c942b1b242f289f1105e00741f58a15297e342c33a847d20e21054137809f08b611249d6834b2a2219641b483ad00b61f3c658911f1945342e50a94bf00ee179441789f1003a0fac6859489060209bc1508351042a05a4aa093550f561e44272835d0a0231fa685c5e5076601dc00e83eb1a16349428084ad0542522418090bb21b60d2c33c816906d2431e35790c7259d52fe4f895b6a7af1a542a28676942b53bc4f8c82f2b3e1b242f28a15105e0fac4f8801f00460c0420a80a927ae09bc1a5923d06d201dc1d982a1075a085410393c529ba19ecad094bf26aa1ebca7854bf9712295c2d994bea9bb134c5c953d7905e27c401184150892179450a801d07d65374ad293d72ac243b2acccf39069553761d994dcaa2319c4ae149f18bca20bc00e94890bca20bc4f88a15095a56642a69510ab330ecca3e49f18bca20bc00e948913e15376acc8ad8a1af0d4486b834c93e327c450ac6c9105e569c209802306ca00742f28a152912537250ac82f2b4e104c0118365003a1794a448a1494333f141258daa942b104422483eb06ba285c5108a15281a1404adf8a18ab4f1b24ae6854d0bca0d94a6e835d2b4e01dc25682a10452081c1d68301278a1fa2ad3c35d2b4e0eb429a91e120fe575e2d38a6eab4f19ecad355d589a6574e1b18af2aba30d8c57f55cf843a290aa6ec53506ba537451055cd8bca0d741d983ad09a6307aae5c2fb278955862a295612b8719b411f8588aac3007c18095c2aa230e5c2128415054202a4a4bd0cd2479520e339834aa8cf08645304ca7872e0eda417c5e527925474a4b85e5194e5444a4193c907fe0fecab7847b279213d4ab9886913e2060c4179466aa230d742f293c92a2227c2a41c5e508f64f2427a83ad07f60ffc0c195732906229ca3355118bca11ec9e484f5075a0fec1ff81832ae6520c4369466994f525c2f293c92a22572c4f6956f0bca4f24ab983eb2ac21b2450c8a21194e1f143f783b122e6166c50755cb86ba17949e489f10bca11ec9e4957307d6558436489f9140256fc28193b913e554461b285e508f64f24ab984f5292e0fac1b0886913e21b245bf956116ee56fc88f850306d22dc4255866f2a220d2aab0d57504465582ae4c6930ced537633d95c8a64f0bec99354978bca4f24a4b94ef292e17949e4835d0d92537433d94b90a6a0d94ae4d1e1139d571e22084490cbd570e34a8f46a92f17949e4949729c1544613794a2a92f17949e486c9292e0bec2f2847b2ae64f241f5947d10564f5ca8f86952ad23d0433b54f18a021e5440092cf19f753c488345e599f6))) (q (ReplayFast.packedGroup 6 0x138a4f8c35f13e20d74abf4af58d8e1e3442895a510c745c4a2f8863291a0d8cabf486395ea559c580485190c643bc36588512b0a2b7636595d890a354c442889f1ab062b72428d5312cba576c28082f510a227c42fe835d263e5944a8496550f264e540b495ecacab1f5c3ff864307121ac2b28c35d0996252a98fc5fd06ba2b4c1d6931f2be557b634482fb066e442479c8350abb721443c695fd2a630d7c42852f585ba4bd2428d65d10c61b2c4f886890d8e1e3442890f528be54c45808acd2ca217f419b86a30b8208b4a1f862b1f4154c6a98948caa131694aef4851acba1e34aed894d15f62c04280885109962bda428c5fd10a20eb4579931f874e542485b931eabb752343c6965d2b5254c628085fd05f64c7c14685a506c6577aa46c36316f10a3629a8643050e0a34a46965aaa13168ca8452f58b4a190a4f8d2f502d21b2c3c6965d13e254c2aecc35d2bb127c61af95fd13e20d7456a5531aa625616b2a8b7aaa6346d4ac28af915f654c45805585a36a56a41b1911f2b0a54c6341917f0bfa54c2ad4c36316e545c6ad48b7e93e345fc3cc880522e20da44f852f5a5ea58129c5cc6b06ba2f4a97ad38b0d8e1e34b2e95db05f61a2c97a83ad2bd92cbe2808b2eabb71b2caf0868b066e27c41b495850d46162c9df87ab20ee576c2fe86b0a7170bec9c549af8a02140c4d751b58a0246d2b2ec6c72b554e2e86b835104224e2c9d055ed86c60d74af6565b8a6a177aaf6caf9097a2bca9c5d5cd0f1a435c011801f0922122a863cc6b06be2d1236cc6030db1349e1ae8c6e8f1b1b1c0be90c72cba05f4a4c866d0cea11ec244835127163ce4b0a878d1a4e148c04f833700fa0cc49ec81a6a18f05f4863868926ae120427e84f905ea0ffc85b9389a712435a863d0c70d8e218cb2d847b090e0ee2863c17d0d8e431caf6965da6ae1204286944f09f157b6431949908f6121c1dd478d82fa1e3427b549982fa4b4c27c8d271ac14e2e0be95eca18f05f4363938b0d124d5c240942109f20ffc85b9389218d4e2e1d6938b06c656041ae84b715f14e2e0be83ad05f61a2c86b938b09025264b2e8ad2a9330d7ca4c8b6eacbb12dc56a565b82fa13e496983fb1a4e148ab2cc2191275595e1ae8c66acab0d8c5815651aca22bdab29c7d90c9159462638af2ac9f05340a881a4abdb57b486b564d803e0442b25c5170965592622493df0829535622c94d4ac8f4f342ee562b8046122ab02c86321dd580e5c4835d183d4a8e0be92a2ab0f57ccb01441b87da106a877d0ef2b0e2dd2b01d5d316d557f61ae8ad6a8bf517c5b955f386ba58aaaf1d5b32b5d56961ae95aea8db55ec5b750ef86be43ba97ad0d706a2007c011848b2719342e97a8796990704440d2486390c657f24d2c9a5190613044cb4c79813e148a431d5a502fa31e44318d0b2be651b427e82f52c06171caf155f3ab4a5814af94c8989aa3222b16c0a908d15696ad2962cac8b03540f89643815211b2b20c2d905ae29cab1fc2dd15e558b6b168c792b0958b6b168c792b5d58f63658bc4ac770b6416b8a76ac732cf41af8c5cac5f190c3eb962f0fa958b6b1683af1a1631e4abf96378d965762b1ac4830ced58ce2fe90e8ac6316bc874562f8f8641dca77562d98f2218cb1649a5897a13544d2562dab42578e26395e2ac570d7c567562781661bac94b561d8a06540aad2c6c71a1531e668586c718f1290e16e8a4298f3342c431961d2c4e05f463c84fd05ea580cad255f382fa0becaf956279a160d8c1ae95a92b062becb138af507da4c6cb14c6cb1605589e57d850110a21b2c58185fd07520ebc85b8af3263e54ec51c562588a61912b11c3370d45588688783b4ac3f0c441a5561d9a16218c2c585c30b8e16e41b1835d2b52560c5818af315fe17f422a868121be13f42808c7915f55866223944eac0b05f44318d0b0b8e0becb0255ed803e57b2ad2d6192b494c7e3eb87d50f8641dc35586b10cc24c7ab05c447081d58161a8834d058a582a63cc17d18f213daad2d2f725ca13e2685d6052b4a342ab0dc5392ad55696b02886309925682abfd5a52ace55fab0cd5f306020c0c9d54b3f84062cfab0bd2c10835532e1f694caac0b5814adb5615834a06a4063807cac2704a440d561188ea41f2b07c4532c1b17f4320560b84f6582601183b4ac0f129c33b55f3abe643642af532b8a724caab02c4c92c094e5623a9394ac0b218cac0450f8a1e4d5ab01d5f30abe0ea486d90c6ac03132ca705353a6a61a6aaffd5b71a1557f643195fbab025682645c4d3191557e626b89acabef0b5c87455f586020d2aaf9c6730a7e435aaf6c1112b99568656994c386be2dba639c35d18e55176a2e8b91098e2eb2a2ed45d2985564e2ce90eca9c3268426389aaa99f04a40af546dab2650b26b0c4470a45229e453886c963751b4a678b1a91ab42dc1a548a786ba229a468c8d1097e235258dccd1097a322251ac1310655218eaf683ab10c611e46b086892b42431a431d5ed0d8e0ecc1d895ed0d96119c58d88630a3628d4af095ef20b6042c87d849302d211cca7087a10a5e07640d5807d018a0cdc0b355f189a62592af7c45308aa2e02af6c863076257b487a95e309a613544bb50fb821643ec03e81a8abdb218caf5c3b12bd357a426984bd177557a65c895e7897e2e12abfd57f15a1) (q (ReplayFast.packedGroup 6 0x113405687e924ee0744b4b8fc71b5a3fec76c87dd1eb549de28d9697205e40f421c9276ad030a04107939109260ce43369680ac035804140568186625a7c1965601841e4f1294fcfc7204e4a7c81e54e18a0633ca644d60119125382921d24305015216b40829d290a042c32c855f0ce2124aa42d681053a01dc1da853d29095a06b4780772d1a5a0405582810046548c1da810b21ea195c22692f30a355a06b4794ab00e24f4cb4a810b2d02124ab4fc2c52d3b07441c35681821641c413480ad03ca5a040b35695ad1e01dc1da802307320a04053969509f213cc0ce819f0a464f4ca67569b8952057ab4ac5212d295a6681c86a9203d5a5e1ae95e0ad2b545c58d529f8ad64a7ab47d68d0a764b642f882712d1d5a4e12882451b195a3e97c9489103f00c440f568dad1a5a3cb48c65305395a3e16382810c96548ab46c53b0c96157a485c90b09fe2402477c8ef096e2402b45cdaf1ffa092c7e4568982e604140f281a2acdf1a5c242966ead0f0eac453c8a72cef41c4b3b8024acbf597c1aa835d1495597eb2f8a4c9963297c1ae8a80991732c42648c8a90374964290851b03a6206ab42ccef2d070d74a2e56818672049c0af51098d2e4422b3fc35d173d59f603b8428ab8b04a4195546b8cea0cb2677ccef184e131c6224cef89925712658ccb1098e33ba4d2d46b134926ee4dd967b89fe26dab3ccfb52812366a37ac03b0de959de084849297f72fec1ae835516cd2fee5fd8b7ca4ef36b48108fc71e4a3fec7ce80bb281207dc93b529f9f3a36b47e39027206a00aca04929ea5d704bc97556758d165982b39c0e701d219dab38cbf90b5e597ab36c09f015207c2b32c0f30ced598617f832cac6f03a40d455458392148aa29c1e72a894fde0e38386914b58dc7da824f1b35227e0e481a4911f1a2cb114869866e0cb241dc5f9284e14ec2fa84492cca157c1cb822327ee182c30882430d9659842068653053e20ec0388025015a05ec24484f5216a074c0e481a5020a577241dc8692cd20ce4447889f10761674452483b86ae20ea44fc357113d223eb36888f114a525483c84fd06da514c2818898acdb0d7446356618ca64eb2434c86506aa21a29fbc53b2cca157c11185f5072e1124b3696610d9a59c429d86870c42501c33b802501ce4fdc07881a909ea072495756718a7617d4b32855f044659b436683972cc2112431980a3014e00940bd84f50a461a24b37c2ff0ced59b61cb8449081a4fac9d682c105e602640698025262e03940d356658aba0a743279664acd70efc827474183f61d02b34c03f01420e1c1955667891213d251ac33914695996150829d00e2598e16082f2acc311243368489004a028ca038632acbf0d5c531565d86ba29fab1bc24d04ae3632a13c53b04e617c4b1b817d284e0d3c16686c303aa48fab1bd6370a7609cc2f885f52cab11249f44c3386ba30ca5cdcb9b08a22e3a640c455192a3202b28c35d183958de29d82730bea17c403b93ad08020a84160865304460bcc04c80d3004a05e40d35495a92a23eab14d1670e3d5816038829e9e8f3d1c63e4c6198c20d745e455fdaaa625e2af6d2d3285a576e243840eabb317f486f55d385760bba9c4d3892609573eafe8afaab6f2c5426184d9167243d44af55b3977a43d44bc55b192d213645c155a98b52291a4a7d5a9099a13444a755a9961613644a855a586c621b2ad1c35d15e556661ae95d290ab00c442a559582fa13e2ac5c28f1e3541f6ad1907cab130ce419855858a6a1772ac1c5911a552a2e2d385a90b422a2aa86c3ed197d4e2698e965aa6ab5764ac2534b8d2a16027a3c35d17c93d062d48a7e99f7311c1ae8bae99931eb4a864c83813e1492599c38102ea0d32593c4bf09ae26c258bc4bf19911a36b0282fb0d1925662648ad292af17749e684e4901f150c7a0478d82fa0d32360c50919f51a363c69389097e135c264868d06c62ccc4ac90f5164d1a363c684c909ae4e2436085350d1a19ec8f08363162e203c87a8a3e901f320c407895108f224444ab8e978d263d1a58bc5010d4a135c26984bf09ba526428d8b0d12a6042c1d690fb07462c5c209816907da4d541838e968d1b1e3426b84bf2712320c9a583632a8211e487a895f101e1a344888956ab030d741b18a38aa830d7457c553f88ea33ee3f687eb0f2641dc67d84e2a7131e3425f84d709924e2456a8ad321ea252a9c4c78d09ae4e24a6190f506be258aa61c4bf223d4e263c684c929851b0636086972a7e11e49c4817d2b6611e434b938902fa56baa9fc6c12bc6320c0be848126ae0d3486b84f90a2214341bc801b0046103ca9f80aca93312fc2648b1e8d8352649a586c12b6552669a586c12b5d4f26aa08bc68d8305f41a6847b279252643609388a6ab4d541f687ab0f221392abfc3ed29e154c62df8582851b17f4146550989064cb2a46c35f2b511e363c6948d06be1e34ac4548dab6e2b82a33c35f2b11517eac08ad28b0f0a9c2c3534babf613249a5878d2b6e56c29a5d5fb09921e34ac5531f86ba2b4a8b8c2fb2b324e62824c68308ee14249a586ae9907007c8244af583e2320a56ec21b2b9d0a3610c85a5273a1f6414649f18bfa16943558863a2b64e72428c85106c6519a428d59515c51e363c68add0f1a58dc1b196288f1b2144363878d10c627c457a46638cc6) (ReplayFast.packedGroup 6 0x2b2468c10b21ea06a40d5817d0826146c22688d128a55b3e40c88a72ab71964aad56cba8e65b2c2c056cdaa460a02b65c60b0c2e0a02a57c09d295d5b260e1818aad7f06acb51c1a701ca0442b49c567150d538628094e0ac6b0d745d64da59f7e091c6d253b788b64edab10c697025212c2abcc53f2d4552160128179166d43ee09280f4a15b0bec8844eb78d2e58d257ac10523b12b2e15082a305ce0a0242ac2250402442240fc3551595206657a95ff10aa3adcb4292f30756042c40f866b0a7e2064b3b481fa5e6042c4cc881f2d75215675b88a72d0a57fc42a81a7035243ec24889992cda4ee429081d3215921561d588552cee007c0c581c30396073c0d584b32d253ade57a88a71d6e05f4abc4eb7834e1a34a428397076a5afc87d8eb6aaf31a34abc96bf290a02949f455798d1a14ecb10855f0c9655e496c56c788f23a5ab62c10b25e55b0e30585f0ad831aa47ca56bf87565afc85b969f02fa0d42b5fc2772ced531e34994c6ad7b1484761962d83aa0d32abcc3972af13f3e05380a92c5a3f3ab5dcb3927855ae68f584f72d6f110c2915187834e461c0d456b582b20ce2b59c35717dd5ac63368584ad5f1974214566782f6599a9e1c48127855aa605596a8ad5b0aec16085f0ac5b026cb1656ab839604c2b54c09f05d55a9e101827eaa1b07340c54d03803e0892679ccf32a1a340ab52c791259d45961ac9164ad47008cabc56a181ba046ab4fc53b0be217d430793e8ad370b1414056998bb2098ab4bc39d08195a56198832d03a204c241dc53b10755a4e0858998ad1f309cb46c35d17215546aa88b9ead0326041ae89649907026c6415359a8424d62b3cc12922124ba4b35c2c9048559a66b084f8ab4b0b3431a4855ab4a2152b27c4a3107d464e8c9832aac0342f4012846901463f3aad1c48902f652acabed60b09f152ae27984f5081e05ec85e5407815a1444472c17709e9229e472968507660eac45385b72956501c34691c500fa182cabe54078b6e55d40388297281a185c30a835102ea02b434a9406a95719bca0390b6914f5a141d583b311ca229c346807d0a76026404d809f216e52ac2069484a95705f423d84f5278a148aa42d48525b1229e472942700e25a141d583b32956229c11182970532568c32f95c708d1568ead18351069605e41bc90bd0c69568e18195a3216d229ea5596850756157c29f88a6ab8f0294b3b54ab91ca5a141d5855d0cb20a7413788a691a300c446854858c962ba2472c8e50b6e55d4a4291c52d0a0ecc1d5807d0132026c04f80c92cee197c00f82050c162c3ca55818b2c2a12449eb548591ca16dc0388077281a18542349484ab6f1a5459c8676ab4742f40518634a8cf29bc1ae8a4e962700a402648e59626239414191c5290950265c9835d18512c4e2ac88e516264be41cb8425050601f404c8b39278a0d7c1b18b6b097a2dc2921d2431b0250247c04b1391ca519cb4288e505060ecc03e80990136027c2ac83ab16264b2459c93c52cee007c0c590fb133152de5b7943186ae2fb2881c331163b03bc33b494f813a026c1c348e591ca47144a793d30f9e2c725a8c3cf07ba369a58ed5a3159d253e32c894e946b1a5ca63494f91ca47144a7865f163a4be42128449279e4fac2af847b00fa027404d8387044a007c1028201278a43cc51a4b1d91ca253c8e2865f27a62ba4942807d0766267c3e78aef89922c2a574c53b0bea46242af494f91ca15644a792f9072e109403e809b013e02648e28b39278a162c2918aef2b562ba42818af895d30d545744aef963a2d44582835515dd2d463fd8ae906da0d5c5664ae995ce12f45744b3985fa52da597c041014659a2589c5210a4647b40bd91032789253e4a78af587665a124cfcb13098e2caa4a7c64b11ca215457a8b390aba156403e809b013e253c1d594ab2cee148400f818b21f60ce4a18820b278a267c5a88b2f119d2d46adb8b50a8630bf4109494f80fa026c04f83b50732253c9dc8b1a929f4f4c29191ed2862253a94fc12302bd4a1604e809f0c692bd659c88e504fa027403e83b30aba09f404e82c5058e02ac053827f1e722bd458d42f985f223a257ac07d084e007c9e984952b8e4a140c58af50966593c94f8c8b0a4e5a62ae3d3d30a4247b4240819d033e4e34b4d894e9673192c96c494f929e322258ecb1516722c745a484512cd5490eb49967891cb490c14b855d0532156c47292f91076571c587483b907617c2a5bc2ff00493eee221846891cb490c14b922d0532157411194b707563eec23f9071217a028c4728fcf8c6a197a7ddd60121e63f3a6d0c35d1779364e6d08fbb04ae364a6d0c24d049e3682b00d677092602840529359033e47b2a67c2cb048552de921855d00e201dc97294b71636533c23484432771533e9e987cf1912265e26484d7132d52de58d948508d2110c2575485a7a652daa18c19d033e533a93bc0392861490e03b968f24864be41cb8b0f0826111c23d84f5033e124a921d2432d0a0eaca4292770cb2157c29f8fcf9f9e59daa55c47b09f2067c9795277a4865a141d586590abe19ac29f8ec52ced227e44f8b4ca4875a3c03b968d00e20a7493b95232486197a93bd68f053a52acb4283ab290a5a342ac927704d259da93bc657053a52ac9c8807127a65804b40819f0342124427c83390a36))))) (q (q (q (ReplayFast.packedGroup 6 0x3ef60e7962c9f0f1204b4b4d959f0e36546c44f879f0e092c1238f929f0f3e1c1288fbc9de706dc0dd8ef2ae6706dc0d781bb1d652c0e5838aff29222c0aa83c47b05f60614a83573188f25882b93c50111f5493e92792e2ad8719ec83f539788ee4e5aac7d58f06a13be62a096c29c075c9c77c8e02a3771cac39686d30e9a46eab97c58d2e5b180434090deae57182c9495729858e186ab93c1971c0508de15a8236a8d719b4a354f1580ca018c78a542f887a50bab92c49d251d5c8e058804eae430b1c140571fae3e3e7c7fe82451f915c7eb8f825304923ed2b8fcf8b049a3e02331c50120ee1e4433186aa981b31446068d06ae375c6c6ee522b8c6248ac319571b9cca064472d4e039c06063c6fb4ef983263be2695d71b1a555c760cb81931e0534ae6958ab7158a163455f534fa69e1922b8dd71b2e3a2ad42ca8ab0ae3b163c2d08abcae3716742d485af1a2934ae6958d210b32345a695c5930b4a34aab8cc5ab1a41385e1258e16ad5700acb55571784ae014ab8ac02b0099507e0a3941e9aab051c09e8d54ae27090c18c910aae23009c035570f81c2046ab86d38d04f15c2e22393e8adf313740c456f58ae619da751c1b31d455aae128804aabef0e4c21a83c2ab77009c02655658882513aa87c1cf030d50ae03280631be908ae2ad822a8e7f375c6e8873f1ba9504e01083b6a81725ac2818978a60314e42dc855ea563033c909c2bd05e547765a681c50349473607596aaa35303340f84cd999b2132468b515ba5660f0c88bc00f002a4472510c6012922166416e87da926f24dc4ca81dd144124de0f081df126d3e9e16091b721213afeadd86049d5f100c27c49c7a3ba08aa490c6890d4524562a18584920319c427a84f9073e582a47fc447081923ce2fe8cc927391f6632087d90a9d23be1b4822f065923b620584f291c712142584437a922456ca28433d8bfa19ec29b917320f25254afb87ed0fe607043e187bd0db6177c2b6803b067a10da449c0c30862445a3d8c5350f621f04b7c85508bbb543c2ee488988464c0243fc56b0aca40a243dc2a925610c1e3d6878b0aae0c1c247427584ea09ac346487581864732438c035235121b601480df031e02e40b79413009921960df849b2d412166068803d03aa473a424c2c3015920e621a8393078120d606f81af02dd084613e8279042217ba415c1bf24251ba642c86e90fcd209e2f59464904b14ec2f848158176013a17ad40b10c907ce2a088bc814b448411c401b803612fca15401b83e6029405085232856140c17a89c7111212dc476803f00360ec448a88490452086c7d3849d1d7d07ce0f9881512420bd444992f311dd205625f890083e7205448081f3007e12fc2608921104e0bd40ab849b093214a475741f3904a2054480803f007a1304413810b03e60592412c81511dd20760be9564902b2054a15850305ea5bd240ac81511260bd440e887511fe135c479481d902a224c40e84bf05ea20ac260882490570bd443d481d85ea20d240ac0a50142148c40e82f5102a20ac41ac4bf111120ae17a847b097e0d94b858838902b11ec40a481d88f6029405085230a06205643a835710691a16345882b0d0a135c264866d103a21b445690f51029207626b84bf11c643cc40e486d8d0a1324349835d10fe21b443846858d0a5c341b08838ae1b19b4b85869711fd5c2eb7a84c121e62092342c8c305ea1a1434488c70a0622c2432c35510c9242e1f585ee91e723cc40e48998bd6103a41ac89925a620d2479c10b1069224e48585030a0223ca43dc10b112521b643683b1122221eab84c5012a7d5c1e10a9450a69f4d3c34d5705826e04d46bd57038ce619ac19857019b1a15ac6d356ff89461f8ab7ec2fb25855bee3d687c3261e5be6b2d821504be0a72b7bc695114e19cc19a54fb8a661ffc40088030f5a1eec36d94faa75f22f41399482886f180433e93af0a6e177c84990e9086e15bc0fd96f6abef16bcafb56f78186161ab7ac49511c612dc47656f38ca60a8ab78c2c7271a4fd26f6c6811bd94ff621793fca6430ab499052ad83724ab2947c135251d54a62f5952893d70d744f55449816a512294bc0b3252d4f6607193d8a2530ae48945149806e4522948c1b3252149860659260a84b00dca1256ef8ad64df48aad155046d4a3e0d896a08fc704ec9fe83d121821f8c0098003251d20fe031883eaddb1eb42ab461b81aa45aa30cc6190c355bae1fd84f2add30b049b456e7813a027c31856e58be242142c456e3825a503ab70c12d09615b7e0968330adbb2ce451a56db862a19dab6cc12306615b5e09484af0cea4ba2b6ac6152ad55b4e336866f01e943ee85b8025020a05e424290faad9f031403e46f1816a1bc2b43c55f0a7a0ed2b00c36d16a9571e34b84b0aab719cc335832ea8271c5436f51878afa19da597c475091d2c3e0ea838691a313cc27c9287039e02b2453c6950b092066b4283b31032229caba82232d0e5a12465c47b08fe062a453c8cb2d0a229c468801901422cbc19c918702164bcc0c548d190325a1445383ab2ab65b44b3b48cb90325b3cb6894272d0a0eac465967700320264b0048cbad0a0eac40c96cf2da2509c45382e905ce197432995c711a20284052803128260ce40f88b0f11963d5c70184191eb15b4629f82230abd571ea42837b2b8e) (q (ReplayFast.packedGroup 6 0x499c6e9578d854a0af46e981fb04721c349f04b1d81da2c72bc5c3231bb55de606b9778a24b4494027521d83aa1b0c2f5921caf135c6c6e957878026005408d870d04655e163b6876f2182448408d801104655e0e2b085670c66193c6f25781807a033c056577d9bc61264bbe577f867606340c3577d9bc656d43b38859026602bc1e0800f000e3764026831706261b846e993731bb55dee0d982ab0f4d470e03282b122b1216642c977b02a237628c7c2a9055e375c8e18dd490b3053cbbb8de1231e376c6ee843d10b20b346f3577b82ce0c4c6ed918f2ef33784bbbc42f1bb9463e6e78129231e035c0688dd71a6a059c1c58317066e374c1258a81097e29d28c7c127007e04cc8c78d3502ce0c5c6e98ddd010e025421583d5087a379c05682c7058237546eb81fb049608c48928052aeeb091cbb9cdd9062e374abb8c20126895dbe18b8dcaaedb074c098576b8786159c6f257699bae094406182ad0c7a4e4417082851ba95d9e06693491a6a0f34128802b0f99216621d88591bc54e1e0e38e388f9b02f402745b58b6a0f0a3cdd2671ba6030c3e691570f3a10f401d82870ac24e449c28dd505924e1c6ed81bd0e93372c282c3171bb10a1e1e8843d0fa646bc1e382871bbe14143a48de28b6b1e6c2da47478566098c3a38604ae77111cb9d571b8622376288ec0390dfe44743bb801507ed510e0329442ad1703ac9b756478796016aab2cdcf2643428c6ec52819e56377a93dc24d0496379469a926724d342846f05267a28234d46ec90a3246b14b46e751ad8ad610f48ab872d07860054037514181860adc12583d1285d3cae210956490b310bc42c8de090eb0c4c6ec478380020034933475f81de56da3a9c4170ea6376c0dc8dcd0d6e3b0a3a9c447010602440d686c3244e56941c386370bae17ac19d84571baa49a43c24749885e1d4c3e6877322ae1e0c1e188750722005420b87488ea70ab431e842f0c121a947618dcd037206dc3a6cddb0646372a3a4c2e31bca0ab431e842f2e16582c27784eb0bae373493d81b9036e37446ed8dcb0646374c2b582450c0a48d411942878726377c007839105c63794156863d018610bc01d86ff0dfa46b43af8745082e0a1c30285610ad6374c2938de32e1613ac93d8dd1264a0e569c88dd4850f0e4c1ca8015001e030c217803b083e1de43df85e3050e45041aa858685c70ab431e80c3085e00ec1e787490e9a4c8412b824d1a6a37646e990a30622373c6ed81b305c64c8c1c8800f07261bfc8d68ddf0ebe14ac20b92811bc6175cb0542e38e921d3499082571a6a37648518dcf049a374c1888ddb036618f406182ad05c60a0c217803b0ede455c3ce9159250201942eb8f391ba91d363a68257049a34d46ec8dd321460c446e7838b1bb51d363a482ad0c7a030c79547498ac60f3c156863d085e1d343a4875322ae1dcc3c49323078e4a04304887507220e4c28185d7082e377cb058de2ab6b37640a9959b87aa34d2a69c33b22f14d168d28024a1a7434c6ec521fa266463e0a98dd88aeb4f848c793448ae315d42b84e5780e206aa644cc89132f134c4cb492b9256132449a4b539ce20d641af8b529c07380c72b4eb39d62149c75951619ae204fc7554f7f988e132463f4e4f827e05140a38e4e95a702e48b049e5988a287c07f8b7c93bb56d457b49ad940226b24a8cb3925d12496492895113ca03f44ee495181f203ec569492592a2249407f894a9cef11dcb234e7186ba0d8c1ab8ae492f7487c4bd835d12c1396609d811e9c4302dc20c842d0de601aa70bc1b1093a047a707c0652e3536560d081129b0329e452bc35d14ad275653c836113a935260588e5894d729641ab8a6a9a830d745c446f38de6115a69cd391271e0a82513c6f9284a004c1e049f993f23e7c7e482471b5d27e64fc824f049236024fccf8104aa3632498c931144e03f44fc4d379a82352469c824d1a6d352612782571c1d35067108e171a812296452968a9403534cacd8a00924735244914d8b842a38da6a4c1e103ba273a491c93f03be248a6a3cd491a8e35441258e769a8f39c41268d469afb36546c58f7f1afa36546c58f7f1afd5d96526943f14f1362e6ca825304aa09246c54d7d849a35f2bb1cc2106ba2e2a4f1c35f06c2278a374c4170dd15d862f58428aebf008c1dc575d88f25722985d30b214d5d6e19c832eac8f0fb4b2384e0ae370ac48a44e71849e095c73853338cde19cc2bf4f7f849e095c12a8f7e9bf737ecb8d47f78cde4cca3f2c7f70fca4f8aa87c021090e13e4a8784f28fe301d43f882a0aeb30a5415f8351039a02b29dac42907d64ed2babd75504de2352baac025030a2cdaba9c53b004209cc18188bd245a0d44224818508195d461398e372e9f0a84064807a9b674e446d985f0ae9b1124908574b81ba0472ba4d22307713afe75f83c6ae8f471c41c574586ba264aba1c2a90465420e03a82a2902702dc41c8419102528ae0de96a09377135c4d349af945603f44ff4957935e26ea273c95707da420c33284e692af0fb44ab486390c64c12ba0c5410be15cfe1398277044d4d4e29b85fb0b2a4d4aab1c25f2ac55cf603882a28f630b443d8573b873a13ac20a5739ace600927afc4f91ebe13cab9bc26f06a15b76b6e8024add3112cb745653aca6155ab9ac403285958b622584472525) (ReplayFast.packedGroup 6 0x466e05092a8a30306f40038003005604646e88711271e1dc48b5c5610fa637728adc433057245628a7cddb0366373c0698ddb037a372c0d98dcf008e05440f8481584962052894c2c122d5445605c81470099385e2fc80d70b06196c84a80ab07c211ba4e6c5d92501250e39991350ee21b741e1800700a10ace1599698909701941429114908750941e04809a242491a050c0bd01822732023cddd014237840238dcb038a373c0e987fd8a56378a023c0a11bc210bc0238dd3093a20246e793210386071c69a8dcd1bb602f43fe480981425e72095c13d1c2d02869248ddd0256376c0e68dcd00c6071c6e780b903aa378c0e88dcb2676453c0508de5008e374c0d680a70876128c42192772c9e43046eb82af0dc637548cd88091ba104ae0958dcb038a373c0e9884a825747c40238dd3035a04ac8c0811f1b9a073cbd4412b808e374c0508de5014e1c3c8908943049604aa4a1c0471ba602846f281ad014e4ffc7ed911b017637446ea8dd710130a4c8c840a1808e374c12788090172373c0e281c3038e372c6e68ddb23e2028493290c1000a1b8c4a14809a252011c6e9824f035a37742b383d722b60ad46ed914f1012469e8938052a29f071c0e88dcf0276372a8a1d38d050144a60238dd3049e021c8949139ad56378a894c0471ba606b40e981d50392372c6ed930d1b9d298e05f80bb139b373c9908d34901306b40e881cd03aa372c99d88091bc5250e02883d71bb902860e281c31b9644e46e640478a0a5e7c6e58047035a34d48f880a10172453c9b890c10dc6014c49ec3d51bb9082e990813d1b9d02866e781c71bb607246f181c31b9a011c05380a10486250c2b08de7227210fc15c870f22861e7405d91288143373c0e38ddb0386373402380a9014e028410582091baa0d4c1a0893d28a627341b08a62a29f12746ee484b8a52378a023d79f1a6a47c402342ef8e221dc41e3412ba33a375a023c1ad014e34d41778de5008e4e149c88dd1229e375412897751bce01941598dd71b963764188919d109637846e79777017a070c99d9148808f0bbc6f28579008e372c050823f064204ac9a2404785de37942bb8de71bba10f469a80471bc607540e4884b1b9d011e6ee84a31bce15840d6811f0e221dc48a583c9008e003c009914921d70ae4bd142ef9a6a06b404d80a72f56095412b8de31ba237646eb9385062e0c4418683191b96376c1778dcf038643ac6e6933b05e60a4c89c8ef91baa1c2438783410e2a1d749f18171234e377c26e96491bcd5eae0e981d50392372c1778dce9287029c12185771bca37742b081ad07a6250c0938dcb093a047c38890c10ee21b8c1e283c7000e10bc0288de12493423c69a4943814e090c2bb8de501365eac4a18de303a607246e58dcf22660bba4a1cddd087612649248943025e372abd5c1d103aa372c2598de30936250ab55c43b1bb9453e6e8825504a237948a78dd6a493126c0d680a7048615842bb8ddd1bca047c1e987110ee2452a393c7270ed947c69a68147038a373a894d1291bad452e25183c690970bbc6f28d350172376c4258dd104a2375c8a78de7229637728a7c09b0aee49249c882a0a29706b415c843d2296128c6f181cf1b9a4cec0319148a29750948a58065210b003c6ea83c90ac24e42425c2ef1bca1cfe10091e485df34d405c8ddb0142212c6f3873f210a09546e88dd904024e3c18c830d0ac215ec6ee867707ae0bbc6f181cf1b9a461438890c10ee21b8c9a2804d0912001c3e983c31bc210d499e50859a6a02e40d690851ba200ac8d1804b1b9a1b740e787071bc6126c72c50859a6a02e46ed8ddd07ae0bbc0298de30dba073c38391851b991cfe4258de71a6a02e46ed81ad0152029c6eb82ab0716095c8f4914f0d4a1d743a8929523e20b9419d82830c6e42143188dd50bae0d046ee873f1b9a0bbc0e78de2909734d405c8ddb035a5eacbd68dcd039e378c354884b23d2375a89ed6ab1ba1212e69a80b92f5a37340e78de32f56376c42582551ba20bbc6ee484b9bb6378c354843f017206b404d80a7229e1e7489482f30ac21b249c7884b227a37428f4c0b90716095c8f4837485df02e40d6809b014e0f5c251843b0dea1f8c15c82ab056237846f38dd71baa195414982eeaf5b5eac69a8ddd087a450e0708063035a450abd5c0a90136028469a808505660ae41568dd51bb6375c9de81d1039a373c6e58dcd02765eac6e8802b04aa468abd5c37b26c95ea66f184a31bb95e9eb4997a3ae36376ab49c2ab05725a4ab8ac2a705665a4e6eb8de701ae11148de5235808600ec21780bd2e2a1b743708767226a48d4b498dcb046a374c18893911bb65e846ea423587ae093c2b38234ad27010cb8a86dd0ece48d422783d70b160c5c6e983e9049e5a4ab8ac3d1017a04ccb8b80532e2a375c1278dd11ba6080418b97a31b9548d62178d350ac20f441e392352f4b12746e5523582a248d2bd1c0bd057a0f3c0208133085e0c4418c830d0486376c2b081bd2f463744b8a86dd0ece1c1c3e9801302315e8e0de9345044a036c1498e0f1ba95e860de91c2af3f423c9908dcf2f3b14b46f0579b81a6477abccc041064219dc8d280ef20e2122abcbc39307855e56066909888d710842355793868205c2bc8c1bd006e50748ac915f0e5a004411c541d80160034a0e578f8592))) (q (ReplayFast.packedGroup 6 0x175c89c40458e9e0b940758dcd00c6005c8688dd7057a46b402290d31a6a37746e98039087a1bdc05080b91bc2385c6e74045a35a1cac17290d11bae0af46e9803901d6373415f8ddb057637541a081fb01da0d4c3a78063002e45ac37b8ddd0ad601bc8698dd91a6a02e40228dcf02a225fa8d6c0eb1b9a0b948688dd7057e376c15d8dd506820af46e981fb0e9e02ac00b80db0042454c38a826702e2175c2ec913989ba10546ef50d1a1a25dca88ec5792de94346868927b1bb943468b5803914c61d3c17280eb1b9a018c00b86fd0ea2448488e8ddb227234d49908dcf21a218ec31e92691bc944e63a7803901d63734031801722b237741ea91aca23b0b146ea81fb00de37723a7c2e5015602740758dcd002e006404181bb035e06e46f18dcf1bb642d4990936b0592379c69a8dd71ba6092c6ee872787aa50ba35fc3cd285e34d2306d21f1a6915c6127928b1bc90b96172850b90ea376a172c5051ba600e40758dcd00c603b400b80db003e0da40dc850b23d20b9438c85710856112c22486ff1bba378c6ef877709be4f8c1c983410e4e0fda2b8c2e50e32142c8f480eb1b9a06e41b485051ba6018c07780ed002e007c023860d0ac215c46ee8de50e821d3c6ea90c30d7e175c2f58de31bbe10ec26f911c8e9f06e400b80db004207ec1a09443227e05c421a872b09ba377c8a984150bae099a3a0c047049a093c6eb97811a691afe86185e90bd619dc27c91388c1b006402380ad05ca1c6428591e901d637340dc83690a0a374c07780ed01b6008400f860d0d7e1d046ef874f218642e46ea84dd2f251d06010850b0d7e37748f480eb1b9a018c00b81b90a0a374c01c80ed01de006402380ad0c1a1bfc3bb86fd0e8a0da406d801f07261d048618dd503f644bc1b382608e8300e402385d707ee137489c86770bd21d0289cc6bd0952149235fc50b23d203ac6e68063002e06e42828dd30072008407680ef0032011c056860d0dfe1ddc172871906d2036c00f8de32272377c26f93e30682375486185d70d7d44e66e6874f09ea10523a7c0390bae17ac3a0c7411ba9183689c80471bba10bc6f0860d086a377a306d24908c6582c9e7860d0cee12a429142e58a1647a40758dcd037214146e9803900c6005c04b977701da03bc28580eb1b9a06e403180170a0a374c01c91e9012e0064023842b015a5aac6f1874f0e5e0da400f8de1269247440688dcf1bae34d41c5824b05ca18dc6ee84351bbe49242b0913f1baa17ac86152498c5e18cc2f3921d8d7a19da8f4c019008e02bc05080ad088a3782285c0eb1b9a14146e98019008e379c8f480af014202b46f08443088237746f18ddf09be126428547278bae430c6ea450ba6fa1c9c28551e9a3d2379a905c56b1bb947a68b58ddd1bb214146e9856b007203ac6e68063002e06e437e912106d203bc076801f0636491c11c91450cee37540fb927b27ea37446eb853b2e7e4d928b5c43d1bb9430e1a68280811f37849a480d701a2373c6eb8d3502760f5cb8b4017a186379c6ee808f002e025406d804705fe45ac2b085770af6187430f86351bca28d407784891b9614946f1882b25361c446ef87710bd6452c6ea83cf23d237828b5c017054a43ae00f8242a1870ae46ed971b002d023e00b808f21d6379a194d0c30241023e06d808f088a112c2248de11bba378c6ef83cd0652372c251882b2187430c41c4329802e03ac07783290646376cb78916aa3e30bfc07583230699461e94d8dca811f005c152801f011e0a046ea82b12f45023e1528019002e008400f90b7011e090c31ac57b230d023e0108019216e0cec15280db003e011c077848901e612146e584151b9a377c04785611bba0d343f2920b1bc5023e31a837d27ea570200bc2a50032007c0238dd3056e0ad415482af1bce376c6eb8dd5231e378400b936b015a373c047827b0ed64ca43fe408f9ba60abc6ea82b51bb6023c1a38021003242dc00b82b71bce007c02385e923e2378c90e8485299212a407a521d8d8648742448524a3e3374c1578dd5056e379c2f58ddf0bae0ad46ed808f068e373419d809501b6137c9f1871d0eee1afe1fb83931bb9023e6e982a91bae011c15280172f0234d415a8ddb00324dac6e7918f1bc20abc6ea82b71bce0254042801f05024b3417f86c30d7e378c0778dcb2dfe377200bcdd3056a376c152804723e20e1c15b8de70892377c6ee83930896378c00c918f1bc20abc6ea82a91bae0ad46ed8095011e022c06d8021067642dc1a38dcd09be4f8c38b871d22ae1ddc1fb85d723ee37440fb8017005634d493f83cd2ed547c615b8de70892377c6ee83930896378c00c918f1bc20abc6ea82a91bae0ad46ed808f01160a9406d801f0c4609ec140829306760d1c6e88dcd03ee4f8c38b8017005634d42959564a31f0adc6f38047088a463a8f4d715055e374a35fc6bf0bd219da8cdc1c10626376a3a6c1bf03821d3289ec5d91ba917362e68d2b1bc91d6e17e951127ad1866160861905e50dd63528dcf036202bc6eb82cb008e010c09d80d91bb20c446ed9693071647a41ba8de50eb615dc3709385227945ae1588dd4801706f437080370142470c6ea86dd0ece002c00987a7056a374cbcf8d3522d64e421cac1bd006e028409d918123361b7437087670e0e04640098ddd085e1f4c8e185610729) (q (ReplayFast.packedGroup 6 0x103237cc6bf1bce0f246e980971bc600642528dcf26425ba469a824b1bad129609086bf1bce03b404b8de303fa186c0228dcb002e036c0d884a48d7f025c6f1812103fa186c0248dcd1bba01146e5801701b6006402386ff1bae478c6f086bf1b9e06c43f18d352f02033c22391331bbe04cc03386f88d7f1afc09080971bc600640248dcd0dfe375c8f18de10c360f246e980171bba15ac990936901a60f3469a84472d520bcc9bd82471bbe18dc3b78dd10f3a0a4c89e86048d7f048404b8de3003201246e686ff1bae478c6f08ddd0792374c2b581fd0c3601146e58017011e06c46e793210d7d1bfe6ee83c91ba615ac04b8de3024207f430d80451b96005c00c927b011e06c46e79321253a34d48a08de08243186c1e48dd31bba01146e580170dfe048439a8de70ad65e446ed82bf058a375c6ea927b2f1e44fc6f087330ee24df499e41218c360f246e98ddd008a372c06d808314c6375c16082bb0242379c6ea870f0ad6202239ac61b008a372c00b80db059a0b1c6ed8dd5037a472237fc61b012e378c0248dcd008a372c00b80db09de377c03386ff0e6a379c1668ddb037a457a39ac6ff0092373404b8de309de377c26e861b0792374c6ee80451b96005c2b597912702376c2ec82c51ba91bfe30d80971bc601146e580db0106298c6eb82c1057604846f38dd50e121dd40248dcd1bba137427790691bbd0f260228dcb1bba12741e482bd1bae298c0228dcb0592376c0de82c31baa019400b80db22bd0f2630d83c91bba01146e580db2f3e34d41e890eb0ac20f1c3b690c127aa5e8a30dcddd008a5e921e4c0971bc607f46ee80451b9600640238de1253a110c6e780ad0362034469a813b093a025c6f180491b9a01146e5801701b61be40338ddf05cb13bc28f41fd8032011c05780a1015a110c6f04097812e374c0fe82c9008a372c0df8ddd094601246e680f301e2005c06d82e522be01940338dd51bbe0d1ca3985ed064a19da172c01f05c907f604b8dd3003e07f45318dd7057a0b9630d8561048507f66ed81fd1bba036c0228dcb10561c2c04b8dd3037e128c0248dcd01e200dc00b915f2386375416180ed1bce0cbc97486910d52240a0fecddd01b601146e5882b0e221dc438580971ba606fc2518037002e07f48af91c3210907f60248dcd01e6298c6eb82bd2e26158430d4097812e375c6ee81fd1bce15ac17280451b9606fc251801701b6186ca0e915e85cb37740228dcb01b60aec6ea82e5105507f604b8dd7008a372c0df8ddd0946005c06d82c123d2457c076c0491b9a008400f806500ce37540768dde812f01146e581bf1bba128c00b80db14c6025c69a93211b9e0f246f381fd094b04f437c41fd803e01940338dd51bbe07f42f597208793298c0228dcb037e37742518017068315ac93d808e83fb01246e68ddd008a372c06d833b068e376c41591ef2529025e53180451b9606fc6ee84a30092373400b8021003e092c047856b1bce025c03280671baa377c16380ed889217ac14081850829025e0228dcb002e06fc6ee84a301b64d3437c408fa566445c1e44049811e01246f380451b9606dc0318ddd002e036c00c8047058247a404b80ad2f02034c06b8d351b9e378409d842f2291025e0248de7008a372c0db80631bba00dc00b842b0892112c22286ff1bbe378c6f087710726128c1e683c0811f375c04b8a63011e374c4bf8ddd008a372c00c8047085610bc0568de101a24d2469a87dd1b9d025e53180491bce023c6e9804502d25b4c6e581b71bba005c06d8021008e02ac16682c71bb637541a080ed12fe05c421d843509ba378c6ef84150c4a238c29240498092375c5318096809301246ee808f1ba615ac0228dcb0576375424e978c812f025c6ee40499bba10f40478dd30ad601140b48dcb036e018c01b801701b6006402382ff01ea11cc30d86fd0dfe45248af914522421dc425184a524f608e46f18dd7002a07dc0fe91d107861cd46f08049079e097230dcddd008a372c06d8019008e02bc05080ad1bc2110c2208de32536377a047c01f011e186c5318d5d1bad186e0b4897f1bba01146e58019008e10ac21e843b085e379c6f18de10596186c8e880ad05fe034407a8d35091212141ba8c82811f5c6c0474e178d86320a047c08f1bca385c0508a631bc2375c15e919c9c2f023c6f285771bba379c04bc43d012d25fe6ee8097808a372c03181b701b6005c24e915e811f376c0b48ddd008a372c00c80470b1625fc16591e9012e10ac21780ad1bc24d2404780d11b9e1b7469a87072309025e02281690b1625fc16591e90af615846e581b700c6377401b801701b6008400c80470dfa1bfc3d380970eba1dc436e90c110564f846f18495089602b404783cf07860e4c6ef8e170d4a149424495b69c2f4ab41bb8dd5067617aca39497fada64ccc2bf867101e91e0e1a38dd48e9f04ec6e7420b8416372a38dc04d000a08e238bc60d009d1c3612588150c1b0014118420b84164d3469a4353849e1e0c8a242e58e1a491a076c71b0eba1d1438b872d03f6098411882d523f501166ee82e5008a379c1658dd301da0b1c6ea809d0582375c88d824b0c1903b617280451bce0b2c6e9803901d637341668ddb058e37541a081fb0582375c531874f0156018c00b80db00421cac39691530e2a45641338171086a) (ReplayFast.packedGroup 6 0x15842bb85790ae6379c156863d050e089c1288dd11bb21e6c18883170c1218146ed830d1b96175c3548677037a378c36b8ddf088e13ac8d5422794c65e7c69a8235000e00ac3e98dd10ede15741008751044e0a0c1704287af3e34d436e8767050d0cfe6ee808505a25e7c69a8047270a37440158251046a1b943a8976904860cfc9e540a1854e176a042c0851bad025e8cd81bf1b9502160428de50142196c04b92131ba5025e0428de50142196c25280971bbe0f8423540979bba021405080311bce10f46f2865b012e0e4c35e83c30ed2454c17982ed05760a0c6ea81fb05651af6bcf959a8bcf0f5436740a19bba3784217979f1a6a028425280851bca00d402391bd1ba6179c35e8dd505e6028c6ec82bf1bce376c8a791c30e5a1fe235ec0472876451a30dd1c30e5a491a2f3c0850cb237921c6c38d1b9d129604280ab24ae379211ac3d10f99025e04b8dd3010a3794051920b1bcd028e3279662812f158402382bd279634e4b544085af3e34d404b85610da2028c6e984a5271e02146e8802b1bba158c1eb8de7009e112422586dd1bbe378c3b388391bb2128cbb740a3812e159c6ee4097af3e34d404b80411ba6093c422979f1a6a025c0208dd3049e028c01f8dcb2f3e34d402386bd1015028e34a80410b161fdc01f83310b063774bcf8d35246a49c46f04097af3e34d400b8097049e09546e98dd11bb2080418c85e6812f08d42c580970b06025c11a8de70b16011c8de842b1bba4ccc0518de10882110cbd38ddf1bc65e7c69a839300921dc4373806707ae011c34a874d0c361b5402880b9026638e46e740a3802e02840518dd104021a549a24097af3e34d404b8dd3094a4e3c6e8808501463772042d79f1a6a141404246f9a216090a051d79f1a6a0f5c015842b1c0a013c6ef86dd088e1d9c6f1914b0e91025e11a8de72f3e34d402382b7012e02b40518ddd087a1afa04bc2b72f3e34d4055842b012e377435fc3d70d9d025ebcf8d3522aa025a11ad79f1a6a011c02282c11bc202b4050842b089237746ef91af0ede448435f86d11c0a00ac6e8938f046a374a368d79f1a6a093c12a8dd3271e374235fc047008a3784bcf8d350892377c6ee91af0ee21b9c3b791210896378c21583dd014208d46e9857d0c3614140268dcb02661af671c874e8c375e7c69a8017000600ac6e88201268a0c848c34235af3e08d469a45e7861a4d122edc28505c1161e1569158894310bc0d8813d079a1274250800f144d128609e83cd094115c60c38dcc894306c424e8842893f37746e982a90076028421592671bce11242258ddf1bc6019c1c983cd093e45648ab84990781127e0da8dcf2642126469a88390ede1dc489086e70e2d0cfe6f384491bbe112c6f183cd0726019c0fa803b014210ac1178201041237446ea82a7050a1d3442586fd22b2161c31f874522ae4c941e083c30bb6128424f84a30f72372c19f978a894b011c8de83c981a6373c06b83959bc20e366ec83170622372c1ca8dda86eb00ac0579115009e373c12880d31bad07f615486e10e5a1c32076c02b055a298ca17804f1ba61b740209167008e0ab4992942f1baa21246e9403183fa034469a80ed1bae3794222864d1bb200c41ba8dd30496373c49e83e1071a29ba1bac09d0aee18cc18b83751b9507f66f2864d07c20486222846e80631114023932101aa34d4018824b1ba60b2c9e5403181aa298c3268445006207f46ea86dd22ce05c46e982cb024107f69908d35002e011c49e8053009e04cc9a6802b0262374418d830f07c21574971923082e344d488d4031a64234d406a8445008e0b1cb9491df0062372c6ee934d093a014c8e388391bbe17ac7954121808e01042bb8849270a18bc6ea8dd10bae4c92076cde505824672042cddd1b9612749a68dcb14c6375c0508de1008e010c0518ddd07ae021c041808501da378c8e884430082374c3a085672f0e5e141e140eda69a372c02180a31bba0f5c043808301da025c8a580410ace374a076c76d2182047a051cd3514c6375c0438017008e0b0415e82bb1bce374c6ea8565049e44fc39987711bba0f5c9bd8943092a04cc098934c812f011c05780a11bc2298c6eb91291bce02b46ee844100920e4c6ef404987ae4c8a022c0d7225100666e78d350276021c0498095008a010400c8dd31bae01246ed85710e61012604380930082374c051842b27fe1d04a238de4808b011c02282c123a100660208018808b373c69a8dd7008a10ac02380ad0fba374c04b8ddb06ea373c1c58d35008a024c21580470a46148402484950d2e1374240933b1b9a396488587090e1e1c543ae817123f60cec6ea82810bd24f0c1868dd8812f373c69a87dd2f1101267618ddf086a3772022c2cb00331f746e94017804237740248dcd01e203cc00b842b087a10ec21a8de71bc6377c27784150bce19dc35e8ec2802f01246e680451b96005c06d8019008e025c6f1861b02421afc6f380ed089602b40fe8de12692478c0688dcf1bae34d409d86d083fb07f42528dce83fb1afc6f380971bc60f246e98ddd002e006499096e9079a34d46eb81fd0ede1dc489086e70e1907f66ee83c91ba60f3400c86bf1bce025c6f196e91bae1be49908d3510f615840228dcb002e00dc30d812103fa03b490b844b0092373401088390782377c00a84ef0ea6)))) (q (q (ReplayFast.packedGroup 6 0x2846eb80d91bb20c3418c97711ba25d9c6ee40a1809e5e7c69a80d3071900c600a8dcb1bb606f402780af2f3e34d401a803127fe3e0c127824b1ba237946eb80d71bc202143d391490dba000c02683d11bb902160328fa31ba900c61058015809e5e7c69a801501a6373c0a385051ba60284042804f002a034c6e780af2f3e34d401a8dd90626376c0d982b50f4e01940188dd48143013cbbc8014806314146e9979f1a6a00c41238dd1049e37947d18014806314146e980a10252021489a8759009e00540698dcf01ae3784057979f1a6a00d4018880d22361b846ea81fb067621d46ed81b3046e0ad48ad83770ac21e9c6f386a5250a10b42f58dde83f714146e98085226a446c6ea804f002a034c6e780d71bc202bcbcf8d3526ca37447c18fdb056e376c6f3894f0d861ff2042c04f2f3e34d400a80850792374a042c6dd009e00540698dcf01ae37840508495015e5e7c69a8031049e091c6f28dd11bb20f6c0a38fa31baa0abc6ee842f0dea0c4c8a74031809e00540698dcf01ae3784057979f1a6a0f6c0a38052802b37746eb85051ba60aa4bcf8d350496028424a80850dba1d9c89a86bd03f600c41198015078907ee0508495010a1b743b386bd1bae14146e982a92f3e34d412591351bc210bc1e0801504610216bcf8d351bae14146e980a1092a013c04c80170d2e07ec6f184a707aa0dd46e8808521764d120fdc2a92f3e34d4125804f087607ec0da8dcf26920f3411a870d000e49ac39941fb809e02bcbcf8d35006a023c0188de107a2485c000823481435dcc0508dd71bba005c023813110b204cc02780af013e5e7c69a8035045e092c15481fb0ad600c46f38de101b20f440f3815100a607f436e91352efa08c4291800d0d861a448ac8ddb273206e42b841fb8142375c154979f1a6a092c6ee8017008e04c442c804f015e56d436740a18a16013c6ee8017008e04c442c8133015e027c04e979f1a6a14146e982b51f06374405085610ad6159c6f38de50c9e5e0c2ae86c70b99028602780af2f3e34d415a8f831ba2034c6e781b301ae37841e8803506a637947d1861b1ba9025e25f84c91871013e0278ddc810b0c3c6ec404f802e011c0278093014207ec24a88590261013e0278dd3012e3784018808505525e7c69a824b14c6179a018c56b006107ee050803f044e10d40fd8dde844f025c6f08085009e374c154979f1a6a092c531808f068200c62b380311bcd07ee04b8de12f3e34d4023914d07aa025c6f08085009e374c154979f1a6a092c531942f1bce00c416385671baa44fc39991350ee21b741e280071029028604b8de1010a013c6e982a92f3e34d41258a63008e372c050856103f6379c01884450b160f5c35f843b1bc612741138ddb0d8642d4291940f2895089e12582370e5e44d486086dd27aa000c40a41fbaf3e34d4042804f1ba60aa41258a630e4d0286042804f1ba60aa4bcf8d350496298c0508de70ad610f444091448143025c6f08085009e374c154979f1a6a092c53180310ace0f5c8a88ddf0142375489f91350dba4d3402940a18ca249f204bc085009e374c154979f1a6a092c53180472282127c1e8842f1bce1b3c2b085671bca025c6ea82c7015a00fc6e580a1100e00d48ac88710e5a1832050c1bd03f6376a04bc04f1ba65e7c69a808504960aa42178a6307a21b3c2b38de50ac245046f3849f012e376c16680a103f649546e541fb837e378c32592268143013c6e981fb00ca10bcbcf8d35010a0aa41258a63006a448a04bc04f1ba607ec032842f2f3e34d404282a90496298c01a9123085e5e7c69a83d1010a013c6e982a90496298c00b8047037a372c1188733226a1b7440a8053000e04cc098849524d5013e0428a632f3e34d404b82a505960b0c1648de71baa376c0508de11bba0f44171804f044e3792076c025074a08a2050c097010a5e7c69a80ed0142095c13340a18596379c050863b04cf0f846f240a1854a0b2c6f382c31baa0b246ed82e1079602ac531979f1a6a028413386dd00a6376418b934c84cf0194531979f1a6a00d402391670eca1dcc3d38607038206e435283711bc6373429082671d86137400a90bf1bbd0286165916b1bcd013e03280350056094414281f9009e1b7437291670ea24c948bc80a105be0dac2ff87a681db025c1618dd50596379c0428a632f3e34d40768de504ae18ec1438dd10e960b862eb89cc850f03b46f28041002e08049ed8201010a5e7c69a8257012e0b0c6ea82cb1bce010400b8ddf0bb200941cd8ddd0bee0f5c54440ed9bba025c16182cb01da377c7958397084220941db40ed812e0b0c6ea82cb1bce176405580852f3e34d4143873f1ba21af40764287af3e34d412882278e7e374204bc041010a298cbcf8d35006a011c1138de1229a377c0338ddd012e10d41c9825704a200c46e88dd91bce4e141888317055a15846ed8dcb037a45648ab83d50785025e1138de10082011c04b91cf1bc5025ebcf8d3507aa10d403382271bc201040428a632f3e34d404b80311bce0ab43a686d510e2158401593851ba1025e042979f1a6a011c05684451bce158c1569151012e3762113c041010a5e7c69a8047044e379412b83dd015a37741718de7089611246f18ddf0e9a1d2425183291072000c3b886e70469089e042979f1a6a011c6ee842f067e) (q (ReplayFast.packedGroup 6 0x2024297480ba7220d2a404c6cb100f135c5ef452f976e14bc5e6880717be134c2648b8d07622ea2403cbdd17c21a244038b792c4611c62c585c70b72296c5c68bd505ba1154a81860108e2191a403cbdd17c2201c5ea95030c02200c36d88090b8e296ca9d8b8c901325cc4048b7909960d545d48b6308f24e82404c53d0a7e1a2444186a3281e132c5d49677249d201e34485390b725014a7582cb0f391fe6120879c8a5f2f7429785a514b514be5db8bdd0fba2f543fc8ba90a5e2e343d084d512e51e8687a94e68a5f2f841d68b9908a6201c3d087d70ffe14bc32486af07162de2403c69308f2220c3d694e709260e8c08485572cee203c59c8215271a1ff611f82128ff3131c5c684cb099225cc5ef87e3866e1dda3eecbe10b1a540c29993c70ffd1f6630094fb2a051f4ea7f834c8f9b1a4468e82fb06fa54023dcd3510d351e7622586308f371a4caa74783888a013a3bbc5c1215500be12281f7051e02d401791ba8ee714dc301856e8eb3234420494068eab085c10c8bce8bb70b5c2ed47538c3a4a4a3a7c5410a8a0a023a6c5fd19924efa3a5c5f50bde1d2616386328e8b180417847418a72572239ac27704251cce197833105921be2398d3090f550e6e23c83b7073612c418793c48e5f1cbc3a08745096e1cc43998b0d0b8e2cc2399c73121e21ccc2e395f28e631b1c25b84cb0e921a8439987310e691cce265894d15e617043998afe8e63162c1ae8acf15c6252c2e08adb0d021804a7d873129211d26aa08ad48e8b1d04397858b1616171c2e08b23147e2c943a286c716591d16340860129f64b44a818b1f09fa14043448b21090212aa3a0c74109922bdc264931e8e832b841ae89dc8e6f443c59c88548e6b0d7451b47338b1618dc57985c715fa28e419b86c7160e1a0430094fb16061cc6a81836909fa5b5a397c4c728bd1c9e2988661274617c238fd18d04591c768f985f48d631f6c35847198d6211c49d44717859a1b0c0ea8387034e05f492c470f885e1f8a386c14110d91bfe17f82fd27551bbe37789e106aa277a377c35f23a51b5e22392aa8dab53341dc46d1813a5632367c01f004628c41dc46c192621b0407d80ff12e11b064d380f9174d1afe2fe965a8d7b171496246678b8a157a32dc2932311193e06693bc8c3709ccba994272a9918468ea95a50695183607281888c1303940e181888c0f031c03d46059902325466045ff8bea0a8422493ea8bcf179c2c685971509179e54385a31561002e00592090bce169c2cd8d148bcf4824690854d2412560a2edc5a50c02400441e45cd84e60a822c3c4530c810e7e1cf84128af31eb43aa86670aa115c6b9593fb1df1142e34586a28a0b182c0f944a58c2248da251c7372739127e2a1857e87e30c3411f8a3526890f26010810c878b0f1407d80fd13f90f1651480f917550dde26b8376877f11042118410872b13244dd438d888e4d9a1bbc4c1099633421bac353135612dc4da4371839e062a1b5c2fb26710d4e2649468868319b433a832e867f533c2f842f18b1a14cc3ec42e387da585c9cb42e180825dc2143d41f22c10a16364881884cf0bec105423788ee1b02119c277275508c6ba0829d0bf24ea2113c8190d99082e96995951f7a35820fec1d50a4507ee13985f48143100c2fa4099813203549ed8428812b19cc335832c810b1a149ac404f859a4932025c03d2ced011e212959e806302fc2c340199d4206446f54017886202dc20c84df02de1c7438c87770dde0fc4003806c802b0b0432a82f08017438c9b0915d195900163158633089217d2001c005002e374cbd1804f01ae378400b8dd3006200546e5979f1a6a00646e7813b0006025404880af2302012c36e800b2541005e00a8dcb2f3e34d400c8dcf0276013c05780471ba200ac00182b51bb60abc6ea8031002e468c6e681ab26dd011e00182b51bb60aa46eb82af1baa0adc6f3804f0132463c6f08031002a372cbcf8d350032373c09d80af26ca0a4c1a382ed1b9a193c6f283dd00a6449c8c240318006013c04f809d2f3e34d40188dd305520adc1578741048e375c6f38dd51bca3744327829305d900c600c8dcf00065e7c69a80472e36376c1559693072a375a00cc04f01a600166eb80030556376c15497888007000c6ee80151b96013cbcf842f087a10ec6f093491bce00646f140038006374cb8d803080070054bcf8d35269a02146eb8003006200546e5804f013a5e7c69a8047014200140db81bf036237346f18dcf269207ec36e91351bba45046f386c3070e446c3c141fb809e00546e581b11b9e4d24057979f243234d2002c0851bae000c00a8dcb009e02bcbcf8d35006a1e9c8ac913b24ee1b74396800500a608cc1df8ddc814300546e5804f015e5e7c69a80890e61021600180151b96013c057979f1a6a034c6e781b10e61000e00a8dcb009e02bc04f809d2f3e34d401a824b0e82091c6eb8de51ba2035c0698de11b9e04ec0d880850f4e1b7405080032291028602780af2f3e4aa469a40319bb600c46e980a1002e01946ea820900ce377c9ee804e814300546e581bd009e02bcbcf8d35006a1e9c8ac871f0e16028400a8dcb037a013c057979f1a6a00d400b80471bc24d2406b8dcf1bae46141c592911b9a5dfc56940a1802a372c0de979f1a6a00d402780af0f4e1b7404c8017089e) (ReplayFast.packedGroup 6 0x41749ed8a5b1a4234d48d88825286a090a08ec3cb040200f46488d5d2722090cb3594cf013a02ac899813304520e941d788252756103c06d811d20b2403c7f490450866030c6f0c1bd1c1d047608e842f006e1c443858771093a20e47f69015208e030cbd04c91879615846f38c910e221dc46f04c919baa15ec6488dd7040200f47238e59240204cc1148e5f093a5d2a72fce051cbd396673580dd0272047624e811c9c8f12749f04de79baa3244100803d1eda03348518de704513916224840d14b60102702c3a5275603ccadb4de78d2a045c52d832f216a149c82a4de5893a0bba6f0c42f1bc13246296908f0796414424e8dd71d365c943888771107241740ec8117007a377c86a913323f20274722938525321a541418c9127f63ce26efc20127b60bfc1cb822902c2156c1d783191a4234d433b88250912567a6ebd08f1bbe375c6f28159206d379607482ff040244cc04e8ddb2709375e2968dd69bc70ebc1144de1893a0f1a6efc201007a03b26eec0e91bb74cac1144dd98296038c02b81309baf467c6eb81591eb9375e8cf8f6d211e3ddc2178201007a435489991f91ea202740578e0d270a018407680db05fe038c07280e91d6a3c0c31a849d036e3df4156915e9bab46c48ed4dd3893a0ca25f0d4f301562f82586cb0d0e95374624890b29b9f19f49a94d8b83f6112445e4d0585a2362a675d0731a0a12dc6754dcd8a9209c42f8411b827e469c08d4dcb9b9606dc0d881bd1df5372e6e581af03723ab26e5cea31d3d3586139829e9a87171c4904041808200941218489265534d622494cf27d2122431a489988922262690d3910d2a2ce49fd9473082647c40c28d11891203d266bc09b015211ba5dbc53304362eda668c50109fe324a664c01d2591330601e9738992f04140d14c95838e07ba327c3c5126603fc4ba45f782d2193c01e80cd0bee3254339866b038e325c0ad91a8992f071c01e80cd015a0b248b68330992b05a401e80cd0c9e17dc02785f099233fbc72282892031323659c96da990312747e045f7881213dc27c90b50ce217da327c0cd007a193c20484f709f242d433885ee983f4cac1214c1b85da3fe2605c065054e45625f0c0d708dd268624a899909822682594c72f16512f7e42091c110712f762e28b0a97ab09cc4124bcd933226d426a8c909793126424d8edc978709c41094bb78b26154a5d4c2ff23b12e66138854904252e3696283af0ba52e1634085010d5d2e0e5c18965098e25a25c1c4d509962e0a5bcc4530c912da6066805a96cf2ce4012854927892d8e2dd941496a711242064ae396ce2b8c5054b2d827a350a516d0a902bd280666b80ff179126b61219391057a0a6a07cca01135a28b407c8bae964b29445d58b2394422e9a590c12d01e92c0e34b8b02963f2c7c2d485b3183d2c7eaeb8a78961b18849494b0bada24eaa581c4b106820b243cf495196722542571c0ff181128365b48a0d01fe302a4a8c697226e25424d7c0b11cc51ca620c842d0e5126ae4d589af01f603e45d649ab935624d407f897695a703d44074ab1a0ee4db2544ce6b2e0a3ad2531ca631e9e18ec7bc4a638c7e18e47a947338ce61cca52dc2ff275528fe18784b0946f30fc3018c4085630ad41588fb2946b26440ef89329453319c1ae8bce941319bc33a914293f751c41ab836514112786339866f0cea4e34a3997210b01277e1ae8470939b306c1ae8b849377538468849a7820e00923c1c0d50f051dce340877292ff0aa4998470d835e1c321a9c4d706a512862df96d481830304250497387fe543a4a1c0bb2e2d24f60e481f09263007cad149158ce25ac2378c1b90de1236e1259374908310d4420464f807a193a468c2952b85127e349849e91130a0c5a9488381ae0052115c207045521ee05895ba90eb009cb91486d857e4fda432c693122921662208888904f1124413483582722192303c18f106906860d086068c13066c304485580c250aa425c1cb2231212601e9100908b111cb5e483d85fe440a40dc44b103520be05f9290902b0adcb77480d85fa4f5a404c5d7105d169e2d394e4900f13c472347e3991a140c64b47dd818e236a3d4c1b72e1d1e8e144971088d7110423547a189de42e23cfc66d25491a9e30a940c8c8b0424407452f8e3e0a8a238c47117be14bc2648ba88a5f14bc5db86450f4225ca322c471100d14be40a84718d9614bc4b983370a5e25cc5ee880d17861f8c5db868916f21b1c3518be10a0211c45e687dd17aa17045c684c7101114be5ee86c709aa2e343f18bb709962ea41d68b9908a611e45bc81e1101a2f0c5f08501214e1e8c3cf87a914b61b6c83b876305ba540c1c7864517aa1a9c297952c901b1f8c5db8689110612043638be1101a1b2c5ee883d12e6132c5d483ad25e62e641d88453179a1d145ea85c109621a8c071830f2d8d20f63f18bb7101a1b2c5ee86c70d122de419b86a30eee171c5ea8bcd0fba13f441e480d8fc62edc5c684d5098e20244b947e3896e2ea43f184c1101a25ca3f1c4c112e612dc5d484bd171a2f0c4228b990d8e1b2c5f08b7917ba114c3f187ff100a1e4c3d2917f214e05a40ec81df21f227ea422c4b7175212f41d68b8c907b539c1aa935716c520ae02a807101b1205625f8bde8fc72f84b0e87e317a92036b6294e690132ea487a94768a5f))) (q (ReplayFast.packedGroup 6 0x40d43f28f2287e71a5430593ed0c3602b4b44857d07e616d41b284bb177118667478e95086a196a2dacc4306ba2eaa2bec5af0afa0d5c52884bb14a515f653384bb14c90966120869504b24fb405696892a39096610090c306224094816849d19e505ae1f2888f23b60ec401e8201023a01540f186951baa0e949d58b39044a036c12083af1c8a15ec2b0816b2146467c702832f01ea42d402784850c4e1a9c30f81d7053e5c8419d82590c7e33aa12ccecb1fea3c5c7fb87e51ff5075e8fb886c82d7080401e83e500aa078c34a8dd523b60e949d58b39044a09042bd8e0502d618dcb378cc10082058495883110afa0a7a0b5c03d0402476c1d28b392756078c0b58ddd02c105ae100803d07ca04748ed93ab192e223c1d8805503c637541d28b39044a036c120854d0bf2158409983cb042a08bc0218159062203d4688834d090a186414f82d12562185430991bd03ae13f40b58259140a281c25d8a0a84b30d5c1aa89ec82d7372c6fd8df9085e196c726816b0b6a0db44f288fb10021ce41ab8259149916d657188fb0ffe20043c9873904b216d45348a67072641b20b5ce4d02d6283232dcde5023105ae7268a0102d637a230cc6950afb4fd430e93ed015a146c0eb43f3943a0d744fe40b583c6423c05a8e52871710bc219842d20990bbe1778a62823f0f9408f96d285df18fc31c8ed1018240420f1c201007a08a409193aa816b08041f280f7023e02d4177857d0266423c6f18ea51d9a3b7c6e58eb107e6037c0c7838b017e5b3c14b81e31d8e1c8438a92408afb423c8b690a31dad0bbe84783231bad02d61f280f7023e423c1e58201007a033c86a938f057a196c896857d0ac208a48d8828314b60e941d793ab1c8a0d4406d81231dd23a947728ec71be210d40c997970ed21c543759241252e3b7c75881c70c3245ea043c2ef007a080408f8de3211e0f2c06e8087057a08a48d88a5b074a391419790a31b963da46e98f70810f0a9c2b0811f211e0f2c01e86f1214638a41008133010e12748124087816a021c0c98f22816b1ea45158f26810f00b438487110dd61dc4112828300d6021c05a83c720151bc60998eff1ed23d847058f4f093a02d4155883f086a377c7b842ef807a080408f82a71bc604cc2b0908f079607646e58c91034637fc6ed86f11bce0bbc0f18d310fce4a3c4e98e31200a1c2416a96269bcf03741e58201057a44b41148283074a46c494c8e451c6a374c71e4ddba11e047c6ff81d9007a0fcc7528ee51be23b7c32d80df007602cc6ef8ec7225e10d47744c91823e07641008de3034a3f32177c087017e402c24e82ef2e491f9e06e908f023e07646e5856107960e2c698900b192234d419490128de31c8c38587e6854f047c84783cb007a480486a913323f21a5405781a3054e0c641f98ddb1b961bc43f381351bfe1c2c39181e307e224b4698cd31093a0e2c80543f18d2a4e7ca0783f106811bc66e580dd1dfe3da47a78e0b1ec2064c09c849d0de24cd449683291e920cec9cf84811ee24feca904ddb8796047c153908f240243548fc831907e603740d18695007a0c4418e90ab2ee203d4338847f090a15fc69a8ddb1dfe3da47b881b71ba5376e09a8dff06a624d21f9c2011d4a3b346f88eb1035e050c1f9838b1dbe375e1888ed686331a54100803d06425dc40778dda854f48048fc81a3211e080401e8e5d1cd2000c0c882a71ca60c5c74142a7835e3a3c08b80e1093a04f4194892d1d2a4e7c24293da823f0f2c847811d06320a9c7298e8f093a047c100803d0452156c702411f8402090cb3594cf013a3a2474e9133037a158c21e813305de047a18cc201007a08a42ad83a5275603cc18c9133013a56dc9c24319840200f411493ab01e203cc2ad82a7211e0f2c0998319214638149c88243299e02ac7078ed7204a1274ba587110ee220e48164d319dbe1274820431982c20c6433b4ce7840208a40b0855b14b64eac18c966499233b34805901b2e4a1274648475f98ce3d0463d40319dca3b1c7668edf1de200ec9918065036610f48ab8030854f080401e8ce6823b423c08e82a70ebe3bba673c0eb01d91d7e8478317206d15f614c912c87e7063c01691f507e50a9e100822919ce0b2c10094cf0af615842be8e0d1c420f2c6eb811d1bce10bc01e83a5075e0a9c52d93ab2cde010470297991caa3bac7678ea72f2e030c3b486eb0ebe37cc14b96ce8ebf00b40c99346854f0e946738201299e15ec7068e21023a379c01e8a5b27561d7c9d583a5299e15ec2b082cb085e00ec1e58eeb1d9e3b24b3780411c0a019cbcb80c3054e3a9c8ab9159035a3bcc0dc844b0a4a1b0c7714ce79c1a388408e908f040200f432f8dd52722090c04e91330452223c2ad83b1104a4eacb3781231dd63b3c77a8ec90bb218f46988d010976339a710cd351c41383e1cb8e0e9c430e5c1008dd52722090c05582291c1f0ebc412840e9a6b0e5c01e820127b62ce469a83af23b53836100803d271e0af41148dd5074a0ebc722811d0a5a375c1008229225a0a0c9c78dd50af60a6415e8e0d0c6e47f2706c3cb007a38348b68e551be63bac702802d1d4e064c7104e0d879639ac7068f731c0a00b4b8e8e209bcf3b9c18b9028992310f4177411d9bae423c1e58201007a047474d905102721274ba582290e220e941d787711072) (q (ReplayFast.packedGroup 6 0x283c1b38af2940f2804502ca0f06ca2daa500c35d06c227ba4fec6650a9d27ee2a096e493cb01dc15047b18db61ec432149338b52163c543492b87da4eca47dc01f2c5523b6476835906aa2bca476cae706be2fa2463c01b1d5e061420183470e39230e139948303f522c62f68350903b2074aca48ad8cea5652436c44b23d9210e00d803111da0092417c7e50ced201e0fa93368fcf24043f2c01b23e51e3630e81f28e7f26845e6473984de01dc1cc801b290a00941a396368e53006ca1492d304de00c2390d6c903551c5600d8d6104e607ec2f986732aaa0112388c01b00ee0a8401f82e705d24c5c0d4948f08b659f41fe844707f61c4400e8aca8e23007c13796c88e13034ca4346f1847e4d2a374c0d723791a3e07181308d0b2c74098465b9b2236141228d9e8c730cd433a84b08c4f0da43c64619885e0f0217ac59505e9021626e840c8037186400d808485eb19f4313401b85ea006a313c5fb0f71021e0438ee0807f01dc151401b8d0a00fc00d94210965020e041804c8a4b14947cb461986ba02122becf971f0214962b58fa089d717ec320408589d6230c04284bf1161021627588c3010a231c3478ec5099222b2275c0850d8e231a24dc8f50ce24b5a1f9c5330b1a153a042c6a507e6021445843f3892a1a9400d43f185f64b721c5c47b20e90dde33b83492e190dd61ba83771a2e16ac65143778b3e164c64e4375951a2adc2c88abe865317bc2fa82c72e190c669c8939885df59cc2489100854f14fc100855e831f063c0c981911cd1063e001818f1c15075e52084c3147504769e98017054500f601e8a8b22ee326c2d98ab4807b00f46569719158900f68ba91770b4a2a3200bc03d0402005c02d805d013a4e1434a81d70af615dc5b48259023a08a415391a50cee33048388161066e2c6a153c30d167242ac1d58b1a84b30c8409480412f31078e612835d171d075e00b805b013a4e1439f8dd4801f289c0078842837f01840338dfc82d713ac2239696823f2d3c16a8c7c823b1a5c258940f0cea045e75b96dc81db0ddc1ba40878936127482140418cee00c62448030806f4e7c24195188063121c01240198ce22b4a00bc201007a00c4899809d270a1a540439771023e00dc0189133013a4e1434a83e5007a0804043977101b646948fc9201054e0c6407691db065e156c8d88e05008259bc69a8e171d563a8476a8deb1db200640d7801681db0f940189133013a4e1418c82a7006e1a5401e8201010e5dc404f809b2402423c18883f101da375431a84890d6e1492076c52d1d6500de0189133013a4e14100811d07ca00c4899809d270a00f410080870d2a075c15381172ee2036c900857f0cee59bc69a847f01e6122401b832f1c2e06fc0b580ec837f045c0d89733037e3c02076c3e5215647e40d18561079603b41bb892a81db09646fd403787ca00c4899809d007a080404393850d2a5dc401b857f2cde19dc0798489211e4354899809d270a0c4490091f90402078c9fa80ec84b3096417741e38c3a320c7b141d7a26602749c28695040200f4bb8811face6047629c8228806f00f41008031010e44cc04e93850d2a5dc401b96730a72476a01bc03d04020f9408e80312266027404f93850d2a021c1b491a5023e078cbb880db022e0fc40de8561015e47e486a920107960a9c0eb80370ce203cc244857f03464fd4305861d19060ca46fd838b027224cc4ab863f20190e2e0018e5b1d1a005c7484329837a09640de82ef8cb6127409e82ee806f1584adb932b0e9e475c19d8283006e14b40de849d04b20bbe1948e6684b304e432d4037806e09647038e1f1c66019c4174259837a00dc12c8f4d1cca3d9c155802d0e5109660308037105e4a6473e41e3a7f63ce4861880722865d5c20a41d787ca00c4899809d270a0a9c08f8695007a080404391a52ee247e49008433085e05ac69a8d211ede38ec3748e9282d710b4217852d1ecd047e01890d523f203b614f912c810f0bfc076403187ca04748478201007a04cc0f180871aba4e44121966b299e197c44780ab1a56383c2ad83a5075e0ec49d5966f1672036c01890a3233e0cbc08f96d307161f740b586390c7e388c7ee8ed1201202dc6f0416b8cbe33aa05ad66b27224c62018c201007a0f9408e8087111e423ca678d5d0cbe34ac9d580db0ab659ac12180ab2cde4e441d88e0f054a078c1e580b51b9605ac6758a6303ae09641c98dd30061096682f863b2025075e805863b20a505aeae083e5211e197c177816b020a27ea0b5d08f05de57041f2865f034a27ea05ac0e519cd021e0f1805507ca080401e91db074a0ebc9d58b39044a021c14b8fcd020a02d43ee8ce6816b041401e8dd504821a5405a832f2146069205ac31102c2013c0e38627247d021e100803d07ca476c9d580db1baa09041d283af1c8a2ce42bd86950ac2078c099908f079605ac0eb90a302b20c4470280f5016a372c24280870c31075e12c816b040200f41f291db2756036c6ea8241074a0ebc7228b390af61a542b081e300aa423c19790b51c0a330405a8161009e189c30f81d72026402c94d901684b305ac100803d211e0f9408e80550d2a37548ed83a527562ce41128241075e39141d8857b111e0b4414f8e052cde330402080b501b609042b0820104b20fcc8619721062242d419d9025205a) (ReplayFast.packedGroup 6 0x29e21adc6ef17120d6c1b38ae492674e449c2829c905725142ce89bc8ebf0d0437c45a78b4e24cc2d38c991509084610885f28c6b536c0b2461395ba29522bdc09b013e1482250c09b18f10e7e3468720865f276c1b28a60820f11ec33b401989421d7c34c8613065e18d400c81d51cba0e7a00cc635149e1284197839f003208fc2bd8323062220ac0e383a3134e058200cc0190ebe293c250832f0c6a0e7c30b86150b160fa445387f7101e01540918107163e02b2415c0190ebe293c19784a10c6a0e7c30a860b0c2e1b2434a838705f620ac664867720ea27ac52d4deb82be0c4c0b349eb93d60d4200cc75f149e12841978635073e185c30a84650f06495400c8311211e059200cc6350ebe293c250832f073e185c71181cd0c2a119492a858b114e1fdc4078107003118d652784a1065e162c31a8deb024e5bdc1d1823f0af637fa6f5c75f149e0cbc31a86510c2a185c2c58deb015927ae13795bc8c6b0cbc250839f8d2a162c705857e865f1284197839f13d608fc18e8a5b0c6927ae3af84a10d32184c1cf83390b16229c9a1867103a204c40718492873f12841cf823f14b6293c250832f073e15ec1d18ce6873f1a6419c86950b1637ea197c69906721d7c52784a10c261a542c5832f073e391c2c1439f8d2a162c22e84651ca61b2429181d32ab615fa197ca4f0ebe1a6419c84a10c261a542c586c913d602ac054845d27da3934999801d070e0cbc8e68f89075a0e7a4f5c75f149e1a542c58e631c8e397c3af8a4f09421a542c584651c6615fc70689ea9cc7162c2c14e5f8d321d7c250861306721a542c593330afe0cbc8e68a0d13d619148ee4dff94b6339a6feca5b0ced184eb9884792a5a37fc30b86131bf937fe23c939f0b1637fc2c14e5d8c2618542914e2388ba119405649eb93d6388a1cfc6151c9a0e7c2bf482b90561a32726c615089920ae64b80ad0ed620aa250c4a11c9a39720a9c32d02a60cd272ec4c91cb616a458b4e5b897e2a5272cce712bbd39362c58e45825237cea0788a7047e00da250ca4f0d2a1d7c2c58df30d3203b472684a10cea0c849cf44a19c9a128434a858b1c8a15fc72c86950d320ce41979259090218d272cc4a70c693916726875f1cb2162c7228a4e9cb3293c726824109421a543af869908ca02b409781d52eb53936250875f0d32393472c86c903f93966364852303a65772729c1fd03aa0e0c0564e4d8b161a5434c88a70fee5624096880e9be7117430a8df31c8f15fc722c57b07d2435432f4e3386f238ca250c4a106a538ee1bd834c97ef2fdc2384e3386f602b2250c75f149e38cca8984a09c671a547198e3b1c7b19d419084b49c7738cc11f8e3b0af6045a71dce3304821d7c52794c10d2a162cab5867121624bac05684650cbe5e6c8df876b022238d60d595bc9c67162ca8988a69c47280c7114e3194c20d745414e23949a16a45ba4e2194b6124c1d389a69c1715147054e1f8a36148c70bc1cf09f1383633886450925382e33885431c0f269c2494a0d85f628325c4c3610ddd2c7e0e68018949f2c7c2698a4f0b522e226fec4791c0a0ce46fe4e058af64e7c0978321278645a26fec58b1bfa075492c838725e65644ae58645025a04326ffc23f0b16127c0968024963f0d7458f4dfd8d2a37ee3fb832c9bf3134426689649be718542c14df1897e135c4db4de583aa02b2514c3a300491d7e51485a10d3237943af4deb80aa0fa23e9c7d3066937a61d189a69bcf0bfcb6c4a0d941a0d326f2c35d2629378e17d8d1d06fa473419a4de1847e229a514ca290b5e1a6498a835d14f1377e1b0836516e9377641e96949bb72ce433b4a3386c228ca690c4831a41375e4c094089bab01dc0d34b91972201dc6aa4dd38c3e18840564b1186c62c4264cc59d1931281652d8492930326045028981140135be04e909c9ab7027c05481e88a2f145c0564d55a5e6124c23f8720994f3554653813f1d51329e6aa8d6e984f3b2c75c82511ab51c8639081a8947728ec5274b91a782124a4c0c6c7130128ae65392a2930328ac4c090f50fd228ac4c090f52d1a0d74af349819722309c26b898097230d745c884d712c928ee10e8a3a9b970a74150825981920bca00dc01b04b10bbe00d82ee9abb006c9f84d358036523a020c01b008100c600d80308033006c00c41178036045a01bc01b006d2d9e00d8b669a63006c88049a78036269a5eec01b17b9323600d8c8c92a3006c4a84b0b80362c2a39bc01b0e6d191600d86448eb3006c3ac478380361e0a38ec01b0e3908ce00d82328dff006c37f438d80360e32367c01b0d9d203e00d880e9a43006c74b44a58036129268bc01b2299344600d9344808b006c022404f8036013a679c01b2eb133ae00d975699cf006cadb4cc180365d52656c01b25951fc600d87f09947006ca6448d58036235264ec01b2909326e00d90fa992f006ca294c9180365aea641c01b2ced2ce600d8b3898fb006ca6a4bcd803642da59bc01b166d179600d85e49463006c5184b8f8036528a5a7c01b29112c7600d93da95cf006c9d54ae380364ef2569c01b228d2b1600d9368956f006c99f4a8d80364daa3b5c01b0ed52a2e00d92ae950f006c94e4a69803642d2056c01b0159009600d802494b7006c8384a2b8d8e5a12513c17d1a3928368e6832e94171f9445e49e393c6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ede3db869a9e0711ec7818fa3872e13e24b9c2fb12e62ce27c3d32d101e339a7bcc67f0cf656ca7b9c17b00493dbe70695ca9deb135c77a4f6382fa24024fec7ed060f1eb44fe83069ec313245ac4e5783ce395a7a9c7ad277d2fae1ab8bea9e9f4b9c5b94f4d8ed65cf40564f4997ba0a12659c4bf19653d0604e90c29e734f4c93f82a29e2f320c2e996d0934f1324a5a460d821618344d34a1186ca2842306c30104de0d44aaa860c9e0711ecabe8f889dcf3ba47734f0186c62dc277dcb7106c62be277ac4c9130924b625f892c9de713244b44ef1803241fa777c3af05093bae29c975c9dd30d7c1ae894a9dcf25341b189629dcb0b5459a4ee385ae2be2770d3171dbf00fc38489e49dbb0a84a9a82a29d8b0d747624c0388a6300a76ad0b900393b46a5e947a93970d844e54ecf87620a12766c24b1e953b2658e967c9d8f0d74a3e4ec586c2249a75cc3652ad926a6a1f976504322b32327cc2b07da30ea1e2c64f078a26a228cc45509d5145e28c85169d6f52e45ba4eb38da60882368c6d115153ab65b8836514253aae52d826f27f128760f08a1c925f24bc0ef947e9c7b2b64ade4ccb87ce332a2d3c66f1c790dd62d383748fb31a043ec47a381621e8a387c0b90e1d3aa62dd961a96cb16ec5b24e4d89223932378c5450de137461cc8dd09d4f0afc84b493d81aa24f2498c021126106fe03181be805f0aa401745ff8bfe17c204cc07301313a962d294fa8eb312043ac47d98b4a1f62577c0bf2ef50cf62ce833c933f2bbc4cf4a1786aa2582497ca1703c224ba751d47513da07744b14aef89a62bba512c4c9097e2892750c677234a12441da437f87020dfc0564e9fab02577a4f5c9eb2ba243b274ecad306953a5e8798e0d2d613a564c8835d12e93a4e5d9835d18952fe6aac8ba496f73a4c5fc8b7a9d270d549e84bf393160d744b74a3394662fcc748c35716e90d6634683589d1b246c95d89129ccf399c6284e8989922eaa73ec5fd1a3139c6a8f83652aed377e0b380e302c927de6ef89f7142d399e1ae8bb89ccb11143184de986ba29ea693cde909253396100829c96ef57d4aab4b6196c22dda5fac35717e92e262648b889997005c2c141838306332c27b86751f79332e0c184f896bf007427b4b1789922c5a578c4c919c928e62648ba6939328e44e4836313952b66346881e94df4594578488983aa0744259435994de2d7c1ac8ad8903f39c4444881f15991e6e27e879a984b1a4ca07858496cb1a4ca024b51a34a0eea4f1c68d13c52b9614c8ae495db2d446d583d720491ab633d86ac939f0d944e74a3986ce0d8451c4a6f86ae0d8c5764a4b81c65db22d9c3ab19050dae1b583348b5b209491686230819006e9c88cca8033006c00c8e6506fa292a00cc0191cca16ca00cc0190a7216b41d28ce7167239942c58c25161603cc1a68a4b94de349c1aa8a4b0b5e2d92693ca4d0b5e2dea537c35d2ce1296664b81aa8b5b3994ad3835d0b5916ce6938a588b5b16cc2d68a6e94b3558452c4d2786ba349c2d7859d18dd3996364801a98f3121458f4a7f875631e22d9ca6f0b6629fa731c03109e5397e17d94ee9cbb132426b89a890cb14e434a858b10c9381e52d8e069cb714e41d58ce69cb3584cb3782e09ca71214b704c25984a00642c5869519b333641124e4d81d20442723d65d14b9296652c859514b9349e53f859514f5332e665824297af349c5eb4e05813a02ac2364dfb8992396a612c0190a72162c2af4a6f94de16bc6124c798a7237fa54ac2410c61006e00d953c82435b9c090494181ca0d32353cb1f02190cfe9c8833e8037006c00c83b11282006c00c83b118f21a9c54a4c798032006c34b81291bf6006400d83af0dfe381472386a718f21a3472c8e712b25391e34b858b0a7659bc585867715d246247c384490be13816353801900360ec454a858b075e0ec470296e30abd250635389409c0b55e45734941872a167426484d712812a5626484bf152937ee4718bdc99eb2dc41aa8b5a99970af414e4a959996167454a4c99824e0dec1954a57824e0caa353c6a70032006caba83b10dfe1a6452b80ec8d4f006c00c858b0a72185c34a957519321a9c63c8c9719a62b9c66cc2a72809301625f8c0499a7041494f46178d2a185c120858099935acc5b84c798036132463c4c99802e501263cc019076251ea5c4c4bf19a52c7e34b96e08b37582c00e401b80361a642cd801895cb466432f4a31875228c24ebc16316d205824a3c2a70669166e40c8a070b66166c4a389d6893f118c22d80ac8037127c34c8019103255d457289990a721a542c588650a721a542c59609076a4b94a028017265642a400d830d02c52b9624f869900320ecc58d4a61813e02a40f7449f803214e42c58a61093e0eac23c8ce694c355d41d48b3914af14e434a858b265659bc527c2e1122921961d58585047e37fa24fc695076a4b94432849f1c0a12aa519c35506ba2d7a4f5c35d21d901fe03f80d890570e5c4d3480b8746320a377c03109f5163e17d880a8033006441580190b1e27ac2ce86ef097e33d2377c6ef0032163c4f5859d0d3243d466c480b9016584a377c0190b1e1bbc4f5859d146527ae00c858f14ae1bba2c7c0190b1e16a44edca7b06ba29624a3c36114f520ae415858f0b52135c4a3482b89ae20aa377cc630b3a) (ReplayFast.packedGroup 6 0x51ec23c9751180a545468e92330f9a53fc9cf4c05a9ce0064b614c03930230a25ffc54119cd2fde35f95492c1d2f0e05382c51ec92b2e2648bae947317e482849e79bf256c239ac5490e691ff62a287fc8803151c2004941860625024d9c6911bc5099e513826680970e8c0254959819233ca411d3bf104634a2492c1fb1b1610323f4c21b2dd91d4e25f84d713651af67de85228b5f16bc2d095a88b5f29142d78b42891f086c56f42f98432086c4ac4241924a0d9c4f3417388120072051c17316c614e434c80a307562ce435e94190fd1028e0b98539091e55d45b1855f05f21af40518b6325ee1d4a051d6090d2a3b7487d9041053a01c417980a30482162235ec1732aea54f217cc17316c60be2333c37d1419123e71e848f02e614e453f82fd047e1cd440f448f82e62d8c0b9881f05f31a5465b4227963a398a0b9c2270762089c1d286bd02e63c5c5e18b390d3241c4333869105f203b472e839506720cc40968ae7195a084c12f8dcf17ed0be6333869117fe3c5c0b99071044e0e9435e8bc316720be400f8aca85f3199c3488bff1e2e05cc8388227074a1af45e18b3900322b9c65696d1042609a4880867707c211cc60281292a2e592c28b8c9700e203640af82d101ee2dec17c869b0cfa2fd451c42f98fda1fcc3c586db091e1924601845305f12f0e11383a50d7a05cc78b853b167241c45e1811718092b2e091833507065a6c150829d00e20bca35ecbff1e2e089c333837d217232a2333c6990d9a05ce5ff8f17044e1a64333957917ba19c4339866b208605cc65c80ec82e71af456586c90cce19ac339867117ba17140918af502e6067400d8cd3066a0f8c35c917d0cbd410e0bc8af52dc203b278bc227076238f478b822717fe414c821881f06fa438a829d23320a5301604b835518093c5e34c86cd044e1af471e422797fe1a6411390971e2e43c4113c6c9044d425e71e82270d32425c96242278d32089c5ff4f1787563c5a838d071003543c634c90f0996f0bec9314b6d86aa2db2485c5f912152ffe8868bff2baa0d944964bffa9022ffc3488cb722361f361be82fb0d221f3288dc2fb2a0e32b408347cd8fa63e543e6510d996e5cc435347e98fd20d745114bffaa2a2ffc00c910c997304b419c873297ff14ec65b83ab16724f141d886992b7a5d443f484bf06aa134c5ff43198d220df418c8ca8996f1324a3d42f9997232dc17c8b94a21b44348b951198ff6545288bd17b0539163e1be858ea21b1fb43f587c320ee539ca8a94811cbe39c2829c09706be5262362c5ef02d61b126c1c0ab221934f669e90531b050dae425836a8e6719c4399510386ce5262880c3e50abd2c7e23c8b1f1fb70eac7ed4c93897e134c64950fb8d2a58241da83992ad243e6a3997210b11421e1378dfe8ffb0bf43fe427f84fe421c3ad46a788f21a9c97150f18ba65a1a876d6612eda0caa875c129281d438e13b90b4a1a708ec66850d18d2e581c97450bf944643d4af850b984de42d285bc25f1b9d42d61d28c9ca167114c54850b184ee320a421d667108525f61ab897c9bbf059c6ef8112a13b033c1514a2389a6579a228c4511445425e36485d28bff09cc2ff5085880623d40508271004a00c427c92d701e24872839d3d324fe0a6a838d3910476372a7cad3912c3d36966d28f94a0db026cb215069a9e613c4b3e506784e217fa830ccad008125764ae8676a0bf467c1f4495d8426296a4a9c95312b90b3e1c182cea0bb47e486a829ea0b33814a7950539a7a363c1228d9ca0a315042c44c5f986a31dc1f68c5e981f42ec9374c098b7e197a312cc09096e303a311c6250c4602b2757c5fb07da1772496c4d7125937ee2018eaf09ee19c435b88f492fb135c25f897c92a7135c25f8952953f37ec55384b7153d32fe25b8cbea09b1204aa550438b5a0e5c916501ba822506a7f4c66b0d6617ba28ac51511c908d601582349ecb12942f84e8baa0a2c3c27a471d804a102c38e48ef886e23bc6f64c05899230124c9c1e113252c16adc86032df61ffa50fd01b143e2c126a8c7e5020d287e80d90429327264c0ee8a1e84f7029c13d9554926b0ff422641df83be24d2544ca891fd235426dacdb51eca0504745504794c23282822c03109e9338e0e391a899c3120cace4a1b9436338c6704ce9813a027c3194a1b99da286c674504386c227a2820d74f0539406e1b3953683bf077c4c94d0d89fe3432200c4010be9405e22385f29cfb17ec73e4d09acd213d24ddd4e1137613fc6845015a0323f4c1228faca02746941db5011880248b27eec62b193e40fa349c693101e162272acfdd1585370626f8dc095132a240a0813b1ca93486a638d21004940162a0975c9fd35c146b149fb8c1627ea652cfe91b191cfe802873e993f329464f500593324012806c13f1d81402e80585650ace40aa805cfc10ac63f2a804cef9104a17427f4cfc107a23f12668c0050be132be3f285f085173e04708828b1f652cfe1498b3e8fc733443f140038052009c0014ca5994a32ba2ecd0671fe217648304aed95da3fa2802c4d5097a26d2800d44528793fbe1d984669fd336bc81b83d120513f7654983ed155d32bea6b8cae999b03542364caba0563f2c2b3903e991f140c3ec4c879956323c25b8c869957529c6664c9f993e32aa51ec2d914793f6e6568b392789)) (q (ReplayFast.packedGroup 6 0x3fc46e38fd5237240725c4cb891b3a36f41268d8e9b3b095c1258fd09713403c6ce824f1f6d2dd633b90bb01e22c7255ec44127d20e5c29d8abd0d923244b5b4ad99c4612947b293bb23112af622093e909de07243288abc95af0064a4a8b88957b029c96283970a7617c459b9363052e069ca4046258c4a0d5c8a34a5d86ae300250ec2a9048a500a31cc6970c7100be0fb802f048a5d0a2b2c63b0aca093455e49fb83c226a64d4976516ea085c57e49e1896212cc240857a8eb70a84151827f857647f20fcc1dd1439012e00c86950a9a27ec13f81f915b2012c3ad91591a4e296ca0991368eb715344fd81f924462b640258e57190609bcafa8e330c2a1d6a2c4c5890cb251ccaab404b93f607e40258ad90a9a2e442df880b047e3a5a0fcc04b13f607e23a3d3bf087311c41ae821b14f907e636492e31be25b0c3a9404b821604244fd854d0d32124489b833914ba20341148b1d009618dc0fc404b8922042c34c8339101a012c08491370b7e195c800945883f315847cf81f913c244320fcd03f206210e47f2921503f211c41b1874694bb042c34c854d09220ce40849137101a194c114804b0c963e7c7fe8daf04a2597a025c10b0096017251dc68d04f909fe52e8e0d04fe0e9c673464d95ae28ea13fc9fb0a9a19d43268a5b047e09fcb24858884ff296cb3e868d04fe08b43fe464d94b61d6c11f864d114d27ee2a08ef90d2a27ec13b82fb1bf9359e1ae906a93f75cac1cb86950c1627ec2a08dcd1bfd28566d48dad09be359a4adc95b142a33f2727c13d027e35ea6a9d2dd0ce607ea6a2c4a7095242ea686c6c908d9242e3f687eb0f2641dc485433fa722434c19f4bc9822a39821a2c3452671256e50a8d0c929b2f244ad894c954b029c5524b2d9c9e2cb409c81431aa52cb67278b2d1a89256e16e82d512b52f2616b82d51321021e5e48086954b026c1794a419dc6290453a82d915493b8e7728ee318a145862a2821328ca54928afc0ab236d30160d58c050351356671c80a72129355e6a3915f027205146ac824d1aad457e09c81451ac545769ef840ca1af59b4650427b84f6062486b4ee585ba3b928adce691aee04dc758443f887e10f4813514b835606a40e191a8a1ff111431950e785fe439a7bec66d22952b0e7e0843b1f8d1b0600c907881f30f1407c86010d812afe28d862b193e1f8c81e4a93a59a45ec14f4a45948a0b5487f4a45948a0b6455a4a6394c63ddc7be863d1ea1252655f8ac30a6e2a4a49cc94912720b6449f47338cd61cca8acc26f0ff945561d2895115cd45462238520a27f4e44b35834aa0835b440124951825a2abc4a882429c0f42ec8204c05838638e2557c69722a12a9e1d58e0695272a9c5648a93155e30145614b2185fe2c82843c53b19a1336634a85b719b255d27afc49f0851382e2e3888e8df7180437d4d2f84020cfa302c5010c0934a61d48b389a3f180468f4b2b8ba2016c4fc4adf95020d844ec403d85da00f42ea8f9295bb2b242c98d2e93d305f41a88d2923d50d061a084b081ff2cac07f89e895af086c10c8ace94bb11ec4068c70948f1b2c34586a30b9e382c24786c7092619d423f847d13ae049c52d823f24360cb487d8387210e48f472b82f3275920ae16e82d515bd123e705847b25e643cc40693a110563d7a10ec21d091e291a10ec219043a2972309c61315ba086456b48f38cea0bf417f849310160432449c4d5098e26123afc68b0ebe0caa3edd13f1272086c4a545078b1a1f6c9b644378b4623ca15ac58d261e180421b8ded0f561eb415a90770fae540c32086430a0e224a8a8c2ff2dbd453e34290e5026145369ef8412a29719c433a8ddc8e631cc41f94c71874e320a5eccc7106ba2f628a4d635188931ee63d835d17c5451ea308baca1e31a4487848f388aa23ca820d38d2081451617d837d2585450623d8d08a27f0874b2c50bf89ae42fa659c4c9196544f61fe8210a27704a49cf8037047e1e7a333c6910ccd44e633d955ea26f0bec7c349a98a9a26a2897d4d108e144b665785f50892013a894c69525c619142c2823f1015449e138884296431214590512389060092833c26f2be939de08596c521e60e8c338847f14b639dc833511b847e5a52886d69b28e60cb2880d7410bea187cb4b4e578216395a64ccc99024e0cac9fb8164a1f70b342c44a57870a295a878c37d2731349e52d8d26a1c71c7c01f45afa62a0d8c2d7509780ee5a8c98b5053a4863a7a828c27113c9410e13693ac9deb05e41a84dfb9dea0d7447a4bf580ee3b7c4f2803f262e069c136827129e6039417993dd08512d865fa8b6090db37ec4364f61899252cca568f60812f025c1ae89a69d6f1324afd486d9d6e19c44364dfb82fa37ea78bc4c92bf1144e28996ea9de7516c0c54ec7a75a00fc10182289d773aec2f8827700493ade201959491eb135c779486d880623d4b9a817d030621b273bc9250e420a5c2fa85f108925a5a731c21506d21c9c2a84de39bc6327272ed5bd0bf218040f98e709bf309cc2008bcd2585378e13b88d4893713f424d4d2987d6565a679c5f903e5242eb93890b2761231e20181fb118619c44634ab1a61e2ac43d54cb986021cd23e6c7cd01463b1c0518eb70f9b32e41ae83610f9a12fc4f94cd3a73e152a65cc7cd097e3ab2602c5091ced1f36a4095bd0992) (q (ReplayFast.packedGroup 6 0x473434b831f1a8a3442177c0eb05de125425484a707820e4469842ef81d60c7c1938d11234a081c85d82ef09da23ea227c077276a113c3a645158b7214525b4c62b207d28d60be83f0922b00643fd486990da1a32390c68b10d11ace893829c8d3f074cb5b45d3845a0bb47c945158d1614e4694867700820a9c48a41f983f228d2199cb39066507960f293171baa039435981e5262e3754072851518fa079498b8dd501ca00fc2e983a9004a09bc5b445d3807e0aec0f28dd5262e03942e98c7d0d3e05f483491428ba731f40f293171baa0394336866b0e4228c434e83af0752339c2e94b69954a062a390c1e5262e375407285148d67279428ac3a908c9079628a81e50a761a7cb39810502120ebc3458c888d3f0ea42329051004914561d480770352070c0f283b318fa14eca1385150d9a4214390933901e619dcaa586b31fd24eec1fe8c9701d9145603b81a903ca0ecc63e853b075e32ec07580f301e22da433b86890d3e058c4d241e580ee14540f28b8908520ea465081a9196e088c232817902f62e44a9980ab275a31f484a4cb78e223b7a650c515075204148208ca10b863bba650c5150752041465d4b89971232842ae85c31dbd32861d490410a2a0ea45c48077020a06a407583af0d9632844eb4b8987523bbc650908f1711328628a807702ae06a476f84650aba05e41d78ca117c202acb6693ac97130ea45c4851500ee410408281a901d6058a5c4ceef197d145663e80772cda2e2465b83a9082a32fcb689041006205ecb33851503521aec71c81f101ce3d049d64cb798fa1b3463e966d17120ea465b4b89acfa03545c44cb798fa32ecb368cb7082932fe2ae8ede9977119476f4cb7acda01dc0bd84892cce06a4aa281c901ce1a2471c86770ab600fa63ec6cb1ddd2e4677983a91ee52e26b3e83af08dd17fea1385fe967b5ab49894aa3a19a194c5054a9984d60a7a542cc7d1d91275663e967c8e3b061438e462193aa1a9455184c1096e12f44a28a99150a2cf4b628e770c412cf65518b3d097a2a1259ec3ad096e2a6257ec42108d6486ca0993dc91ff13bc47f4ad98886379256bc6710ce603d255ec96f12f21d144ba4ab580ca4912559c4dd0a352ab61d480a295531a6485f945c951f1a1ca5f4a4786fa32a45238a7984ee09bc3464a47875232722ffc53b118e09cc45e81fb202223545e6974d25ba555483a8bfe814314eca1382730bfe0284ba84a3b8c062ac244ccd0f1b9d1cd691189248e131a5453f8cb68c4b0064a45439f803258ca13dc2c921f504860908d552901000e1e8800282430e7c36582eb08fe11e423d86750cda0cdc363877716d2291c0b1822d04f6189409084672001048623f867102423aea312c22d05da146c3f18ffb1f3a193430f427ba2e21a341918a6122c209ea310cab9151e2acc55a95671551187e522889882430f2c23d86750cda388430f9649024210a230fc3cb0c42187c84a8ca11ac21f3c11685770e690e7e0f686250b8216f41758675073e457c1768709151a0d2c5c8439f8c4a17042de82eb08fa296c1db8a3b21ae189423f847b0cea19c41cf4a3b84064eb4116439f8b7a3b7c51d8577041217c41cf4a3baa4a084c1639761147522666338a7905ae2bf239fcb3d05aa2ab2312c47d08fe11ec33a86710cda59b40f686c70d9635540d4817503e238e404e86250e7e103485885f48e7f19b43388e4918e11896318868d2a4a0b8415142eb8cda19c42dc858508fe19d4170930082a728945c940ff80660e5c07f8413081a4b14055809f08925a7c740865e81ff0e5c01980ff0cbe11249e7840f0abe182c697803301fe197c9e7839716723244175889911aa1b2c2fc86c90e7e2af41da83e902a619b427a84fd15ae189255ec47b21e6520239fc73f145f0ec40764a25ac022daa175c03301fe197c1cb86c9279e3b0c44c88d505d6599ca4042eb8abe061e232881e81ff0bac07f86c91d860e5c0c3966702fa4d9423296a9081e14ec32985f088cb088c0124187872e061c6759480830f0bac07f84652256340c0c3446588ca03fc3648ec32ae6007497b82330ca632ba4ecc68b0671000e001804c88cb03fc27886c91d860e5c23292d319d656f2232c2eb26ca0e5c3298825081e119411196a888cb03fc2788b8e85d7157c1cb92c5081e14fc07f84f10d923b0c962809f2956330403d8edd2d5103fe17580ff0abd0bae29d890081ff194c07f4181992204c207fc397166e4d9407f88250156027c2238f0309ea4bdc2448b0b05d503fe207853b0be22cdc9b240339e5611049f48abd1b1e00cc07f818116390d9e65f8cba830319b427a84650a764b140c08ad881ff3cac29d8d8f076211049f480330d160e5c6488a9f1e562af46c792c508824fa42328d93072e14ec64880330d1619b41018f6511ca0f8c10088250caa0ec400f81131b3a27641118d471e5614ec1d8844127d20e5c6489103228e0d9c07f49d9a58a0ec400f81130406209432a820107c6175c4ec8d57171234dc5128499145d3676345831b0396071470188a513b100ce96283970a76324437f846507621b2c33b80410402080c0198f65024e03b24ecc9d9097e274a6c9c07d00f6088c4214d8f9e56363c3648f2b0a764b1422093e925ee11ec55e8f8916ea1a2c40c83972a463304a404d8f8ca2209269bcd931a6e) (ReplayFast.packedGroup 6 0x38440d08f3f0a523f1c2968fbb1f8901667e0811b04f203a407180e521ba3b0478481b703d612543d4870b21821c8c258868928ba08d46c680591e7e14b47e284271c2206440598fa4846b1b8c13c83d527fa21ec7e284271c2107ae0718ec11f82024424e819b939a0f5447d419581ca066c089411b82363f020c0c09100b5046e0c0811b1f8a09e404883cd032a125423c841301c614b42938f3f1f8e01640e48ed3029212a46c68e1103d6009c438818d09563f0c59c86190469104e0ca84792b8d083e13c93fd041e430479f87a90c123c220cac11b1f8a0f340c0870f139906060c081950796046c7e283ad07460f946c68fc1082638440d08b888827104c387c49d1d824f645c4441384f221ec36e870710e23f0c29685271e7e3f1c9ec88ff10263b020c0c19502363f1413c8091092a11e41d68fc10e1e43cc0848d3b074636349fe90c10a5a149c79f8fc7034207240cd8e111e1221c43d48fc31d82104c3f381808e1f046c0ca8fc1075a12547e28279012201ec70883a307ca36349fe887121823f0c29685271e7e3f1c0e488ff03d63c240a487a91d8106560ca811b1f8a0fa40aa8b88832b046c0ca83e888272d9c209466f930e0d744b5451199023b0208dc66f01223f0446d83cb07c60f841d883a31f921c3c28f8f2b088211b43658943087a029c08d8fc71f1234d42948f3e823706b46c6827911fe3c240e481d30a223cfc7608165017203844d889b50b52046a21ec6370bae3f0404880ad094a0a947e5900b087a3afa4a1c495093a12647608fc703a61b24b5b470f91b60f847e483e31b1a0f2c33780911f8212447e1899b1f8e110c23686c90e1e125428d8e172d6d1c3e13c88390ee21b9c4a1870e933709e424c852910e23cfc49ec1a11c21236e337809108ce11a4222865711b523ee02d8d8c91b73f243658583201600645ec487187aa1e22409c7a91e111e26ba3887a8de720fc760466f8de6105c21383ad092210847e1878902aa052c79f80911f8219bc1e990991f9119be7608fc1093a260429489cd17be3f1c25884dd088619bc2908fbd28b11e2670882791b1a3f041ea8393086a260443d86dd0ece1d941e08841092a126426e851b1f8d1bce3798f3f2116109c1d684211b1a38447e180271f8202441ea8393086a445429486dd1f8e1d9c84f83c10d962682379c3ad04f210847e1893d092213cc7e386091e12137c4cd84d313721b2c86b4279812204cc13c8f3f0de6363493a900c8e1f19747da46f382660652372c2c10892477a30cd387066512ae24a83971f860c9e4098fc0846b3f042558d31105e08d420b9618852302dc379806c84f304cc0488147226636320cad133012302447e281950ea1083e24e870e832b06546508f3e832b0a440ca86730cde026c0668d8d0dca027c04e8ac51f6a026c5458e11019a36340ca866f0cea0c9c0488fc510f61b748b38619082e10647e1839711fe582c78485d704f21fd40c98e7301ce0094698820f1f024c947d94279832a0274141828f05123e047d98205179a09e230cc32710f61b7c3758027032a19bc33a80af013a3524a24806d05060a2430c8f81031a3ecc7848205240e09e40c98bcd075642a473946e582661a148064619832a19cc3378675013a0a0c14486e4852302447e282910c311b961bb8fb28c3318640ca866f0cea12c418f81948c3312540ca86730cde19d419380911f8a027c04e8fbf0dca38446508f3f019a2b146c68fb505561e240dc8f091f8221c443d86dd0ece186441c83911f8623fc5ba8417046921c60a28e7305f649e23c4cd8d004e3ed40308195064e02bc43888db248608148f246e581221b947e2419581223f140ca8e110dcb031c5c44291885e3f020cac195013e23ec04e8ca11e7e2b147da8b911b1a0c9c0488fc5052221ec6a486e705060a3c14487891f023ecc8d090fd257e3f2c2ae85eb0dca10b47e14291832a027c47d809d19423cfc5628b911b1a02447e2809b026640340a28e730d1e038c25484a7234a34c411a8fc0832b027c47d809d19423cfc5628fb51722363419380911f8a105c20c8fc3072e5864b8588ff1e1232dc14881950fe932de5c88d8d026640340a28e73196e038c3f24cb78136038c0c04ca18122302e2968fc4972302447e280cd171314b479f42359f6a3e0411a9183289123ee04887879f8a1d462938fc68dcb0c9c0488fc5015e3f24372863f0f0d1c5e26e93e8846b363492182351f011b9646d8874864f0244177cfc505bf0f347e04091815e032c0688e111b1a009c16f809101260132048c0d11b1a024c04841dba1fa3eca049c3d51f81024636e876722ce076c7e580cb1c22035479f83270122024c0da81b3035e06c47e38fbf1e123b0438b92832d160cec7d9932f1f020bbc7e0432783b63f2c06880cb1c22035479f80d71f6a02bc19386df0dd61b846c680351e56147c2f58fb318161e8c561819109de3c22193cfc31f821b743b381db1f9603446c680350196384403080d51e7e035c7da8435107257dc57784990ac23efc7e38651244d0b7e0688d8d01aa051c79f41db81ae3ed415680d11b1a00d40658e11004e018406a8f3f015e3f0421e83d5222a1b7436f86e50ece2bbc3d386eb0ea23efc0da81af03623f1c7848ec105de3e048f3828f03b6490c16f42ef81d6034406a82ef02ce)))) (q (q (ReplayFast.packedGroup 6 0x1104211865d08d901260228e11084a05ac2238049008a38440038091009e01f41cb961900f6124c0d283bb071a07249dd86230a4501e618192dd00f101260228e1100923f1c22384ef27d50126024805880db363405e80148093011470883eb0122108c0248fc700da06347e68d8d002a02e4a2a8f3e80db01b42788091008a384402480b711ca466205bc091008a384468b919900da02440228e1100923f1c211844107d60674b338f3f036a0e5c20780b71b1a02e400a40b78bae0a94b678025050609b40fa8dcd1f66098cb14819a80db0114708844127d5012621184ef039e23fc1df80210a8e062c03e88bd0c4645a2022c0071ce6011479f81970092000c7e3806d05ca3c22036c0451e7e001c73981970322000a022c0071ce609e405b8d8d1f820f5443d80451e12064c08781490005011605b83eb008a3f1c277851f00d902de003819500db001c7398199000501261f58045000e39cc0cb8195000501166c680b1002b3f0c02c84fd000e39cc6c6802904f20244220842108d211b41e5804d0dba1d9c38388351d823cac1f08fc115863f2424c843d078e06b40e8900b0dea3efc2f582b080275d1c026400f8006046c00180071ce600b413c809101da21ec3fa84170dba1b7c14187670e261c0c0078fb500263c24a26848d0456271c00a80071ce6037c04880b726ca2cfc15d833b0bde345c0d6816c80273ed414180071ce609e4022806d1f9602dc7e080490722004c70983ba816f3f2c4128f2b1f863f041c9804880db024400a40459f6a0a0c0038e7304f243f459f82030ab604040038e7301b6037458e8ec10bde072c0224009963a17ba001c27900da06e46c680031f6a00244528f1b001f0a0c0b0400980063ed40dc8d8d00da09e42ae8ca50fea0a0c14481da800706e465281b902de0a0c6c6806d000e39cc00780df1e120374760800901b6000c7e280b7005a09e404880ed10f6105c20c86e11f860e5c58e88ff04063f1c7d984310a563cfc3728ea71f963efc0e08ab48373001c739800f01ba3b040dc8fc480db3f140038e7300da003c06e8ec1037345b45c4406d800601b40b7cd8d04f232943fa400f80063f140038e73005a09e40b7839705be003c6c680ed10f61fd420b86df05061c0c081848d00da271c1da855d07d1058614491891f6501b6141806901220584ae9828a801f3f140b780071ce600b413c800f082e01b408187010e261d441cb80071ce623fcb85960b1e12137430393e71e7e06e42fb8fbe80db3f1405b816f072e3f04217800f082e09e4048852d0a4e12dc79f8fc7071a072447f82a503e23c240a786f2801f3f147e0842f02de0b7c05b80071ce600b413c809100da0a4437691570e0a040c296848d0a4e12dc79f8fc7078e0e3400783e51f9218fc80582c11f69003e00789cc82df3f1405b80071ce600b413c80911f86106403686ed0e0a040c0b78d8d2c8e001c739802d1f8a3f0c25b832682df0f6c07640038c6e3f1405b80071ce600b403482791f820f342178291082e10647e183970a5a3cfc3c388ff02d65c2cb058f09092613740b78d8d021e000a0b7c3970bee0eec1da85c501fd05866c68f8104f23ed4921958a809f001c9718091000e013c7e287510122109403e8397077601ec47f970b2c1648a43ac826d1075013e212807d00f60e5c220851f1e564bcc3ac83bb27761944236400fa5f2384405b82df072e3f04217809100be003c0a78b88801f12547e0800704f2024476084b3281e0584223838d054a003c41f81bd1e123efc3d08ae3009e17c2087c0071ce6064c06f86dd0dbe1c4c375816f000e39cc0c98091037606e47e38fbf088e2b8c546810e8323001c0c881951b19066e13c82c1059a3ed405f8fbe832b0e5c1f18d988323001c739852d1f8a147c7e084dd07aa1c3205fc0bf2395052626e851e8237423c6c6410f9f661e8c7da40ed90f602c49284033934e451a003c149000e0f2c08d827907c60f846c68fc1021e3b0424e80331f861e2441c8e110eda4664860819f102500ce6c68fc11d8212740f58fc901223cac1cb8441077611b401986cb087a071c444816501d9043e003814907c2046c04880e3021e3cac210839708821f9423683bb00662f0c92a410f8122046c0038149021e3cfc7e083e31b1a0f2c13c8fc30322072c0ca819f0a5238447e3887b0f12110c36e84950a3a148c3b286c909ba210420b846c832b072c13c9199250638443c4849509323f1c87896b68323024408d80070292043c79f8f09035e3f047e1843507c6363405c83cb04f214a47e3844303a602b415286f5092a1474291838328d613e20a4c11b1f8a14b479f810f1d823f142968f3f00b23f1c00383cb04f23f0424e814907ca363410793fd09ba43043d48f0909de3f0c5ef8789082e24f20a4c0071f8a14b482f8f3e821f038c0a4811080b3149c7e2400781223f0400380591f8e12640cd40598236001c58d89a51f8201647e283cd139a127476081491711016636384432d6e55140e98634800f125402c8fc1023609e40c08d8d07aa064411a90c103d63f14217852d017a3cfc00387710dce21ec6ca8e10800f105c7e0811b04f220e41e08fc3000e4be40268e110dbe06543758f0900da1ea40c6810f1d8107ae13c8427084238444388fc283233f0408d827901220ed41cb8fc310e2) (q (ReplayFast.packedGroup 6 0xbb4116935500d601f41b180831f160ce4176822d00d64d5403e95ff009e43bc1b18083007a0f2c7c9916f0266155c9ad90e12ca61ed41f2867f08661cf47c68d7f1d3e0f1c05e825b0ede1dc415b91210dce1c6a041c2d905ae293203ec06b26aa57fc027822d05da3a7c03e80831f2602441ae84bf0e5e5cc456a4091959a2774ab784bf21ea2be2041c2dd159a55bc25f89dd21ea3b8a03ed5ff00d63a7c11682ed06723e2c26b894c80d74d544d4806b00db0b7474f406b80d64d5487795ff009e01b402c8e9f043201f49a7867d15b656f440f8f6f05f101f68778e9f043257fc9aa806d08aa114c3268ad1075a0be2036c35d135101ae25f95fe80b3294c10c8ad480ab25544b782171289013e2d795fe809301245b2800f000601ac02a801917b2159c02c806d009e3892036c0550092000c0078b6500322f642b38015049e369a027c049002a2d9402a8019001e000c5ec85671b4e01540248003001e2d9400c8bd90ace0f2c0278fde80ab01ac0248003002a0f2c6d7805500b238b40278fe480d700540248aaf161647141f4405980922d94003820322a9015602a812f0252012400a88a516ca001c55780590dfe464c15f93871c463d7481b852b207635148aa405980922abc5858049002a0bb4452405580921a5c37f8330809f481443a4049809214e400382012cde2b9a024c00704024552016c65323aa0a72014ce6d1cf609446a54015802a001e63c8006802b005463c8cad15ce080c01183af0052005c5b2802d0d924a14648969e805b005463c8cad15ce08140118029002e44cc3648c911036545a014c01518f2005c5858ae7040a0f8c32f80cf21aa494cb094015874a0ebc00a805518f2005c0078ae708ca080c014802d05da545c1678516805b0154102802d002e584ca8b836909fa2454ad5402d80fa012401681ab143d01260ad8736805b056439b4029802e00541d783a518f2119457382050ab62d940148ae919225952014d6130092545a00ac3b118f244cc1d28ae7040608141d78cad013e027400b8b65001e0ce400a904d0b5a18bc009839517b10056007913318f20ce41d8811115ce080c0fa809f240243548fc801716ca33a4707801317b200647ae8e871c5a48547f292251ff9004e001887f1955004630085fd1575003e3448e53001e0a9c573400f8762248400780111616428c1d796cf1c69001e003855e80230564088400f8d120ec436389210d960fa41d780110966004c007814d0221004e0a89644801f1b1c3658689001e00461d783e9088611b44f08ae7195a129c85d855e801f0fa45b286c70d960ebc70290ff2a2653d4259855f161619d424092fb0a3e06ac96c94ff21b20fa41d792fb03560d6a003c53f15cd000e0078f3f005a004c001814f2115000e7e08d8d07aa001c73980130022000c00a8fc31f8209e43c488391c221dc43738b13017649847da401385de003c79f8fc5005a00a405e8012805300547e180031f8220e43b886e7001e3cfc01680071ce609e45898013a2da3632008c003005a3f040078f3f002a3f0c0038e7304f200447e290a51b1a329401480bd002500460078f3f012200b40e281e9001e3cfc001802d1f8200547e18279029e363443880108007003c79f802d038a02440f7800f1e7e00b40e28091092a013c7e084991f8e07c46c683d5000e39cc014818d002a3f0c1c9803b00ce09e4091805928d6000c708819d1e12037c0358fc5017a0e640268807004901aeb5b8383150d000e0078f3f005a071400a8fc31f820e4c21a82790122000c43d8443215e5adc36e8ae309ba1b0c3b293a707ed01667e084991f8e013c6c683d5000e39cc014818d092a003c79f802d038a09e404880591c22000c07684432d6e105c6864059800e003c79f8fc109323f1c0278d8d07aa39cc014818d092a005413c819d1e1213e406f90af1f8a02f402686df0e0612dc081404f801e3cfc8b6802d9f823b0424e802c8093112c36195a4806b0d1cb4d402d802a3f0c7e08ec1006a20e41e58181005900d60038e7304f21db4860974a805b3b047e080151f86001c73982791b1a00a4288806b10721db43b890c10dce020cb50400f8a52003a008d1991c21003e00a8fc3001e10d47e0400f801e0bbc00780930235003e0088fcb001e3efc0d980151f86019c0038e730092363401480b9222a00d436f86e305560ac437587251f6a00b4708852d052a47147e24049812214b402d83e31f8900b60d980071ce609e40cb8049252e02fc14188831f6900460078fbf036600547e18067000e39cc15c80111c2200b4059804900b2046c01ac035009d016602c806b8126363202cc0111c2201247e083d321423f22008cfc7012200441e582df1f8a110c8cb4011801e3efc15c81b3002a3f0c03380071ce600446c68035005202e4027d113222900467e380910a5a3f14221842707c611a2007cc0b0236024c05c80071ce600a47e381d50122302c2218ab71f66445436f86eb002238440cb806b0f460a0c1458fb5001e0afc8c88fc880231b7c38186dd22ce001c739802903aa02442218ab71f6600547e18279238a46645348ad9050606347e593a7054a0acc132801122c501260038e73032e000a022c4dd082900560248fc7002a001c0ca8058802b01247e380451c220fac0488d8d002a01b405d8fc51f6a) (ReplayFast.packedGroup 6 0x92480a440f9c8e248c531437f86fe0d2a205d46703c60b5cb1f4403a86e36aa1fbc3f708063cf41298f42880709241228f5087ef3cdc79a824d1e750fce29d85f1210e33a459e414f82fa053a1f1cc6917a10efe1d492228387070c0ce8d5a876b1a5c08b8675147d0e4600c869a86b70b745bc4327864e024a1a2d1450bfd0c9e10d80be864b0b741cf41d1850e490c05fc0bf0125070e0e181d081bf037c2cd43098b42190217cc2ff15e905ce223817285eb165c28c42ef8a8a3782172c10117c507360e6834485bf19b436242d987ca3ce2167c48309610b061f29072856f0c347ca42b386ba3ae2158c5392da20a3617d8d2082070bec081861a851700648b942898a6e4e6a13cce332df9098e3d683f2849f146caf08f90846b1b1c5b4422b85ce2a62050c1030141047e08f8ac6844b0b5c16c8a8284332a241898db4841f253449c42059c663a720f5d15f154a035ca798ad3264d07a62d2821b0aae1d5c18441db8c02165487441d1833a1b420e2ced113d906ee7118c0883672f1c0d98bba8373188c50541b383762e720d6d745012506961d980a281bf00c476a40db8e4e420205fc35d127d02de1ae898a81670d7404940a58672199a049c04f012602dc4b74093809e02940d988f4809f024c0278976812702cc049847901b625d44bc80df12ce114c05f896f0762259472d89710d021bec27e84ac81bf024c05980db12ea25e41d683b312ca25bc22a80be8167024c06d8975016611542298965075a259a059c093016625bc1d8905a8167036c4ba897901661d144b840b38166170482d40b381b625d449d85a512f225ac341940b21be17e4aec84710a8253aa027c04f12de06cc049c0df12de024c4b380db12ea25e4229874512e202cc4bd40df970624ec06d897512c60b744bc80df12ee06e4b1840df801e037a049c0df01b625d44bc81a50d122e0c0d683af12de24ec4b1897b012625b428087d912e2170485585410b0a0c441af96fd129506b649d8b83034a036c4ba800f12de16944bc80db12ea11c40d6894b089e07120d6c97901b625d4146893a801f171c00741a5882e25dc027896f034a06b20dec6cb1031036e0de896509a6036a0dec6cb12ee013c0de896e839f0ce402440df92d212dc4b540bf81be25b4280972f12e2071405f85c1225102fe4b2854d0d1218dc05f84670736017480040dfa5e61a242a686a50c6e2af44b880df12ca168c3a684710a8259cc08680bf145625ea06fc479157a25c463c88f31f0d02fe2a686a50c6e0e9c1d689650b462af43a6897108e240145e6897a816f013c052c6c712ed013e34c804f016e25e4052914512f502de34c80a5016e25ea027c977009e25c44b188f52baa25ec7b78ec4809f11c429a897712c651043f687eb0f8641dc05f89790c06013a05fc4710a6a006433e9081042a029406f82f52ac6373a05bc97712c602dc4888970816f09cc4bb85052e8225d42fc85a1017d02ce05b80b312e902de49d896f0b4a258c16e80b708e217f43218f530fad02de49d896f0b4a258c16e8b790fae1f543d690771dd209cc05b87270a9d02ce059896501b625bc20b867b099a03b44b48505009608b43e640b38b7e02cc06d41b3836607167628962836706cc1d88964837b0ec447a41bba72e11c20dcc5f90c0225c475483b112d612ec4b441b387962aa20d6c3b313cd06961d78966833711ec9724199a5123ff20cbc2fb0fa50656b608f9c83273ffc7d082511b610646a4e892682df1a5c0b54031806221a4ade416d90a22ae45a2821717a501563ed805482d70cb4b09833880631b240b7816b02da00c403b86cb12e60d2c1b484fd03220064a8e4191a23254720c1c3250df100c60b7816b006206140c180750d9609bc1358025015a0e8494383a7163500c627c86752e6e00c20b7c3fb02da13bc0b7876b03aa4fca0b7c16f07fe05b4277818121b62c720c0c29d04de00920b7c16f080605b4b9d83ff07f613bc365801f060633047de8351156e1dac03a846305461b240c081fd19221a5c0968b2101b2156c60796b5002e56420c0c1ed17520c0c36481ed2a8a324434b81570ab644ec607416f82da0fec27781e500ee37540e4876b21c505b6463801d030605b4329876b0cba11320b6d42d09e6121c0b58ceb06d201d436486cb02da38cc0b7865f0bf25474360951482df192c226416d89e6120496486cb08be2c6a0b5c18308525abc54c849e82c305f42fe86bf2b0a097c1f5814f915a0d420a4c26b1509046e34c8b8d0145043e1d780a2820714ec0fd82232ea6102c01241019d12527c25f8bb921ea135c4ba40ed9de211c206fc6c912e90376072819f0219036e3658976817f25dc83c80b786d20db4b7e8960816702cc23880b72aea25bc00c86c92d8625e2027c6ad009e177c1b489610173097c98c40b7816611c410a80b712de14d431286c912f102de34c801906721a544b185390d9225e48b987eb20ee46c42fc86ad009e0da44b09399141a0bec1008d208167182cb958ef90d9202cc10180b7163a089428293bb0526197c210851f01fe122474540b7816608b4282897a81671a6419c893b12c655d44b785a91f3e1f6c2828a16814b3ba44b1409386aa25844368ec4812319f43db856e810702943b7401180222b0203ecdb104963ffa035d7011b61013e1b686c0807b))) (q (ReplayFast.packedGroup 6 0x24040b58487274103c636386cb01e206640bb817b0bfe05f403b86208bff01c43f285ef0bea09c46ae884283331b2c363807700ce01840cc84e70ef218642f5c41d0c5d139e27388b706aa226a273c79100c6019c9678bfc833303c436586c700ee019c0ba81790c5a066427e85210896146c00585ff09ce18d42ea891b11d6131cadf85eb11021704ab545d580c6019c030841d0baa1de4b5289068c6b018c0338061123e2434478841d25824d72273c06300ca203c65688810c6a247c486891d0bf6139a31ac0672b7e246c48784532e5d18b63f281fa833303c436586c700ee018c03380610bfe0664344800b0c5a247c48688f1083a4b0495a462d8c5a241c2ea89088c5b019c03285011fd60d241a3826f234a32720ccc4f10332181e460835d110d13c6031806700c2247c4868903083a4b048bf40f18d961b1c03b80f10c0d06660338061083a17543bc879111f103c607886c71d86066427888430d1642ea0ccc6c701e20a5c41d80770c5a2ff43638ec30c6a018c0cc88bb113a241447b836d209118d6425868920ae12d48ae80a91e09066614b819911021a1c2a0910116e9066610a81990c5f17dc454462d80ee0afc2f6c179163910361ae888c8333019c03085330f6503c631786c71d861b2c03b839701e20a740cc884322be10320ccc07100ee06646e681770812374c84840f1833a09c42f6802520f603c4316462f8d8e1b2c03b86078bfe181c0be959e8c471a2c17d914c8c4317fc303c6070c332304305c3551145181e30388a106aa22fa303c5d517f917fe03388a911be238446e931b11b205f42fbc355112917ae46b88cd11a6078c2eac06700c2019496a841c836b15dca6741af835e06d4792447d88fe11ec23e82bf0049172e1ab8b6e8b5f0d5c5b845a786ba2e5a2c8c35d159516262c485910b4e43d41b184d70125169e141836329851656055913c8b230a0c75b4589850656f2017c56b005d15be1b0882c86eb0a1c1ba439b857e08a21bad0012d010cce80d915a863f488414e413f9dae04fc6d542cfa3160a8a15fc023033315240cc419f8452081c0ccc2710b5905ae0128bcd2e6d002e34b800b08f242ec58f822880175cc4086869708f2066497186a702120e8c012800b271a32a45fd84d712f5002e0cc86a7074611e497181090d2e0094885810d00161a5cac481990d4e11e41d192e302120094086800b0d2e04bc9c6869702d6445c1a8819f054106660cc92e283d3086c7d64199833207a415f869708f2002c9e28153163e442c66942bf80164f140cc810d06725c0a0f4c1990d2e0b3a0cccb1f00161a5c23c812d234a0edc012938d13ca00b2086cb1f2e621b2c08684790d2e4b8c910800b005a4694641938d13ca0edc14e86a1247641641f4410d80161a5c8d293c525c611e401681090d8e0094103938d041a0ccc14e82a12e060afc06e812f247d00b663c810c80170bf417f831f004a5cc41d183a71fb6054c34b847900164b8c25684b101ba04bc190830f0d8e3c0c36591690d26173c862400b83320bf417f831f004a3f6c91183a32e624fbc1d38b1d05f619cc0a986970672002c36481e907360dd400d8bd9206227e40098e55250e00b21cdd6cb2d2215fa0ccc2fd05fe0c7c0128fdb07465cc49f783a702a61a6419c800b033226720f4c5d10c961622005c4670baa2bb44c081e90015066618f82fd05fe00941d38fdb24461f3403880190d320e8cb9893ef163a054c24a82830c6e012c00d85d11656000c7cf8daf205240c4a338591102a40fc0cc8aec863f0bf417f802502a60bec18f92231db90c7e17f8fda83d31fdc99987f90b4d002e00585cb1fb9054e2b782ff05fa2c742b7867305fa0bfc97185af01ee0bec17b869708f217bc2fa826d004a3f6c1d1962107364ee4258810d0d6e112c0978321063e357403885eb0bee16547a690012c06078ca338da503d2054a2fbc6730bde17d46ae829308961adc17d85eb23da49e402e80d88bd7194423345af874e00922d6c5f116a617d22cad3ef213a017a2c8c0bb0552432c50e456f98f21a5c23c882e8acf08745a1454f935639820efc99303bd151649785a503f113be72784ee839f34a42ad8116830f0794a4040078d8e1a441d28b39000e061c2ad8e59039d061e36383af000e028c0c3451fa0ce1a320c3c3a52a3a57fc5fd90b911a9001e1be80072cde0e943638187075e028c5fd40078ab6156400341cf8aba073a28ec5bb18f20bbc573451991c6448c25845178a2e164c2cc89be8a2f26f42d289c48a2304548fc919f2d7d120e24189d089df358c0a38eb4887b13542658c8480b310f402c8bb2887b086c21e44ab803e4394651437186e212ca254d0cd0221129e3108ab889070d94528446d8baa1744305900888d316342c881e288c7368462a409781da025a21ec2171661108e23f847d08ca06921a9c4d32c0503b621180ed07620d4a211cd67144503b671e80a5026612fc2118b7106c20d544f98b5b21e6296c076826f19523de2211c0a500320d941ab835d17de313c50990f314b641fc1378ca922710d4e25f8e92814b0d4c05284228867447c1b1954088471a644cc8b272baa06941b1836512a624b4111880a814b1d4c21195d50d3202944be442380325b0c6f8441793160b744df441585ae0b74580425184a23e5a209cf8f1f72) (q (ReplayFast.packedGroup 6 0xa2c3f687930c320bec995808d12124ad497888eb1dd623f2046c0f10902041c47e84bb11d502060788001001a22040338065010214c433083910fda1e4c046940d0bf21782046c13b00c6019c48b8355113a00c448292b525e2239cae588f68103019c03285e2801b019c032943280030204006888100021fb43e1877b01e204ec032808d06be373c4308361257a20dc0f288dc811b1b2403380652866246a040c00d110203c4032890f1b9e1b24489400d80021fb409d800d02ee02340478d1d02760bec99584730f26018c033808109fa13b4274819881030bec99587c30f2654ac2fc814102fa147c52d808082834b1c442408f81e21a644bd814126560ce4a359473011d050629c82fd028251ccb909526828303c434c8339011f018c03080651e1a38640e180dd1e8a39e48fc81411b2d023629c869100c60184032837d070625ec046932b228648bc1858e191e1a070c06e91f91ca102361c1838506fa023c1ff84810119023e078869900c601940d288cb22620ce4786408d812e03c2006c0f1001a025a045c35d027502260cf813a810304ec023c35d03450036023973101e204ec34c9682800303c409d8699072219f404b88812466000417d800d008e02047759682810304ec07884d31a81011e07880072e621324473400d81e200340038406801b265c775899c8003011c348947300020034053838306d5003642594730502282400f950d06690006a39841101e20e4433e8881012e020413e874f000254a4636400185060034000808b00c6019c0df8f071e160a5411c8f1d0e560914759408181e20e4433e8881012e19fc040808d0112022c031806701560aec31483711e0e3c747858245011e3ca2208c0f1072219f444080970d22011c10194732d4e44c4b90969b052e029c055836b037e0dc6a9c8c6c808f03c404b8047109631e41b8404780c6019c03080651bea011c787440789ae2082202c06700c2107a1ffc79300c6019c0d1840506ae0ffa202c793112e0d5c0d143ffa56a226a0d1c06300ce068a1f9c273068a0fca0d1c873256a21e209dc86b20de04ec202417b81e2019c03292b9051504ee0d188c101e2019c03283ff0fda1fac3e19077080e232496d88bf02f65bf41b486c1292204ea203c3ff0fda1f0c3c981a3118203c4031806702f60bec8a28ca9144e22fc44c826f116e4aec44092b5117622bc52d932a87ff03c400c869b0cfe22cc00584c9115d068e1ff8831080e03c40d188170992025c87a88ae880f0ffc41880f10b12214c435835711220bec3648a352586232445b83690a0224520d1c4d701e303c40d1840590620ffe1b2886a834703c41ae856e827733cc44040f181e2222c078835d118903c6078813b033f0d7c837884c827703c4837886a81e3121c1ff80f102761b1c365819f080a45440d144058d8e1b2c0cf806300c2019405481751bea09cc95541a381e20ffc09d86c70d96067c031806100ca068c6fa8dd5035209cc39c806300c24e846fb953902ae59b20d1c13b01e201840328405068e4eb470e81a31c7214a47004405a0ce05e407883ff02763b2436386cb0842067e0f2806700c201942148e1b037e1c54137826b02ea00d473289d51c5e390c8448e3f0d52247c48e88d7122e4aec29a85a325fd04ee078806700c204ec0cf83371c4d068e0308065066e386209dc40502760ffc07884ab034621540e684070d164572203c0f1080d068e1a38273034659b420844ab81e20ffc202959f0b9a509c9d793cf0e691016078813b0d8e1014203d66d03551016078806100ce06fc0328e1b068e38bc0ba827307fe1b2c202413b87fe03c4033806100ca067c70d81bf068e09cc0ba8e2f0d9604ec363840580c2019c0328e1b28ca14847218e3f0d5213c448f413b81e206fc365806700c20ffc0328e1b068e05e40ba826b04de09cc1a4809f0d8e327403080670276203c440862b251a090c70a413b80ce01840df86091c123384098851b1bde38fc4ab813b226634fa0cfc3ff01e2101431185cd284e101c0cf44058822173415f942704510ffe078848702fa28d41ff86c709cd0ffe0be81bf00c601940308df504de09ac1ff92ed02fa06fc0d3806300ca01846fa826f04d624c420294cd2c161752202cc97080a42f21ffc17d034e4bb436381e507f60ffc64b84e70baa5cecaa281c9015a1a249ee84ab01c64e7a2ead2ed2cce0442273c00b09cd14ae14f81111809139e0d38f8903924502243d3e510d60d5443340f18d8e03c21c0d2dd04e60c0c1a78381037103c636580f083330d7443c417786ba21f2078c0f100ee05dc0cc84f1090e019c03084e70ef217aa278c06300ce243447084f1257a002c3bc92ef11e1121e0788177033201c403b806300ca121c96e8d5304e619cc1818859195e3c441a7912d14d23bdc2958f12890f019c2ea88d9263623720ccc06300ce247c4848619259e1e5c3cc87c1100a0bec9f9835125ba0da414b8e8d170a4c04440417781e201dc0cc81771182182c0788077146a24c40b584871f4505de03b806300ce01940bb817b0bfe17dc7978f111e4e0a5c14a82c5259a2c3c74580a90d66576a2fbc4530bed17fe03b85ff08a623841b688948bff018c03380651e5e3c4414a88271e3e3ccc31d8f230d423cc20ccc85920da5ae20bdc89106ae21aa0bbca351262) (ReplayFast.packedGroup 6 0x5794315825f14e616643b9856d09d6092c20383cd1831101e70585c720ba3722112c2fb06d24b0c620840705560892203c46b18860bec07f8c4705b700345394225867611ac62180ff188e0bec1b492c3188214dc1a5825f0bbe1f04401950303820dcc3ae87c30fae22ac0ed86410b3229ca0edc0c30862089201bc0ff188e11ac62188ab006e1b043f983690db652c419d82fb03b62bdc961834b216e31020edd51b0382076c84982ab05b610c4203837281ff1b1c622867d0d8e31142358c4300321ee425c8b6f08d6310c1ab8bed228a2264620409188d6310c299858d16de10bc62280070cfa45bc8f083630fe61b6c07f809129c619040618a1d0552432207fc0ff188e2dbc2358c4306c62bdc2fd8c41228a50c2217c4c301ff11ac621854d0ac21a94266842f01fe29ca266c46b18861a04300936d1d4a29ca217c46b188618042c6842f099a1902217c46b188618042c6842f0c8613363eb87ad16de2edc539442f8862070445582ab018608943ae85cb06e50e1630086a50b1a14cc01b80912a36076c8b786c10fe628743de86db0e5a492c849842f01860e12261c6c7188d12ee0f2947a8973590457b44ab83e63102235c6c928da311c23584fd0a0230ec5b7835717da1ca4508446b8d963114623846b187e29cc2ce94950ff617e451b8369275e52da243d4b1284e51ea235c6c916de11ac62094b70a0a55ea235d4b12bf6311c5b78487187a14d4365846b0c4a3112243c5b705621b2c0eb8c4488d7086c5394423a21e340c245441f94b61046111915883af11ac34c81d7163509761398d8b03f60d14ac7915c83af121c20885390d2a0bec33b846b0846075c2358487082214e434a82fb0cee108c20f8cd90956069410a80070fe61b6c39d80192b32025c2618a4104ba096c1ed822f1472191a255c1e309862cd2243c363083d104620f841108d60d741ab94b117de12e45f44411903e10440d2446b876211ac29c810f0b76107c34a881f05f64cac8878d030916121c86c817d2add121e57482332b1d11ae04b810f076211ac20f8357075e040c5f684bb17dd11ae1ae841f934e0ec45114411844629fa206c187103d0b7e30e853905f60df416f932a880b2db45ab404185f633ac0118040872b2954192847106aa5bf45ae43918a122902003c405072219fc0038097072a00da202c037000e025c1c8867f06c60d741ab8af9228a2fba1cacb71223e0d548a28b5a806f001c00c9173072219fc5de835d2271001e0038037001600648b984d72e6216244af4007806e0e54003800b09a6561a1cac0370016101415ac699007900de6fd8395081a0ad409484c9296251ec1be878d0a3e00da1cac40d072219f41ca858f16c1103600c91730d3216447bf42b5856a00648b995aa880f1d7411242b5880a1a6420383630569101e4cf8007007910163648019080a025c1c8867d0cfe19e48b98c9319fe16fc2b844058d9210140058019072219f48b984d3081a101c2c48b48881b162458a44078b7e0bbc63c8a28880b00641c8867d22e61a646458f1715e204a42df8df2856b0a0c01e84bf09a60d7c5b8800716d5000600082b487ff0004577438580024dca1c1c0010ded0dc600087a6844b000437e41ad8aba3e6a0aece5102ba06b208fc11f044a2c1c16e8a4886d71a544538a950afd0c2ea318242850f33a431590ff088a11ac58640a5850e02940d642bbabde2e6a145c44b2a890a06ba08bd883bf1a940ef427daa8e2efa11cc73f18b9077e3638c60838753dc23841bfa9422d720d1d5431789067e19a817b829a05440d5417798c205ec0cf8177034606fc8a2835d17e106fe1ae84c9187603b600580ec83470d5c0bb419f98c21b1c9e44199875e4fa20bdcc6102f60d8c0bb417b98c253140bbc6c7178e56bc26484bf1746002c5d841418c26174a09dd63b14862bea078c3cb2249023ea1186cb0d8e1204345808f0b8254b4855850d062e160c91582c7264e52c2047c6cb0b6a1b1c240800f011e03c407f8bed09fa4b4ca3d40f181e20da41ae8b59287251ea07fcc3d188e1f6461f40f186ba2c8c5d7408f86aa172a046c2730e3a4b72045d2fd29f90226aa485868103342cb08406783ca4eb455189e480cb0ebc6444063822a07b40ef854e80c34f349c9400d8b3258ba000c13b06be03c400687ed072219fc000885d0992135c42d973110210006078800d0fda0e4433f808b09920004439815310ed0036044808b001a03c400584bf10ed011e050861a801b003403080650f2604ec03180470002231c243406380ce018c3c992b500022364437835706ca225451a883280cb04ec032813b06be215c426806700c61e4c95a885f00020d5c1b2884f10da20a2032c35f10b501863bd8404801b04ec1ae8872800300040788019001a524c95d4001800200364ef813a80030004078806700c200343e287c90fde1e041458391122e19f4440808111c2019420e891e810303c41d783b311ae1334478400d800204ec006817b0819003609d8001001a2204040860702ee019607886950032019c03080650a7255d42db8617011e0bec046914d1fda390414b92be811f03c400c806700ca44c47f68f152a0a03fa046c5390b6e55d407886950032019c03282fb234a01042cd82031fd902060788001001a220434a806300ce0204489891f0a72))))) (q (q (q (ReplayFast.packedGroup 6 0x9cca1396032dfa089c1b485cd0e4e085400c8550844f01c4b7e82fb1c664b746c581790fc908961ae8c0283735a3c0dc80070fda1eb400c93bf044906e60dc8225a9ba11c20dcca0728b25a3c0dc960305260894113429383ca028c1118091031214f46414227ad1e06e404b800b19150896b4781b92c0600540f181e5003245cc2fe87f3292a1b6c27e960d0e5218120dcc9e311d90696a8481d6833f17f40c3406784e6019a0cdc2e72085065e0858a588313024434881a50446296c1d58dda830f1f14400938882ff0bb47c5416581221b1c66e409182ba0594048854d02fd02460c381651c7a0574348809129020df417d83191a3a0d2c15b826f032e0614830418782ba27da08dd189023502460ae818701221874ade8bd5290102460c3815d1c7a0244a40418782ba05940bfc019000e1fb43d694e7277e27da0b2c15d016b02d4ade416380e20e040bc817503710576364815d0d323d848a2803d02ba32a413a8a27228a347417d837d0d321a4429d8377148e028c16f938502de108a0aecf6106fa057471e81e50146088c6fd869119520bec048831904ea0a5c121819e82bb3d846548a2704be05740b184c917f1058e00387ed0f86132401b835d08e214d4112415d9c7a3d84654826f04ea34740bc82fb16662a14269898081eb595c08040f3880a0d745f540b5a28a5202052c345008d01ee659836680c715ac8124049a6162e12020c015290100d63648041006a0194b68807a806b1b2401a40418a36005436582db290100d600a86cb0dfe2064a4040158d96019401a80150672002c0248c88806b005403286c9006a010405a82fb0d7a112c36583390026025c5ec40418d92018c01a40158d9200d400a804080c70294339830317ba018a052c0652da21af4225940d227d00563658015211a0b6c953401580ca029436581c901e615ec0f78819002a0fa2079c0a50392019428682db0ed607bc32f82b1250902960e484a10a3607bc36582da808300d436480a50a3601045ee8303091206147de8d08816b1fdc2c1844b0d79010601a86c9014a146c01884a11f7601940cd80b502e6112caca865f09f2426c0c28cad030a01942af8465075642a4516816706360c4c02040b58a36066ca278e1e814b0194b6882fb21d6045a01ac03500ca5b4417d807b822e31e4656403580ca01ec0b28063006a1a54a02403582ca01ec00e86c905f602d401a83ab073246949d0922f062a206485489d7014900d61bd82fb00ca157cb688465030e00d41a8817901e603ac07293a1191a03d404b815c81eb0ba49428ae5053d00d6032855f08ca0de41bd82fb2da20a5c01a86cb10323d7c86e8a5b245e323407a860d014b01740f680a4816b0bec032816500f6157c00e86c92da24fcc365834b103209ac1498297037a02d423280e502fe3d7c50290dc816b00841df8fcf0311018e03296d1016a01942af80172da20bec34a81d7265629fc3848d112ce603cc07781e5069a0c44365816300c506f6ab9822682cb019403d83a50abe5b440b28bdd216a2f340bc835104d60a5c0d381a9233e071c71183e882cb1b2c0b24187830a1bba0b2c3b1293501ee335853d00f6059429c86710ce60d2c13586f919d6065a0b2c67300f60d3436481bc80f7059436581870ca601ec14280972a3901ee338809f00ca5b441d78bdd0ab60a74151803500f60be45174187803a0594365809f089a197422e845b050a156c20341658ce614e436480650c220dec3b5865f1c66032c2ad82a282bf3b346b840658aba01920aec05b03de057206fc03101be00749ef83f91f7a4e944224065885e061c21881e50ab20ea41d982d9179a10dc0328115022603a4a3780e3069a32340b24065885e0ecc2e18065085e07940c3843107522f3421b82d9006211aca7f815e88d710bc0f2818708620ea45e6843705b24a7c0b544379ade298469a8e3b03dd10c61749082830f061c217c5c3014654742e285c30509101e03d82a285b731f44988f48851b5d4c139922d16164bda12ecc4d06ba2ed20dec17917ba06f2112cb9508e24e4c5d140ff86ba00da048c4110a720bec08b81d6806f00dc61f946d011e311404880ff0a72075c0518b6f04460d5c1468bec81ff11ac62180911856023c62280070fe61b6c3f687c3003251b401b8c3f187a51ec2c385f916de0d5c5f680ff03e6311c6208ca9144e097c32792b681ff51b401b8c3f08d6310c2fc85fd09550246a368091097630f2048cb6f011e311400387ed0f5a0064a36835717da51ec03b8557277e08542e68c40811f51eca368a73006e30fc048846b1886023c1d785cb17da30f42d285c1111e1b1c03b8c47089e31045fa8273219a14aa047c037187e02442e0888f130a51b4539846b188630ac3638c47098230e404785cb18762fb4ab382fb188254242a0892481233064048833709aa2612048c6c7006e30fc62394b7012208fca3682fb08d62dbc6218a7318321a5407f8c3d043610dc620854125ba07ec33b80f327be009207fc037151e30fa048c2fb183212f461c91091126306201bd5fb08d6310c01b85fb188202442438c3c806f52dcafd82fb006e311434580ff188e11ac0488c3d188608949b687ff1002200c3e187bb0db60974620840705b5097629d825c880f024461e8037188a03fc623868108d6158462185d70a6e) (q (ReplayFast.packedGroup 6 0x6fc5d88141038712f404541bf8282022c1ae82db038643d40df41c386ba024c06d814186ba05045df8009001e0d745d88141177e0ec425b8ba2837f131c5d1414186ba0024b1e835d14aa00240ef8c6105b616940a092f50fae1f543d6907706aa2d740df95ad04e65bf41138e63054106fe9df8470828300241ae81df18c218045e081410b82022c2fe84710a8217e452a82dd0c6e15342638ba306aa2d740f995cb05da08b4309824e82830d7400481df18c217f42388601178217e452a85a505ba18dc0a081f3295105062a681408337165c045415d844e173206dc4d50115002606d8c610d92002206dd48d01b606fc06d83551e9d036e004815d01b6175c00a819a834b01dc11582fb2d5e3d7c9d682cf02ea0dec861419b84fa036c9e480070fda1eb40c3c019277d057606d85d705b605743468aea82bb0d5457d40db81b64f242c495ce81b74f240ae81870016036c25f8cf0832f01dc0cd93b7032e0eb40458c711b9a0b3c2e8805d0caa1f3a06dc1870016069406d80972791069611881872792002c25f8c4883472dccb7e94a0830f4f240c38189899200da0c3c18702ba4f2400387ed00320c6c0c480db05d611c20c4cb5d060e301a06dc2db2792001c3f59077003219ec13982272dfa0a841b4821501b5061e1ab8c7482bb4f2400387eb20ee1a9400482db00ca2064b6886ff02763d3ca508b5d08e2211c29d81172bc104eea138014801300240e1813b030e068a09dc15d27920b6c09d81e5014631842ad8188830f04ec0ae93c905b607940518223000e1fac83b87f30db61fb43e180190cf658cc58493052c1a0da40c38357055608c419282fb29de32740d28aaa85570aac0e088b506e61d740ed4187a79204ec1ca8b7282bb05749e48009000e1fb43d6801908e24efc5df415d82764f24004801905b6061c0ae800b06ba315c62d8c490cfe41fa0c3d5432792318433d8009000e1fbc1ae835718ae316c5f885fd05f6061a09dc177001258e49e48b3b003204ecb19400980120c2413e431b86ba2efa184c2db2bc6509c7a7823186aa0d745ae40098a9a00f42a6823101160c6c10a82db17ea4f240038345057e1fcc36d84550612504c2fc87e500110d9e6d79379011508c618d82db042a2fd41a282bf02ee202c9e48385042a001c3f986db0fda00641b3821b16e62f04118835504e62d721b3ca55060e2a5a1a2ce4704362f1218dd3c905f3001c3f687ad0032155a175c30719a90b7e113839b0b990a0629d922d072e16b211cc5f90c020a0209dc13b04710b6e16d836529d90b6ea6f89f48527113c346426782b2045212dd001011508d6251825a844b086c54f41e381a607ba086c10d0c0617ec69141b99a2639f468a410d9a3e346a030c0612729022e086823520b608d44e6810d03721b1c5c985030d96078c5b582251716022c19b848f28ce146c16e8ffb06aa457c5f08aa516aa40d417d852d040a034c7ad42358116002cac3410d844a0e04a3381b9046a0b7c16d808b021a0be40f18267063504361ae8981037230a460e850101160d8c579810d139a1b2c149423586ba260404581b90b7a519c61482eb183a140414982352b0d0bae0dc82df0116561c133ca0728b2043413342df9302022c0dc847908f627343f182df0b7a519c149c35d05b6580c0f18981052630a434189f11846561c50383b528b10b7e0458479139a06e4447837685b7022c0dc853907560bac67342938372085498082da846b04344e6408b9302502404583a92ca2281c11a82f903c60ea4ac39467068a580c045835d0b4a0b7c1b3423583721b2c50385012b0e08d414985f903e65162149c3452c0651640f1829304e65bf4113829f06d21c621d4d587046a0d14b01808b03722e1c2808b6b06aa2d5450083a90d960ed62a088bd04e6089cb7e829f03c617e4a33836905a2169435843a996d628040dc86cb08e2022c5c39587068a580c0f1956717020a4c227438186ba30821a2c22507020d1421e9680868b08941c08b8b162206e419b808b044a0e045c586cb075226041ab8c01068a41c48568abe875306e4363822303720cdc112838117160ea4b3c82fb14b90ea61c0822503721b2c0458b8b157e0d5c1a28c00870306e42dc888f03722a3c4d281b9260214e42dc868b2cde0e04527874087030bf41da408b83721b1c045431bac061934a3386370b4a102c2e9408b8372022c11a85152c121c24a2c408b81160634503408bac06519c0dc808b172627bc36581e30b4a2dac1aa8b5505f605f41a8825f06be2b3c51a8471089e2fdc5c0408b85f2078c1ae8c29141e561ca2c8a350636022c611437789825a0218dc1b90d9628d40f1816118450b7e2278c2285b75294b014235aec6089650382f92b0e375c0f1946705be0d740dc85612b0e08944c0862b193e078ca338599046a308c18d846705b61a8483242358372078c11a85cf03ca119c81c82bb06ba0b6a1b3cc23183a559c60b431b83c6375cac381e52c0611a4227422593020c6c5c9831b04490d16a1383f286370be40f186012b0e0c6ca4887ff28b2281c3d694272c06514468285068637561c1b496fd28b10be636581b885bf2dac3008a2105ba0da451296fd05f6003423842db88a6305a149c5a528cd06560ca8fa083735a3c00387eb20ee1fb43d695871bae281c0dc968f28b2) (ReplayFast.packedGroup 6 0x146c08084712bc21762080c0f3003211cc10d835d060a29ec4748a7c812f097c17c8097000e0414079847b00120ee4025847d0fda1f0c3f5847908e6040429a843882034e4c238835d060a058433f866881e703cc17c80070fda1eb400c874681e7041424983b901e6012c3e6815d020a002c085897b1222131426c825d0116203440540f3800e1fb43d6801929f1025e079804b020a0ee400580970b42001c17d87ed0fe61fbc3d6879302024e740c482150f9a554468e8a2702d200243d885f92a5613f487b819e8203012c0c3804b020a0ee400580970202067e2d38c2c820319fc1dc804b0a9a040451a82de8203012c1da87cc812f04141dc800b012e12fc0b04097812e012c3648100812f025c025967e832f11ec105409781e604141dc800b012e006408283b904e60becb7e92dd06d241e42fc8dcd117a17cc3388b8e81e7012c07941898cf6067a080cc330201061e4ef8c30820b006400387ed0f5a53e40824149a47647e415141058772012c3e680070fde3d8417d815d020a0524238818709920624abf800883130bec00387ed0f8627a4a5a41878fda1f0c5ca9709096e00244f48b96820b04140a4c35d031104160488aca80970c3400c80070fda012cb7682b3075a024400387ed00320ee434c810502920854b7641498e221b32082c3b9075a024402580070fda0d5c0a487c300321a6407b81050af21b3410a89e504be00fc03b845f2d5e5bcc76483eb1b9a29e495b818682930eb402580070fda1e2c00c83b9032e0e6c0a480f70af208544f2803f04d610149f98dd506f62a3407f89d507f62cbc004440582f204420a4c077262e06a40ba8e3902ea05e403b93ad059e05221cdc3ad0096001c3f6801912f60e6c2bc80fd81fa03fa1cdc3ad00960d5c4bd821b09a229920cbc04b075a0d741b2803709a224a20c3c21b14d9012e0c3804b032e012c1dc8187080a054c048839b2a2910160c3804b07721b24200c40107370e6c1b496fd2901100625f8bbc832f1004a40404b8772061c34c81970d4a0e6c36683692dfa3d841dc854d0d32012a0cbc3b9030e153434c84c9080a1b345d7804b8096065a202c091075a42fa0c3c0070fda1eb40c384708803040400387f30db61fb43d68019077209cc17d93272aba0d444639145080241d45ff8cd10a62154410a829d05a2538c72e95148737001c3f5907700321b0488394bb0bf20e6a1fcc4f300110efe7c4800887733adc00c881f000e1fb43d683b92a5e572a1dcc4bf08650ed610a935a87532f2c1ae8c628737126c0044395a6ae00221c8c0df03490e160bc862c82c7058c2e64381803252521bbd3271b950d8e17d822304de41c4692434585f6107c995433d89220ee218dc35d02c10bd63658466857f10545a5429382b201720bbc36113a5058618486cb1d5a2dc41ab8bef05ea312c0bb8c4f18a20a4c6168a750b4a53f43d587bf063631542fe8161125600220bbcefb052616bc5f78273146a0afc5b882f51896314477d8293185a29d4aab81770b4a0b443eb8b7885eb3bec17a8ead284e332217acead189e314477d8293185a0c2417a85c7067a0024ab386c718a90cf64988b0a85eb33241498c2d18a2114c6278efb0612022c19e825d0a6e165c17a85fb1d5e1f5c2ee80090f860fac2ef825f029d0cf62dc96d10e110a4e77d829318960794756429394ea2dc418d8c5506120d5c1b1836502ee2fbc57c8a130fae01dc3658c510b4a113c1498c4f236a09cc6b087d905a2097432185f92e810c6e363830998a60c24186c4d301150c2662983090fda001a184cc530612261c756831b075a0c34625801916e21eb41b193bf15f239dc627431b98a60c34625801916e200dc0488c5513fa45ca186cc53061a31541d88090861b29d47808af916e2314c1ab836517de284c09d942718a2313c19e81d704b905de3d68177176e0972149c03110da31441498c4e86130c341848c4a861b2dc4756835717de04cc0eb825d16e2001c3f590770fda1f0c34c836315f2509c19c8c4f0cce0c6a184c69916e2314c75681330b122be400380190fda0c3462783090af20d5c07b8bef04e6089c602829e861b314c00387ed0f5a0064186939c8637397c62a430d86122dc20bbc30d18a605dc2d286cb18a105de10d835717de1e4c3d6939d06c6313c57c850504e615043c68c510bea31549bb83eb0cca0d949d8817714250c3610d835717de1eb42a685a9273a0d8c6278af90a0a09cc3c681f318a2315489c85f920f21ee41b482d116ed0c2610d8a7485d711cc27142db8d6a19da15dc30d0fed0aae6d681471eb509e6b7e827304f229a480b427da5e60afa127c08b05760d9422a845084630e4408f41df85aa0b7458c4177946a0022050c8c701410506267808a801305040bb808b001213544c44009828200240bb808b05b6077c87a84c7011d077e0a08177011612f462441bf898e022a0d1c2271ac105de0a0800905b606fc0bb8c590b8244a4447808f099626220bbc0090d96050462e81df18ae05dc0d18c2f08a61d120d1c2db001205040ef8c5714ee05dc3658c5d0bb62bec30086811d4a4db41b485a5089e068c62d41df8012003c0dfc009037e0ec40a08c49096e023a0dfc27d02ee050400481bf066e1b2c624877714ee317428187d918b106fe0a0898902821304624414186ba))) (q (ReplayFast.packedGroup 6 0x43c020838f04d6046c3b081a5096e1e4c3e18189033227a4a65800880f7071c01a82e705d208dc056837d1c720b441b481e30276001c0a8804100f6162c1ae80b5006e12dc2c983091c8a09c20a8c2fb04e612946e692dd0bda17ca03dc13b000e043c020835d020a02d410d8235147608bc1388cef0c2a54c201ac23700f60ce403d8035053e0d1c9a081b8806b0de41be807b06260c540dc8035000e071c0388227033a01dc0f8810f008248fc0ad826f02a25a1428c83e90b16192c0dd84fd208a073a0a8ce23077900d60e38035027607bc0638d61002900d6032807b038e055406a81f103de055c0a881e50f061b24142838715262f7416493bb062a06744988b2115ae00d42c081cf1fae09c203dc07b046d055635c865e80f706e41bc81d7038e055403d81f12cda031c3648d61053e0d0c09d8041044a06342bd84a11ec64f0a0c6c10f031a18dc00e95ed00120ef41e581a3039e1a5c5a84197832e061a0d1d02f206a36b471583ef07da009c148407b8346075c0e381e70d9204ec17d8225021e010413582b3285a0024a8b81cf205e0fb403d42b3800e13f4534865f0b160ef40ddc1bb04e22c1413ec10306ba0412135c38d101105560eb82fb02aa089603380df2cf905560e380cd0d9246a464b82fb0276001c0aa916d03ae09f41de826b0b7e09c4399864b0a5e067491f925b04de4e4408b80030a4a0894019426b8cbe0eec1cc85f914d2129430a9223030612bc969971f04d509f6020827d1409075e0e380d503de075c09d82b3058a08ac14e819d24b50ace0e380d503de075c364813b0f06388c24f8d17077a010413985f283af1b240eb81c7070e0b2432b88a50501075e0e380d503de1e0c3648387259a360c16493ad053a46548508ccb002609c20d9c1b90083002c0208077046e00c428d801d2d5e0b3c638419786ba0622020c2370082043c00385350566002c17d81970012073c23b81b306ba04140c381d70d064e5c92f8795060a1ebc2aa41b38012043c0d9810303121e5c3cc868307da1f0440286af263a178a159c00b03320d7418440419d9e0102087c9df021d001e00383e28473001c11c4281800e32c20d9c007036509c60038bd884d7001c4a44237800e2fea119c00715b9082e0038c7a83f7001c8a441db800e2b7a0ebc00718bd073e00389ba8383001caff41b9800e54720cfc00709b506660038bba8313001c5ce4187800e30d20a9c00716f9046e0038bac821f001c63b410b800e2b22082c00718fd040e0038be68203001c57040f5800e27fa079c00714bd02d60038a8081470d1ca85404bacce002201ec10d0371006623d8008800f03cc00c80b5007a07940518223000e012a079c4c9000e52c2025c3b1154e066201ec04b000e28ca00cc81f000f006407986c9000e1a648a2803d023632a2079c0b5003203d4081810f284e03cc68183af0201040e00c8007016a042c17d8273044e4b74993955d1ac205e4081876b0c1e282a081c7e519a103d607a804b06a503d605a800700321a64a13881901ea046c8438825059a235205ac0192b7a04140a987cd0206280c05a4153830e0412083d3d32136463205ad5bd0032012c05a84bf1766054c2648ba4816b0064ade80b5020e0194b6892c52902040c0e78400820f02d400c95bd000e0fcca4040b5816a0062048c091168e0b7457f409185aa0b5c6374007800e0bec0ed40078312070415a80910312006434a85410cee5cac36483eb08e6001c3f687930096067c08381d70011076e02581891465070600c80910312012c0e08b170a821a5423e867683af256c27041c1803202442a086950cee062434c819f075a296c138846d05dd067e0258b16812300640cf85412eba024413881168123006404886991df21b320cfc0190a825d749e186950cee11cc00c85410012024400381890096242c8634199811613644bd418983ae147418640d985da036207ad10f155903b600f802112a100660768699003203d471e80151d9e3d8207ac0ed0032010471e40ed81da54f2050cc7317b5006600c8104812f189c004401981da012c9c580970142006402580f5064a277a00cc67b0142001c3f590770fe61b6c0258019012e319445c8c67073e58349828b0905a607040ed875d06e60d540258e908217012c87740a181da042c0508189000e0bec3f59077033e0664004943902fa0da49708b5e833f012c9c541998fde012c280823729e254fc0cc800b197a0fb467b419999b60fb465a418985f60e42085c04b06b103b604880ed1c79041602589f68143012c51940979d3e0414b2f8097284e02848a2832e820b03b426480a101222a82050c0972cbe0414264810b0142006400a91731c8e1fcc36d81990312161c186819f0a4e58320cfca9d075a2a420c4c1052cbe025c08580a1002a391c26486a5002217f40c44199acbe025c082810b014200648b987eb20ee005472384c90d4a0e04584801103130d1454e410b8992025c082965f001214040c480150702391c2fe84d302162a720c4c53b1b1607ec2698199011504160828097030f134c1d7808a82170ec40454105812e028c681965f061a272434680f3020308cc14040f382fa483a04bcd8100970be410a80f30772041404b866d009611ec33a847d229a006423c8671053a0be452d895d0ffa41c436486590ca6) (q (ReplayFast.packedGroup 6 0x5894105418b8bf6082a06fc14b02b5007636580311bf2147c364818b00ee08ac0c680df003a0c0c7618ec9150e37520c6c077045607947af8429015205d422f81a91baa325c36a418b8d9600c46fc86c9036505ce6e38dc11ad9053e0a78f691eee068c6bb414f829e06f40458d7a829f35cc0d28f6c821738a47fc828f1f35040681a84df1e45005608080150d96081200ac1010d96005408581010d0e05cc59c814f1c1a19da0b9c3a3074e119a085c0150b16042a0a7c58b002a042c0a780150202162c85586cb075a38148cc8493031605cc04f844529d6160c40791db0622250417982a3103d062e2c5888e82e70054080814f0d960eb4249937f074646645ff90cf054638f20a7c1730886040400a86870d8e1b2c66b846715fa148c0b183a723da11e4971814f260d05ce08081730d96411a0b9c18d02e6162c447810082e7062c0b9418d820212b484786cb031a2bf41df81e3044a068c7b384df1df908966b284df1ae906360c58cd7031a5be400f80e51409078e6bc81a31ed50636080818b19ae0e2c57e83f90d8e5ada0a7c14f0bc905ce497817303f1062e365810082170bbc52d410183720054080858b05de202a080c101000e062c140410190ca00560f18271002a02d4364810b046606341d88006816b078c1028d2a802b078c13880150202063405a4101876200540f18271000e164c05a401583c61a941ae801506be0402102c3b11fdd078e0f1858b111e422c10286cb044a066c72383b10b26145c2608cf8844b162c0f1888f2116081412e86cb09822712102c58b0d16248423c800b09621b2c17683171c8e2c7c9108d7c83c7078c2d281e78b1a276a0f1c1e307620ea42cc8d8083c718dc0be84670766179a0edc0190925066e0cd818d1c8d07661e5845680a30f2c028404d87960132029c3cb00a5067e1e5819e83af0f2c1e141cf87960f020e6c3cb078d022e1e7808a838f0f3404541bd87a2022a0ddc3d5011506961ee808a83470f5c045419987b2022a0cbc3d3011506362cf808a831716ac045418988aa022a0c2c3db0115060e1ef808a82fb16c404541738b46022a0b2c4dd0915058e26e852082bb13740c5400989ea00220adc4f70011055627c800882a713ec004415189da00220a7c1850011052e0be80088237122400441038902002207aca57193103ce17d8204811311ec04440ad88220d8a047c399067902360b28cde811311e46e840818592060a008c6a5002101ee3888ee080cf02ac586403383720054040807b00ce143c019407b802a020403d808902360234a2e94570372023c36b9516811f59f41d0845908c2326c5e68a7906fd023601980898102002c1d695e8810301ec08780150d920b940c48081000e114c044808d0bf2023c00480ad0016066427f82e2815b0624087800907da0b94229811b08ea12dc20d81990efa1de43d78791277e13842c5879a811f005451381b8811b005436482e5031201ec0878081000e0234ac287c90f021f2a046c015031201ec08783eb07da00240a9836101ea207435d942c8113005436482e50312114c03d810f0102001c13885fb05e1020604082710112002caf54089823600cc28e81be8103062407980150d920b9403d810f0b3217ec654825f0112579200ac06105ca08dc00a807b046d018631b86cc802b06e4018931904be00c4040881d00121b240d9811b021e0054003853502064fcc0d2816900c20622040c0310d92007476193f280f709cc03d82e5006206e446193af069e11240ba876b2c0a129203dc1b9010201ec1f583851aa502060a98081228a040a040c7d7284e001c139823925ea03ca03dc07b00121eb43c98081020627040cc800b02364ad40b483f08103509c003878d02c65c1c138407b946a06e2034c4fd0a020e52033c3a708f6144c033801f060209bc675837f05b6081c3f84067837a1aec6604065a0063c6426f9006808f392c04740418f9e022a01ad3d300ba052c0d540318d9200c40d980310016010436480351df209c41bd82fb06a2011c0b480070a6601946b085cd05d21dac9c7821504f212942f983eb081200240e784e51fae1e542c5935e80cb0104018803505f60d4411397511f9a0a640328185011a35446578201062a192c45281da80cb010401a82272ea20bec023837b292d00d603381b8806306e4018803502b900c60208035053a0a8403482e705d200c408786c900ca00241bd923f02d207ec0cb83ed0101019671981b902e6053a01ac6c9006201041b4803500f60194146407b84fa3be41388007042a14cc2aa81b90f5628d483b8b85001100d600a81b9006a05f492d4035806208540878015000e002401a816903f6065c23a907c806b010401a835080e30c0c77a4035802a0c0411440318062010401a81b91baa4eb40e6865d044901060208295068e00d40564041837201ec038804080f70d1c01a807a808309cc00a86c900820ef2056c1a7037101ee6ea81b880e306e403d8273021e0054003826f068e0b1412f836904520a8c03886c906f638cc711865f0bf229a430a965b208a09c43e287c100121ebc4018b850466208a03dc273002a09bc11481b904e60b14364837b0b160054003810f1c463d3432581bb09fa0074226403580f6071c01a82e705d208dc17d837d05a207641b481e302760544003810302a6) (ReplayFast.packedGroup 6 0x94c12a82491ff236ac95880028043001c3658007005e1ddc00386c7000e00840178053206e171c866822d050602c424a8101206a409425994f5087608a40e5810303ea080c100815d1fc2000c19d9067055e45e43a19157039e07341c9856b205a5d3481c4101800e00bc34484950b8e0084761902d045a0a0c010802f204a10d41c98229039e07d4101820121761da47f080031fce454c15794d28163001c0178053206e171c010868b016240d45598151244102c60588499204902c6003802f00a640dc2e3822d042a09740588ff91cce001c0b0868b05ba38c42538a5306ae23bc17d8a6681633e9c9c7903900c7018c0014053800e162c2854021800e0084029888e80db391c74f81e7094d014e003802f0d96171c0298f9b01620bb44d48ff9148a01b410e40b1800e014c01786c70eee1b2c0588fe12722000c070810b023240e43158749104e4c0c1398d83020251ac0a94119800e3f8401786c71c621b2c7238777002218041398a6a8217001c01786c71c621ddc365826d058e004481c40e19f360914201827f1ff102c6029802f01620384076c00307ca100a070c00700a600bc3bb86cb20e102c60038053005e1ddc36580b120e2000a058c02f00a63e6c09681710dba01441f28daa80a300ac0284053800e00bc2e3812d24464334116816b004a07d410182011fc2000c0708dab016205c436e8053135e02ec71482991ff103861f2802e8163001c141802f0d8e1b2c791812d1b5628647fc8aa5053245ec714901f0162009c13091b300990086003802f025a024c05f82270216038401085c90b8e03b410d925b1f3503b609680bf137e270c20b89bd1ff218047d39038804300840708007206e04b405f802f0d96083c585851681c3042c17d80070d0e00bc2e08f23044e24840a1812d02160cec1a680ed0ce216141918ed701c206dc6a681188043001c0858227005e0c0c01085c11242050c1a6811b01db00240aa844703f90086003810b0606008400f8227005e04b434580ed0d96050c107811b25ba19dc2a585c70d45051600382ff003e1a2c12183312d3a59d2085c12d12f5041e3638e30805f001c01786cb151e05149e981070eb6001c0178a8f028a041c9e990ab0d960bb47fc810b037e070c594800b1481041e083822c828b36ac0dd9024805f40940dd8dab27a6001c0cb81bb1b561b1c3658e2900b640dc93f8ff9013a33a42e79039035a1574147802f00064e441609087023e1b6415f8010828704b4105817a827f1404718412d828636ac09681471eb104b60a18dab026604fc12f800b025a05140888e8284bf04fc0a18dab27b2097a09fc13f0287480c7ac8133027a050c76b8e8301c63764005811084bf0514741420f841e306a11ec00b0386118a11cd38d1a620a6a0bfc0070d96047c0bf42379b1206ec7d442358032002c9108234830f001c00c86cb21e6002c34e81870b66157411ad38d0469061e00380190d9643cc0059221046a4e34638880b19062d3c2e790130a8605540c3834921f108d66e582a102760374004423381b6070c4db4231991e2632117c1c71a79088e1e2822284571a04341825c844b057424280eb0969022e0b9822b01160892115cdbb1b6e137c6b442278d8e001a112c0311ad5088e0f681f91791082e280967a810f13fc25b8a1b20790196176808714820192104c6cb000d081600385c1184907ee7b684991ef5078e1768f9304623ec20eac00707620bd20a4c1590291074614980408383413c0dd8dc28373391c10d8c12836700640aa83b315f906365e6882e831704ec1c641878032002c0b1962d1c3d05ee559903482df1574020416380320fe209dc0a72209001e00381b8822f07540b1410f874e16f42dc85c10d42043c249880d004a388464180e7219a038c02e81ed223a07445f08374821f1a8436385bd001616e42e086870ce219d423f808f14b6043c08b895d05b23aac134911b02ce4fdc39041178cea296c2e085b9011e19c4343811704f60cb208bc5b90b82041c00c847f0cea1a1c08b81670e4204849fb80770065045e005911a821f0b84104823d1b950416672955681bf040450a81bd204e3c8426f9022817313fc12e406183da103a025cd4f1d36068c7474033803e0c0486d82032aaa5be2018cdbf09be370a016cf751ee2137c77f400b80164b8c34b84792e6200b4084881f1c7a0bec4174007800e08da00ec6710ce622c40aa40078382001c34882fb234a001c1be8ca904de3272003c00702960072003c007003b007401893f2803b018410540078d9a05a400e818d006200cc0258007020a043c29a80df0f2e1f0405c9392820b00c4b7e40df87da4b3a038c27300e219042fc8a0a806704141ae80328097012c09d86cc809700cc09d81e5284e012c06f81170d220bec654952b04be05bc1388b63068a498a0b7c5f9021e14dc2ef820b06ba1f240c3818b0f020fb4168957108390406080902c822f045c13a9326822f088c0b7853905f60df41a28117193a0e9458d416f8446090c34882fb19520df418c833502de26cc14b817a81bf04ec27e8033284e043c0f281b301be0fb410581fb24ba1e5c3bf87ca8367509c1d586bb0a3e320a0c6c03301bf0d740c3404ba84e07940a5804b0d760d3433a961902a9012e0a580df009600241ce816a8317062c14487c30fae)))) (q (q (ReplayFast.packedGroup 6 0x40c21480451d76207a021c03100860ecc104800b01aa0334113809f013a551411e80490a02076c1df816324f2513c13b9086809307040c281c71b75010e01882090b9d00c606380f12ebe20340478120805f08bc69e81bb0cb500b602589cb14990026004802100da07440244009804202c4004804901fe0082004c049092200bc0248057233e00b40108159017e483400582271c62128409e8f691eea12740b0850106aa0024533814b02ed00be010804900ae05648fc919f005a02fc0058dd924760ec475889230212202c4ec80230922212411c89fb1d7900b60218049005a018c01783ad0062357c02880651aed00c60058021029a038c187868f239a5db44ec80a91ad60efc01893df01090196246813d1b7212740cf878f0e0e04aa028cd9100a200840ab89d9041235646cf82451b0a0224910402f8092010c028802102b248ec8fc871f005a0084024815913b2018c0058dd911e60cd490691f9233e48ec0218051005e0194113810f129d019603283e507ed043e40581a71972028c14d868c80cb3a8c49783e503d1018e024802101fe015e058802080a7132c01b402f8b16104c0298062805b012402180510042476c0178159241a48ec8fc809d005a099c08889d9299a5934b398311048632743a7829b103d00b60108049005e48340ac91f9013e027402b923b233e010c02891db00160eb46ec83110412043c9c882432e260a6c00f8023003257d43e8815d010a089c016923900ca05247d5805593f601520a4c00b041627ec53786a91f5d043e024802102b2476c11f880b14b605241e48bff1c7900be024804300a200848ed8d85005e367c129806d1b8900be028802123b6361415e80e1062e08246af90951aee04f40178092800f043c003400f801e001a090c121000d05463908006828f2a3c00341438ebe001a09fce0b000d04e66a18006826f1ddc0034135911e001a096c921000d046e9d08006823342ac00341178d16001a085c689000d041e343800681e316e400340ed8b82001a074c5c7000d039e351800680a3001c2e383b101da014400386cb01ce37146c282531b3e0af417682592da24c044d640e78042483404e81590222593407480e7183d03b600380210762171c07680f101ff056428840f19b8a36441268d9e81db008491d83e881c30cdc00340bb84120bb2015c24b017600ac0788a1c8087008402180b180da0fa2028c0070402476c2ad83a500a21a1cb398ae680a3001c100830b0d1659ca024c00700a2012202fc5451245012e1ae89ce80933a6c02f8007020e02c405f804b0996012202fc05f01c239fa02fc24d04ae094c73a8d4f002e39ba025c0070096002c1d881db0d96017c74d86c715663a6427f80ed01fe169409f40ff8a02341a076c50119f9012e0038021009603b207dc55d2e91012e2c5804b000e008419b805c81c303ec1f480e081f7001c01080cf066e44ca070d09b0095012607f80070042012419b809301f651e407080da81db1a8474d406f9bc6147a02fc00700a31a84010404980420c4c085805101f601240a594b08093001c03780fb06d2008419b809309822e8401b81e1062203b4024809f2cda2e9c199820500bd03ee0038021066e132c049405180de51e4058809303da03ec4f6947500a1042e058810b00de024c0f684c1022d03ee0ee80fb1cd1045e04983331d4647e47348eff1d62063c0e283550ae9042e03780b10126130408580ed022e227c00441178cea040cae68cf481db1a94280811701d9042eb36926d066503b674c8eed026a04dc7ba8ce31b8502c60038337004101be003802100de008405884c101d90406592803681db001c189836901b6132c01b8ba10d962eac5288311144208145d340b1816204cc08a80db099603862608ba1008f001c3658bab006e294400782dd174a169402394b12dfa4fcc324847102d2052c3ea85fd0cc502c6003802100df0cdc049406d8d42001a031c24d1f0901460288eb080a700840298fd304aa094c6c8923b0825014e0108249048e09146e2923b2031014609c813d1cd100be10d80b68043001c01780530b8e170410480211f361b1c028806d00de40e4058821b1a32348c635803d05ba018a058c00700de40e401780530d8e01b402885c104122f6c5f28b7f0bf60b7423880639ff236cc031406d800e014401786c700a6170410480211f3602c410d80ed01c201b481c40ed800e00bc02985c7041200847cd82ed135220ac7fc40e1800e082401780530b8200847cd80510162086c89785f91b9a03b4003802f00a61704010801a8163001c028802f0d8e014c2e385c1041200847cd806f207200f40588755179e319c5a18dcd01c23fe471b82450372000c1b6966b203d0386003802f00a6171c10480b100423e6c3aa8b43179e17046d98357000606e407083768163001c81c802f00a6171c2e0820900423e6c3008bcb18c6085c16e8b411ff20d5c8af8c110b9a22f49d7867312b101be0038051005e1b1c02985c1041200847cd806d8c563e9c7fc8245000606d4106833e80a3001c017820900a617040108e9f050641c400183e5000e40940108f9b03ee0824723802f00a617040968dab0056014436e86df226a1b4c037821f04420bc46f44053800e0824010802f0d8e40dc49080530eee1a8c036866b0abd014e10480211f36) (q (ReplayFast.packedGroup 6 0x490c0488209044e18ac87f8021010a03a41148203040e3342048c2271c6201ae001806b00f901361138e31004241642338e05026e43fc02680431266000c01883e700fa0284035c06b0ad65002011c467026e4164037801f0ad60fac011849904b9013607480308087089c116816d02fd00ee12e84b71435009e2fc842d07d6001c09b8209044e3fec061863d055a391c01d80032722009c4678fe30be6038c699891929d20dbc1b682d50706454c132403b8c7a391c2b2824b20760f946d64023800e04dc1048227270638147fd90ff207a009c0118002804f40f47fd8227272224cc9c288cf0be6047c7ce912f0022085c15f40238aca0f8481d401f80de00ec00381370412089c06280cb003e4e0c702906d205e034c68b8859087e0ab405780d101aa38ac1558dad019e009c02686dd22ce0dc41ff81b1035e408476c80a32a0a0c8c7f1833b12fe000a00fc227000e082409b806f018a032c0108091003e000c154802301a6128402190330316111c06785230182074c76d40d3a07a40bc9e788270009008e1138007041204dc00f813b207a40bc413974d022e4e6419680e705fa03a4aab881e803f089c00f813b059640f200fc13727220824121801f0046045c073807f195e40ccb05903c812300841138007041204dc03780c5019618f472380d301ae000c07189330122290424e80de81c704ec164902081af18f42b58bd681a7001c09b80210a5a033c104863d1c8e089c1b480d3093a037c0488c6f1a5a035c1b68c15022e4e6206fc007026e008429680cf0c7a17e410482270ac615ac001939101ae0364250813b0392062c0f893851f3217cc09f821d0219036681d80e9045a187c10e8f9c81af001c09b8227126604eca57902f1db2048c11d8b1c81a70da42fc825d1482341c6068603275e3402067c2271eb63d5c09d8447019b07f429181d30285032e7fb8ffb088e12849c1818b008607f429180211e963ffc7f981d30572030476540c58412004c7fb85270042110466685291e95004e003813700de126412e82091482012c09b8209044e381487f893307c2004a037c00700de008410482272706409c2948f552c8a0f8409a406f9fea001c104822700de18fc31e9029205603b40218527204d01be7fa80c3000e0824113852d0a4e3d5481384a115665514145818b085629848159023026e01bc0ec8cc50f0a1dd41fa8603198d01be81184191c4a06840ce81db02aa19b41cc80e701d20eea003c007211e016c01080cd0a5a01ba003c209000e026e12d822708ce108421380c50386036c04d825d0336032c2e78559050e17bc64385fb205606ec6d840cba06238b481488711b5d03161d980b50b9e0d9a04dc1c3037e333a003c227028e046404d8e47010a008466b84672d6e001c062409b8232051c1138007010a008466b96b70136119c062c427054603146d382511fe903160dd8dad1b361264520409b844e02140108cd72d6e38c40588427054603140dd8dad0136366a062cff50136409a058c18908ce0082003d223076e08b40039748815b087430f409b8a06290203fc227272206d4165820d000901ce08589e1213e12ca028c1bf19d9010e09d93028067335cb5b846f08820fe2017c02900b60144019820900860bb4014805b0aba00bc74f40438066089c014805b0a7e008c00f82092da211940788b3904262e64134862b05e600bc0398043004101ce03696d08067582420682270052016c15380f10a7e082419f80ad0d1a01cc0638c95006501ce15380f1056d00ce014805b0412008c59b88d500c6515406595228053082401480cf00660314167805d01a2008411380cf00e601fc0e38ff480ff070c5204073822e04a44f0406f838e3d52031c02300dd00ce036813500b900c608b80e680530824039802904ee007c3f28063013a02c2014c03300c608242e7820900e602b41048029013601cc018868d0766119c03f4065803e1f9413b85f08053082401980630b9e007c6568033013601cc0318031013e027401196090aba0194210822700da0604319874b0d1a044c6ef80d3032603e401440d3817e05042414065806658240188065019701b4063c0211bbe0624111409b8412018c01980730b9e02b41764085830a071c6d34033841200cc23380408067007c04283b300e65b446568063044e027c04e82090c663aec3468a31006604d408d81031349021603180730062026c00f975f0016010406b80cb002a0b3c08b813501ce08b415b81311afa13bc05f40738412021409a8063010a089c0398041129e00c404d801f0262031cbaf80b509de25ea063c023022e2ce44a34073801601ccbaf408580c6021410480730b9d0216031808504120ecc2e740b1844e3342042c2090016008c59c8117003e486c65680851d42076a042c01f013e008c233921b195a2ce408b8031013605743e8871701be01240708ea10d0a2cb4113820a80e71034b0440658412079403980d880c708fc0118b3905de03c400f880f020e00c40318677011e01946f5815080cb01b47be406385de03c4005975e80af18c43784031819a0354018804080a305bc367403181aa0334113809f00625514024806d0097149c01040439c6200440c28db0806300c4113809f013a0354021975f041218cc2ae801f195a582406380d30046042c1518b390cee) (ReplayFast.packedGroup 6 0x377a008c117003600040168137045600d41b486af0ffe089c0128d83013e039c074858b0412009c22c801104f224d2013c117041200948af809f01ce00b407481370b16000400b80030036089c011801f0042009c13c8011802200f43f4912e806b045c104802522be02ac073802d01d2005c000939928d6025418f91430bde00be1f583fd003d009608b80e7005a00bc1f08024805f00b408b83e501cd009608b80170002089c01c802f004a04ec29181fd01ea43b2017c11701ce00b407481370412005c11392110e9251ac18f40258072045c073802d01d2005c0128dcd2aae09ccb2f82292485009601c8021022e039c01680e9026e082400b80010036089c017802528d60da402180190076391c25380350e62097201dc02d026e082400080170006089c03e806b0075010e0008017022e0824016813701ce03a401c8021005e00947be879f024e51ac1b4813301de006c115858b0006089c0228165075a0224693801f1bd60b3c3ee8a8b142a0a9405e8f83007e01f403580b9004d00fe72384a710c642ca012c11721ce0c7c9c68024805f00b409b8209002e000c1d18399072e00bc1fc40398002089c1048aa50a4600b409b8fa70042005c00180c3000200b409b825d0036005c08b8b6127320bec4ac8369151a39c40d381692092052a01ac02d026e005c001801b0a0612dca0b8a9a805f00041138527010e505c12e402d800200b484d8006805b00a40008209013500a6104811901da014408c80ed0002001a00bc017041200a4552915f237d00a600b8029022e039c000810501d2001a014c1170412039c000939111a203b400340178002045c0738209002e4e440768007154a457c9588042802f0a8414f8017154a457c374938f004203b40424001805a00041048227001604b4085801b18f200e401f8029026e04e403f86f9270a090c338867502060cfc01a917125be434411285012c9a06545a682411d0900a601f8029028e08b40264029807e00e463c802d000204b4104810b0016089c9c882430b9e00a40179087213e00d48b896d701b625ea026c03f000204b410482270aee15cc11f804d004201cc1908d20809b051c17681c720563fd47cb863d015900fe01c8001025a082402680ed007e47f408e404da70a41c201fc209005a000401f915f00871ba412d403f80160824000812d01f641c40a383bd005a0a8c01f8075084e07bc063403998f2000408582bd16060b0c190803905c20a7201cc00105864c9c40f4035a7220b24040831d22220e1c081907106a21a34b7c402d825e042c444834080030004444812f0c710006096803507ca00d409c80430002490c9118039006a04e402180012486433402d8209001604440268069044601dc01681aa80d300d409c806917e604e400584cb17f102362658ba480d30004034801a809b002c104804d0b6a132c74a404d800200d409b812d00360134034c08d0fb2010c0009243001600d409c90cd0222085402d8137025a162c113810b003639c45b08b4d2732052c0b48369014647fc175831e809b04e40058bf90272162c04684cb137a268c229972c80732ce4884402d859e02640f84001806a04dc4ed82091c8e016c14180350272010c096858b003618046c0804d005a08546f68ab100720e24000402d809a00b401f82630c021f5c3ff858729220e24538405b806a04e4021822d20a500d61048227025a042c03493d3211e016c02e9795004200a44f08035024a2c74214824e80d304b4005804301f6490c1048e47010a02c4010842705463a7a021c209008601465f0802121360212021c20900862dec021820922be002c113805101e6356411180c92d7d010e034804305a2006c98887d520ee540c046c4fd0a02040c9dc406980860b44096858b0412006c723804d8c02190c3ea90772cbe00b403495028087002c113813700862e9c2658051009d010e09b835d001600dc11384cb00a2263200dc2270036010c1048137154a457c176804d011a002c02895fd0123132c67d408da37e34e2033c35d009d0146ae290ad22f501360188043026e089c0508209044e3d1c0218209044e162c00d82d11c62019c0288bbd096e2ebc1d6804d08a62e7a033c04301d208241138cfd096e02341d6804d08a6330a028c21b28a21eb43eb864906ba0302021c01b044e08245f081c300420624028800b1a0d006e113801b023203b4003800b037e33ea00dc227014200c405780e9008608241138e310036000c04880ab014e027403383e7004244cc062829d0e922adc2be95c50656091409d916d29b103161138003022e379c055922310922ce4a359109242207f4061c527282d019e05780e9008608241138e310036000c048924300d64334163862b00ce01341d693ad022635bc0b3893702bd019e86682270fca019c1f58043044e38c406193ad1ade14b40af40c3a4460eec005801e815f082404880ab013a02bc042846f0041006e104809105964e44055809d044e08ec062846f0186008408f8085002e006a062c0e9020a010a061c2271ffe173c00388250185024611380911266090c9c2820d022e039c104807f067e047c7ff8f8b02da03a400380c3801606fc50d4091806202441f280ae8183058425b8453006e0eb461b40afa7a602bc11382a32b5502be104855d0b9d02461138e31114a))) (q (ReplayFast.packedGroup 6 0x16000801500460024003800500165bf41b484cb0201002e00080050036000400280090016132c5d3400b801600142388009004644bc00a82fb001a0b7400840238002089c048401d89962eba004c001000a002400dc4cb14a10026002800b01b600440f0801f05ba00242d2801980021304265808d001e2e82004c0010266001c00a800b000a39ac7a8811503d6002484b845309962e5200ac00100390046000805280170004002802e800f000426595fa800b00041ae8052800300941048017005a0eb402e800121ae0102000c017005a0eb4005800101b619ba000c02d002e0eb4113800b0466001c0028007041200b41d683a7002e017401283b3044e045c005808f167219dc0008f870c8a2ffc072801102762acc250879d05e606cc0308027029e0b740fc40118032005c01683ad00ba00941d9820900462bf400a4001822e009401683b3075a001c0479221002e01741138209001600045f08cd7016a109cb5b823703f60a8c00d4007841200b41d6801700ba00941d982270016076c2498ab314b619c423f80110082335c05a8afd084e06acb7c8006802300946f04005802e00b41d6805d0766002c008822d1352001400c8025044e082428481e30306361a00cc209005a0eb400b805d004a0ecc0b18afd0081001600b802d075a0174113820900162acc2508a4b0032329c0024011802e00b41d6805d004a0ecc11382090016004409d8ab30942427c52582f300323b1c0a7800500be13ba008c033005a0ecc00b8227022e08240188209005a0eb401981170766488400b805d0a1200445f080228023017401282a3084a037421380108067005c7264031877e058c11a8b8e805b00b401882090016399a016c4c10062005c1138209009e0d7401640318066130400b8227009e554c0188017017e169419380330d0600d44c182310a06114c86f89f112f63b9c2fc81f3131d00d600b80b28067005c113800b02c200d40198066806b05841138da08067002c0b080310066294c5cb81e10b4a0b74229835b06c20d543f087df13e62d6c3b187a505f60e3c85380968067002c18d40318062002c7498017044e130405b804e8063005c01283b100ba0754020402f89962eaa016c017132100060e88000805708640004029856e000200ac015000d00960368000804713fc024400782e606ec003401f800201b400f40118116004483181a3209d00860f284a91dbd007e000801f041203846ac81ed004a000401180e103da008400182092c8a0fa2011c0010042041c07081ed0412356400f80250576498a010c00101c259b40f682091ab2007c0118021004b079476340218412383411380250042124a012c47d06d5008e000801f020e082407081ed1c1a59b4a578227075a23cc33b8a5b08fa015a00fc107004a005c0f68e0d00460eb4479801f1c9a19da011c0230049009e01390190306367a013c1850332368a012c025037e57ea012c001020e03840f6800305760bbc1f480d5234a49cc64e881e8047000407081ed00460bbc6384023800203840f68e0d003e0086000811705763a8200fc4932c2a0674090401d899652c200dc00101c2015200cc00b03b6006401980f70011005e0708000802712dc01b4011811606f40d28007a096415426f8f2c800b06244c84003a3f214448a54001805a08241138007005200140018001006203a41f3822d002601fc74f80110326005c00d8f97093a1264613869f1f39006e3aa8566802f00a4001801b0c0227aa009c003005a00c4074822d000a0f9c8298007800602ea002c00300020014104811901da0bb40034005800a00b2008c003045a0bb4000805914823e2a002c003022e039c074822d0b1608241768021000a149c0088ffb01b2004c7ce83ad1352114c0ef8a3c8027000c0008a41022e039c25b96410e5d0046000822702760332002c0031c7a02ac001811701ce03a41168209044e0bb4000801105f6004c00b807f08960cb465c801d107a19dc6ee80051a4e028c0ad839902c9007617d81170412039c03f83310ce217a42a3835101d6063200bc2fb0156045c000822700ca090c196844d0bde17cc55980a30039004e000802e802302ac00182ed00020044108859507d6007a008c2271b06045c073800300fe1124a3580950651000e000801b044e005c08b800301ce08242c5802d026e03a41158025015210ac8af80110bf21114225862b0042004c00f806f0726149c3558ffb0ffe200415487ad0046125c01386b9065a0bdc3e3856903fe020c0eb40279b1638dc2a4822880470e4c12e81cf0ad21dbc8908a1d0aa63a4a009c1170412089c0168137002218ac0128449088a02a404f80ab01ce005c00083ad2cfa10a41f283a103de377c59c9695066205140758078802300940168011002611640254013802213f4104802522be000400b8003003e004c1f58fff00461132008c0250152027c08b80e7005a03a409b80170002089c01a8d8305f60cc4008903d0886111c5598279229e009c0158d2703b6061c00c8e068057045c073802d01d2009404f8227006a360c008903d04f2110c2238001026e005c17d83310152453c013802107ca045c104802522be3ffc01a83690036000401681370456039c074858b002e000c113803b1b6200ac01f4027804a027c016811701ce0eb4b3e83e5192a) (q (ReplayFast.packedGroup 3 0x3722000c0010025001e0018ee6800b000c773800100120014001800700423754202897a801300040018009000a089c04980bf001600dc4ca898b1306169418387d712f63b9c229960f00e2263a005c003016500260018e94800f01dc98b807b03523014a57966d219a0b3c04c8d34800b000c04983650322000e000800301fa0012001c0010012001c0018369044e132c01b8bab175e0db45ac82fb00c60d2c1a6827502f205d406d804708a62e5454295a0800f000400340098002132c2608ba08007000401780010006001e265947880070004113801d0002001407b81330996036c00c810114a2000c00f85a50055) (ReplayFast.packedGroup 1 0x209004a005c001809306ba001c1138003000a26444bd8995017e0bec052898f0bfa00040b082b1001e00a44c6862b02fa01747ec800d0496)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39529 : (runProg 6 (evenMask 217) (s39529,get4 s39529 0) p39529).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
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
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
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
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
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
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h44 h48 h64 h66 h69 h84 h90 h91 h96 h98 h99 h108 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u94 := (R u30 Z1500 30)
  have u34 := (R u98 Z1712 98)
  have u112 := (R u48 Z2454 48)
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
  have good : Claims4 f s39529 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3883,(R Z7698 u99 99),(R u1 Z4 1)⟩,⟨(R u65 Z840 65),(R Z4951 u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1903,Z5527,Z1903,Z1903⟩,⟨Z2830,Z6934,Z2830,Z2830⟩⟩,⟨⟨(R u7 Z302 7),(R Z4295 u90 90),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z1075 u69 69),(R (R Z5125 u84 84) u96 96),(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨(R u121 Z2121 121),Z5655,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3029 57),Z7126,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z461,Z4618,Z461,Z461⟩,⟨(R u121 Z1279 121),(R Z5243 u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u48 Z2404 48),Z5811,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3412,Z7304,Z3412,Z3412⟩⟩,⟨⟨Z638,(R Z4826 u96 96),Z638,Z638⟩,⟨Z1595,(R Z5352 u90 90),Z1595,Z1595⟩,⟨Z2661,(R Z6796 u28 28),Z2661,Z2661⟩,⟨Z3677,(R Z7491 u28 28),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4027,(R Z7738 u28 28),(R u65 Z32 65)⟩,⟨Z887,(R Z4990 u96 96),Z887,Z887⟩,⟨(R u98 Z1951 98),(R Z5593 u96 96),(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨Z2864,Z6990,Z2864,Z2864⟩⟩,⟨⟨(R u71 Z327 71),Z4407,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5156 u84 84),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2206,Z5699,Z2206,Z2206⟩,⟨(R u128 Z3115 128),(R Z7178 u28 28),(R u128 Z3115 128),(R u128 Z3115 128)⟩⟩,⟨⟨(R Z519 u27 27),Z4730,(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R u91 Z1381 91),Z5269,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2451 u112 112),Z5860,(R Z2451 u112 112),(R Z2451 u112 112)⟩,⟨Z3470,(R (R Z7355 u28 28) u99 99),Z3470,Z3470⟩⟩,⟨⟨Z689,Z4847,Z689,Z689⟩,⟨(R u98 Z1739 98),(R Z5373 u90 90),(R u98 Z1739 98),(R u98 Z1739 98)⟩,⟨Z2677,Z6836,Z2677,Z2677⟩,⟨Z3759,(R Z7530 u28 28),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4150 u84 84),(R Z7777 u99 99),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u91 Z961 91),(R Z5064 u84 84),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u71 Z2007 71),(R Z5613 u96 96),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R Z2899 u54 54) u64 64),Z7025,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4459 u96 96),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1165 71),(R Z5187 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u48 (R u44 Z2249 44) 48),Z5729,(R u48 (R u44 Z2249 44) 48),(R u48 (R u44 Z2249 44) 48)⟩,⟨Z3256,(R Z7217 u28 28),Z3256,Z3256⟩⟩,⟨⟨Z557,(R Z4758 u84 84),Z557,Z557⟩,⟨Z1461,Z5298,Z1461,Z1461⟩,⟨(R u121 Z2544 121),Z6729,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3519,(R Z7416 u99 99),Z3519,Z3519⟩⟩,⟨⟨(R u7 Z725 7),Z4892,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1787,(R Z5392 u90 90),Z1787,Z1787⟩,⟨Z2700,Z6872,Z2700,Z2700⟩,⟨Z3801,(R (R Z7590 u28 28) u99 99),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4239,Z7840,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1044,(R (R Z5087 u84 84) u90 90),Z1044,Z1044⟩,⟨Z2069,(R Z5631 u96 96),Z2069,Z2069⟩,⟨(R u57 Z2939 57),(R Z7072 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4551,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1205,(R Z5206 u90 90),Z1205,Z1205⟩,⟨(R (R Z2316 u46 46) u61 61),Z5779,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3353,Z7262,Z3353,Z3353⟩⟩,⟨⟨(R Z595 u108 108),(R Z4785 u90 90),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z5335 u90 90),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨Z2613,Z6761,Z2613,Z2613⟩,⟨Z3615,Z7456,Z3615,Z3615⟩⟩,⟨⟨(R u48 Z777 48),(R Z4924 u96 96),(R u48 Z777 48),(R u48 Z777 48)⟩,⟨(R u98 Z1856 98),(R Z5414 u90 90),(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6896,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3832,(R Z7647 u28 28),Z3832,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3974,Z7704,(R u1 Z9 1)⟩,⟨(R u65 Z849 65),Z4976,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1911,Z5549,Z1911,Z1911⟩,⟨Z2850,Z6940,Z2850,Z2850⟩⟩,⟨⟨(R u7 Z308 7),(R Z4306 u90 90),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1079,(R Z5134 u84 84),Z1079,Z1079⟩,⟨(R u121 Z2128 121),Z5670,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3047 121),Z7140,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z473,Z4639,Z473,Z473⟩,⟨(R (R Z1312 u28 28) u58 58),Z5247,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2413,Z5816,Z2413,Z2413⟩,⟨Z3424,(R Z7322 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R Z647 u69 69),(R Z4830 u96 96),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R u30 Z1608 30),(R Z5357 u90 90),(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨(R Z2665 u99 99),Z6804,(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3696,(R Z7505 u99 99),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4055,(R (R Z7752 u28 28) u99 99),(R u1 Z37 1)⟩,⟨(R (R (R Z914 u66 66) u84 84) u90 90),Z5018,(R (R (R Z914 u66 66) u84 84) u90 90),(R (R (R Z914 u66 66) u84 84) u90 90)⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z5597 u96 96),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨Z2869,(R Z6996 u28 28),Z2869,Z2869⟩⟩,⟨⟨(R u71 Z331 71),(R Z4427 u96 96),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1135 7),(R Z5166 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2234,Z5703,Z2234,Z2234⟩,⟨Z3231,Z7188,Z3231,Z3231⟩⟩,⟨⟨(R u91 Z529 91),(R Z4738 u96 96),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R u91 Z1387 91),Z5274,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u48 (R u44 Z2461 44) 48),Z5865,(R u48 (R u44 Z2461 44) 48),(R u48 (R u44 Z2461 44) 48)⟩,⟨Z3498,(R Z7377 u99 99),Z3498,Z3498⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z4865,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u98 Z1744 98),(R Z5378 u90 90),(R u98 Z1744 98),(R u98 Z1744 98)⟩,⟨Z2681,(R Z6842 u28 28),Z2681,Z2681⟩,⟨Z3764,(R Z7550 u99 99),Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z161,(R Z4182 u84 84),Z7788,Z161⟩,⟨Z974,(R Z5072 u84 84),Z974,Z974⟩,⟨(R u71 Z2019 71),(R Z5617 u96 96),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z2904 u54 54) u64 64),Z7034,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4467 u96 96),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1172 71),(R Z5192 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u48 (R u44 Z2254 44) 48),Z5755,(R u48 (R u44 Z2254 44) 48),(R u48 (R u44 Z2254 44) 48)⟩,⟨(R u128 (R u126 Z3292 126) 128),Z7236,(R u128 (R u126 Z3292 126) 128),(R u128 (R u126 Z3292 126) 128)⟩⟩,⟨⟨Z573,(R Z4765 u84 84),Z573,Z573⟩,⟨Z1490,Z5306,Z1490,Z1490⟩,⟨(R u121 Z2551 121),Z6737,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3545,Z7429,Z3545,Z3545⟩⟩,⟨⟨(R u71 Z740 71),(R Z4904 u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1791,(R Z5396 u90 90),Z1791,Z1791⟩,⟨Z2709,Z6883,Z2709,Z2709⟩,⟨Z3808,(R Z7595 u28 28),Z3808,Z3808⟩⟩⟩,⟨⟨⟨Z247,(R (R Z4262 u90 90) u96 96),Z247,Z247⟩,⟨Z1050,(R Z5107 u84 84),Z1050,Z1050⟩,⟨(R Z2078 u112 112),(R Z5641 u96 96),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7077,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u65 Z422 65),Z4578,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1224,Z5226,Z1224,Z1224⟩,⟨(R Z2321 u61 61),Z5785,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3372,Z7278,Z3372,Z3372⟩⟩,⟨⟨Z599,(R Z4789 u90 90),Z599,Z599⟩,⟨Z1553,(R Z5339 u90 90),Z1553,Z1553⟩,⟨Z2629,(R Z6772 u99 99),Z2629,Z2629⟩,⟨Z3644,(R Z7469 u99 99),Z3644,Z3644⟩⟩,⟨⟨(R Z805 u96 96),Z4935,(R Z805 u96 96),(R Z805 u96 96)⟩,⟨(R (R Z1869 u99 99) u108 108),(R Z5509 u96 96),(R (R Z1869 u99 99) u108 108),(R (R Z1869 u99 99) u108 108)⟩,⟨Z2758,Z6901,Z2758,Z2758⟩,⟨Z3854,(R Z7671 u99 99),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3983,(R Z7717 u99 99),(R u1 Z15 1)⟩,⟨(R u65 Z856 65),(R Z4981 u96 96),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1921 u69 69),Z5572,(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨Z2855,(R Z6961 u28 28),Z2855,Z2855⟩⟩,⟨⟨(R u7 Z314 7),(R Z4371 u96 96),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u30 Z1090 30),(R Z5144 u84 84),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R u98 Z2171 98),Z5678,(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨(R u121 (R u91 Z3057 91) 121),(R Z7155 u99 99),(R u121 (R u91 Z3057 91) 121),(R u121 (R u91 Z3057 91) 121)⟩⟩,⟨⟨(R (R Z490 u66 66) u90 90),Z4682,(R (R Z490 u66 66) u90 90),(R (R Z490 u66 66) u90 90)⟩,⟨(R u91 Z1372 91),Z5253,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2440,Z5837,Z2440,Z2440⟩,⟨Z3430,Z7338,Z3430,Z3430⟩⟩,⟨⟨Z654,(R Z4835 u96 96),Z654,Z654⟩,⟨Z1659,(R Z5361 u90 90),Z1659,Z1659⟩,⟨Z2669,Z6813,Z2669,Z2669⟩,⟨Z3733,Z7519,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4071 u96 96),(R Z7757 u28 28),(R u1 Z43 1)⟩,⟨(R Z938 u27 27),Z5033,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u7 Z1986 7),(R Z5604 u96 96),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2875,Z7004,Z2875,Z2875⟩⟩,⟨⟨(R u7 Z335 7),(R Z4434 u96 96),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1143 7),(R Z5178 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2239 u99 99) u108 108),Z5707,(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,⟨(R (R Z3235 u61 61) u64 64),Z7197,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z541,Z4746,Z541,Z541⟩,⟨(R u91 Z1391 91),Z5279,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2507,Z5869,Z2507,Z2507⟩,⟨Z3505,Z7390,Z3505,Z3505⟩⟩,⟨⟨(R u7 Z710 7),Z4870,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u98 Z1752 98),(R Z5382 u90 90),(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨Z2685,(R Z6847 u28 28),Z2685,Z2685⟩,⟨Z3780,Z7564,Z3780,Z3780⟩⟩⟩,⟨⟨⟨Z165,(R Z4202 u96 96),(R Z7825 u99 99),Z165⟩,⟨Z982,(R (R Z5078 u84 84) u90 90),Z982,Z982⟩,⟨(R u48 Z2041 48),(R Z5622 u96 96),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u128 Z2912 128),(R Z7043 u28 28),(R u128 Z2912 128),(R u128 Z2912 128)⟩⟩,⟨⟨(R u71 Z367 71),Z4478,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1182,(R Z5197 u90 90),Z1182,Z1182⟩,⟨(R u44 Z2258 44),Z5759,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3319,Z7247,Z3319,Z3319⟩⟩,⟨⟨Z578,Z4774,Z578,Z578⟩,⟨(R (R Z1498 u94 94) u125 125),Z5312,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6746,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3550,Z7442,Z3550,Z3550⟩⟩,⟨⟨(R u71 Z748 71),(R Z4911 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1825,(R Z5406 u90 90),Z1825,Z1825⟩,⟨(R Z2716 u84 84),Z6887,(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨Z3824,(R Z7616 u99 99),Z3824,Z3824⟩⟩⟩,⟨⟨⟨Z287,(R Z4274 u90 90),Z287,Z287⟩,⟨Z1056,(R (R Z5116 u84 84) u96 96),Z1056,Z1056⟩,⟨(R Z2082 u112 112),(R Z5645 u96 96),(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨(R u121 Z2961 121),Z7096,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4587,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1232 u96 96),Z5234,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2339,Z5790,Z2339,Z2339⟩,⟨Z3378,Z7286,Z3378,Z3378⟩⟩,⟨⟨Z625,(R Z4794 u90 90),Z625,Z625⟩,⟨Z1569,(R (R Z5343 u90 90) u96 96),Z1569,Z1569⟩,⟨Z2640,(R Z6783 u28 28),Z2640,Z2640⟩,⟨Z3651,Z7474,Z3651,Z3651⟩⟩,⟨⟨(R (R Z809 u96 96) u112 112),(R Z4942 u90 90),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨Z1893,(R Z5513 u96 96),Z1893,Z1893⟩,⟨(R (R Z2767 u118 118) u125 125),Z6912,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,⟨Z3861,Z7685,Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4002,Z7725,(R u65 Z25 65)⟩,⟨Z877,(R Z4986 u96 96),Z877,Z877⟩,⟨Z1928,(R Z5588 u96 96),Z1928,Z1928⟩,⟨Z2859,(R Z6972 u28 28),Z2859,Z2859⟩⟩,⟨⟨(R u71 Z319 71),Z4386,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1114,(R Z5151 u84 84),Z1114,Z1114⟩,⟨(R u44 Z2194 44),Z5693,(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨Z3071,Z7164,Z3071,Z3071⟩⟩,⟨⟨(R Z514 u27 27),Z4709,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u91 Z1376 91),Z5265,(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2446,Z5856,Z2446,Z2446⟩,⟨Z3446,Z7344,Z3446,Z3446⟩⟩,⟨⟨(R u30 Z669 30),Z4840,(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R u98 (R u65 Z1694 65) 98),(R Z5369 u90 90),(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨Z2673,(R Z6822 u99 99),Z2673,Z2673⟩,⟨Z3739,(R Z7525 u28 28),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4114,(R Z7762 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z943 u27 27),(R (R Z5060 u84 84) u96 96),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u7 Z1993 7),(R Z5608 u96 96),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2884,(R Z7020 u99 99),Z2884,Z2884⟩⟩,⟨⟨(R u7 Z339 7),(R Z4445 u96 96),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1149 7),(R Z5182 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u44 Z2244 44),Z5713,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨(R u128 Z3246 128),(R Z7205 u28 28),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨(R u44 Z550 44),(R Z4751 u84 84),(R u44 Z550 44),(R u44 Z550 44)⟩,⟨(R (R (R Z1446 u84 84) u90 90) u96 96),Z5284,(R (R (R Z1446 u84 84) u90 90) u96 96),(R (R (R Z1446 u84 84) u90 90) u96 96)⟩,⟨(R u121 Z2535 121),Z6720,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3510,(R Z7404 u99 99),Z3510,Z3510⟩⟩,⟨⟨(R u7 Z719 7),Z4881,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u98 (R Z1762 u66 66) 98),(R Z5387 u90 90),(R u98 (R Z1762 u66 66) 98),(R u98 (R Z1762 u66 66) 98)⟩,⟨Z2694,(R Z6864 u99 99),Z2694,Z2694⟩,⟨Z3786,Z7583,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4214,(R Z7832 u99 99),(R Z189 u66 66)⟩,⟨(R Z991 u28 28),(R (R Z5083 u84 84) u90 90),(R Z991 u28 28),(R Z991 u28 28)⟩,⟨Z2057,(R Z5627 u96 96),Z2057,Z2057⟩,⟨(R u128 Z2922 128),Z7059,(R u128 Z2922 128),(R u128 Z2922 128)⟩⟩,⟨⟨Z386,Z4523,Z386,Z386⟩,⟨Z1197,(R Z5202 u90 90),Z1197,Z1197⟩,⟨(R u44 Z2262 44),Z5774,(R u44 Z2262 44),(R u44 Z2262 44)⟩,⟨Z3328,(R Z7254 u28 28),Z3328,Z3328⟩⟩,⟨⟨Z586,Z4780,Z586,Z586⟩,⟨(R u62 (R u30 Z1509 30) 62),(R Z5330 u90 90),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R u98 Z2589 98),Z6753,(R u98 Z2589 98),(R u98 Z2589 98)⟩,⟨Z3606,(R Z7448 u28 28),Z3606,Z3606⟩⟩,⟨⟨Z758,(R Z4919 u84 84),Z758,Z758⟩,⟨(R u44 Z1835 44),(R Z5410 u90 90),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2735,(R Z6891 u28 28),Z2735,Z2735⟩,⟨Z3828,Z7632,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),(R Z4283 u90 90),(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R Z1070 u69 69),(R (R Z5121 u84 84) u96 96),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u121 Z2112 121),(R Z5649 u96 96),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3018,(R Z7108 u28 28),Z3018,Z3018⟩⟩,⟨⟨Z452,Z4607,Z452,Z452⟩,⟨(R u57 Z1242 57),(R Z5238 u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2346 u110 110) u125 125),Z5804,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3385,(R Z7297 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z631,(R Z4798 u90 90),Z631,Z631⟩,⟨(R u91 Z1590 91),(R (R Z5348 u90 90) u96 96),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2648,Z6790,Z2648,Z2648⟩,⟨Z3671,Z7482,Z3671,Z3671⟩⟩,⟨⟨(R u1 Z817 1),(R Z4947 u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1898,(R Z5518 u96 96),Z1898,Z1898⟩,⟨Z2825,Z6923,Z2825,Z2825⟩,⟨Z3875,(R Z7692 u28 28),Z3875,Z3875⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3884,Z7699,(R u1 Z5 1)⟩,⟨(R u65 Z843 65),(R Z4966 u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1905,Z5532,Z1905,Z1905⟩,⟨Z2836,(R Z6936 u28 28),Z2836,Z2836⟩⟩,⟨⟨(R u7 Z304 7),(R Z4298 u90 90),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1076,(R (R Z5126 u84 84) u96 96),Z1076,Z1076⟩,⟨(R u121 Z2123 121),Z5663,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3030 57),(R Z7132 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z462,Z4619,Z462,Z462⟩,⟨(R u121 Z1280 121),(R Z5244 u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u48 Z2407 48),Z5812,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3413,Z7305,Z3413,Z3413⟩⟩,⟨⟨Z641,(R Z4827 u96 96),Z641,Z641⟩,⟨(R u91 Z1597 91),(R Z5353 u90 90),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2662 u99 99),(R Z6799 u99 99),(R Z2662 u99 99),(R Z2662 u99 99)⟩,⟨Z3689,(R Z7494 u99 99),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4038,(R (R Z7748 u28 28) u99 99),(R u65 Z33 65)⟩,⟨Z897,Z5009,Z897,Z897⟩,⟨Z1954,(R Z5594 u96 96),Z1954,Z1954⟩,⟨Z2865,Z6991,Z2865,Z2865⟩⟩,⟨⟨(R u71 Z328 71),Z4411,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5159 u84 84),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2207,Z5700,Z2207,Z2207⟩,⟨(R (R Z3121 u108 108) u122 122),Z7179,(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨(R u91 Z522 91),(R Z4733 u84 84),(R u91 Z522 91),(R u91 Z522 91)⟩,⟨(R u91 Z1384 91),Z5271,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2452 u112 112),Z5861,(R Z2452 u112 112),(R Z2452 u112 112)⟩,⟨Z3471,(R Z7357 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R Z699 u94 94),Z4853,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u98 Z1740 98),(R Z5374 u90 90),(R u98 Z1740 98),(R u98 Z1740 98)⟩,⟨Z2678,Z6837,Z2678,Z2678⟩,⟨Z3761,(R Z7532 u99 99),Z3761,Z3761⟩⟩⟩,⟨⟨⟨Z141,(R Z4154 u84 84),(R Z7779 u99 99),Z141⟩,⟨(R Z966 u84 84),(R Z5065 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u71 Z2012 71),(R Z5614 u96 96),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R Z2900 u54 54) u64 64),Z7026,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4462 u96 96),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1167 71),(R Z5188 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u44 Z2250 44),Z5742,(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z3257,(R Z7220 u99 99),Z3257,Z3257⟩⟩,⟨⟨(R u44 Z559 44),(R Z4759 u84 84),(R u44 Z559 44),(R u44 Z559 44)⟩,⟨Z1484,Z5300,Z1484,Z1484⟩,⟨(R u121 Z2547 121),Z6731,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3521,Z7421,Z3521,Z3521⟩⟩,⟨⟨(R u71 Z733 71),Z4893,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1788,(R Z5393 u90 90),Z1788,Z1788⟩,⟨Z2703,Z6875,Z2703,Z2703⟩,⟨Z3803,(R Z7591 u28 28),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4242,Z7846,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1046,(R (R Z5102 u84 84) u96 96),Z1046,Z1046⟩,⟨Z2072,(R Z5638 u96 96),Z2072,Z2072⟩,⟨(R u57 Z2940 57),Z7073,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4554,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1206,(R Z5207 u90 90),Z1206,Z1206⟩,⟨(R (R Z2318 u46 46) u61 61),Z5780,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3355,Z7263,Z3355,Z3355⟩⟩,⟨⟨(R Z596 u108 108),(R (R Z4786 u90 90) u96 96),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5336 u90 90),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2619,Z6762,Z2619,Z2619⟩,⟨Z3619,Z7458,Z3619,Z3619⟩⟩,⟨⟨Z779,Z4925,Z779,Z779⟩,⟨(R u98 Z1857 98),(R Z5415 u90 90),(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6898,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3833,(R Z7649 u28 28),Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z3978 u84 84),(R Z7713 u99 99),(R u1 Z12 1)⟩,⟨(R u65 Z851 65),Z4977,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1914,Z5550,Z1914,Z1914⟩,⟨Z2852,Z6941,Z2852,Z2852⟩⟩,⟨⟨(R u7 Z309 7),(R Z4307 u90 90),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1082,(R Z5135 u84 84),Z1082,Z1082⟩,⟨Z2131,Z5671,Z2131,Z2131⟩,⟨(R u121 (R u91 Z3048 91) 121),Z7143,(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨Z479,Z4646,Z479,Z479⟩,⟨(R u91 Z1368 91),Z5248,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2427,Z5826,Z2427,Z2427⟩,⟨Z3425,Z7326,Z3425,Z3425⟩⟩,⟨⟨(R Z651 u69 69),(R Z4832 u96 96),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨Z1614,(R Z5358 u90 90),Z1614,Z1614⟩,⟨Z2666,Z6807,Z2666,Z2666⟩,⟨Z3708,(R Z7512 u28 28),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4058 u90 90),(R (R Z7753 u28 28) u99 99),(R u1 Z38 1)⟩,⟨(R (R Z915 u66 66) u90 90),Z5019,(R (R Z915 u66 66) u90 90),(R (R Z915 u66 66) u90 90)⟩,⟨Z1977,(R Z5598 u96 96),Z1977,Z1977⟩,⟨Z2872,(R Z6998 u28 28),Z2872,Z2872⟩⟩,⟨⟨(R u71 Z332 71),(R Z4429 u96 96),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1137 7),(R Z5167 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2236 u99 99) u108 108),Z5704,(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7192 u28 28),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u91 Z531 91),Z4741,(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R u91 Z1388 91),Z5275,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u48 Z2463 48),Z5866,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3500,(R Z7378 u99 99),Z3500,Z3500⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z4866,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u98 Z1746 98),(R Z5379 u90 90),(R u98 Z1746 98),(R u98 Z1746 98)⟩,⟨Z2682,(R Z6843 u28 28),Z2682,Z2682⟩,⟨Z3775,Z7558,Z3775,Z3775⟩⟩⟩,⟨⟨⟨Z162,(R Z4187 u84 84),(R Z7821 u99 99),Z162⟩,⟨Z976,(R (R Z5074 u84 84) u90 90),Z976,Z976⟩,⟨(R u71 Z2023 71),(R Z5619 u96 96),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u128 Z2909 128),Z7036,(R u128 Z2909 128),(R u128 Z2909 128)⟩⟩,⟨⟨(R u71 Z364 71),Z4470,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1174 71),(R Z5194 u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u48 (R u44 Z2255 44) 48),Z5756,(R u48 (R u44 Z2255 44) 48),(R u48 (R u44 Z2255 44) 48)⟩,⟨(R u128 (R u126 Z3301 126) 128),(R Z7238 u28 28),(R u128 (R u126 Z3301 126) 128),(R u128 (R u126 Z3301 126) 128)⟩⟩,⟨⟨Z574,(R Z4768 u90 90),Z574,Z574⟩,⟨(R (R Z1495 u94 94) u125 125),Z5307,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2556,(R Z6738 u28 28),Z2556,Z2556⟩,⟨Z3546,(R Z7434 u28 28),Z3546,Z3546⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4905 u84 84) u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1818,(R Z5403 u90 90),Z1818,Z1818⟩,⟨Z2713,Z6884,Z2713,Z2713⟩,⟨Z3818,(R Z7596 u28 28),Z3818,Z3818⟩⟩⟩,⟨⟨⟨Z268,(R (R Z4263 u90 90) u96 96),Z268,Z268⟩,⟨Z1051,(R Z5110 u84 84),Z1051,Z1051⟩,⟨Z2079,(R Z5642 u96 96),Z2079,Z2079⟩,⟨(R u121 Z2955 121),Z7080,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4579,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1229 u84 84) u96 96),Z5227,(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨Z2332,Z5786,Z2332,Z2332⟩,⟨Z3373,Z7281,Z3373,Z3373⟩⟩,⟨⟨Z609,(R Z4790 u90 90),Z609,Z609⟩,⟨Z1556,(R (R Z5340 u90 90) u96 96),Z1556,Z1556⟩,⟨Z2632,Z6774,Z2632,Z2632⟩,⟨Z3645,(R Z7471 u99 99),Z3645,Z3645⟩⟩,⟨⟨(R Z806 u112 112),(R Z4938 u90 90),(R Z806 u112 112),(R Z806 u112 112)⟩,⟨Z1871,(R Z5510 u96 96),Z1871,Z1871⟩,⟨Z2761,(R Z6907 u28 28),Z2761,Z2761⟩,⟨Z3858,Z7675,Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z3986 u90 90),Z7718,(R u1 Z16 1)⟩,⟨Z859,(R Z4982 u96 96),Z859,Z859⟩,⟨(R Z1922 u69 69),Z5574,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨Z2856,(R Z6964 u99 99),Z2856,Z2856⟩⟩,⟨⟨(R u7 Z315 7),Z4374,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1103,(R Z5146 u84 84),Z1103,Z1103⟩,⟨(R (R (R Z2185 u108 108) u110 110) u122 122),Z5679,(R (R (R Z2185 u108 108) u110 110) u122 122),(R (R (R Z2185 u108 108) u110 110) u122 122)⟩,⟨(R u121 Z3058 121),(R Z7157 u99 99),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R (R Z491 u66 66) u90 90),Z4683,(R (R Z491 u66 66) u90 90),(R (R Z491 u66 66) u90 90)⟩,⟨(R u91 Z1373 91),Z5256,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2441,Z5853,Z2441,Z2441⟩,⟨Z3441,Z7340,Z3441,Z3441⟩⟩,⟨⟨Z657,(R Z4836 u96 96),Z657,Z657⟩,⟨(R u1 Z1672 1),(R Z5362 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2670,Z6815,Z2670,Z2670⟩,⟨Z3735,Z7520,Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z88,Z4079,(R Z7758 u28 28),Z88⟩,⟨Z940,Z5042,Z940,Z940⟩,⟨(R u7 Z1987 7),(R Z5605 u96 96),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2876,(R Z7016 u99 99),Z2876,Z2876⟩⟩,⟨⟨(R u7 Z336 7),(R Z4435 u96 96),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1145 7),(R Z5179 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2240 u99 99) u108 108),Z5708,(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,⟨(R u128 Z3242 128),Z7199,(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨Z546,Z4748,Z546,Z546⟩,⟨(R u91 Z1392 91),Z5281,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u57 Z2509 57),Z5870,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3506,Z7391,Z3506,Z3506⟩⟩,⟨⟨(R u7 Z713 7),Z4872,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u98 Z1755 98),(R Z5384 u90 90),(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨Z2686,(R Z6849 u99 99),Z2686,Z2686⟩,⟨Z3782,(R Z7568 u28 28),Z3782,Z3782⟩⟩⟩,⟨⟨⟨Z166,(R Z4203 u96 96),(R Z7826 u99 99),Z166⟩,⟨Z983,(R (R Z5079 u84 84) u90 90),Z983,Z983⟩,⟨(R u48 Z2044 48),(R Z5623 u96 96),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u128 Z2913 128),Z7048,(R u128 Z2913 128),(R u128 Z2913 128)⟩⟩,⟨⟨(R u71 Z368 71),Z4499,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1189,(R Z5198 u90 90),Z1189,Z1189⟩,⟨(R u48 (R u44 Z2259 44) 48),Z5760,(R u48 (R u44 Z2259 44) 48),(R u48 (R u44 Z2259 44) 48)⟩,⟨Z3321,(R (R Z7250 u28 28) u99 99),Z3321,Z3321⟩⟩,⟨⟨Z580,Z4775,Z580,Z580⟩,⟨(R Z1499 u125 125),(R (R Z5327 u90 90) u96 96),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R Z2584 u34 34) u58 58),Z6749,(R (R Z2584 u34 34) u58 58),(R (R Z2584 u34 34) u58 58)⟩,⟨Z3551,Z7443,Z3551,Z3551⟩⟩,⟨⟨(R u71 Z749 71),(R Z4912 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u44 Z1826 44),(R Z5407 u90 90),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R Z2717 u84 84),Z6888,(R Z2717 u84 84),(R Z2717 u84 84)⟩,⟨Z3825,Z7625,Z3825,Z3825⟩⟩⟩,⟨⟨⟨Z288,(R Z4275 u90 90),Z288,Z288⟩,⟨Z1058,(R (R Z5117 u84 84) u96 96),Z1058,Z1058⟩,⟨Z2083,(R Z5646 u96 96),Z2083,Z2083⟩,⟨(R u121 Z2962 121),(R Z7097 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4590,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1233 u84 84) u96 96),(R Z5235 u96 96),(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨(R (R Z2342 u110 110) u125 125),Z5794,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3380,Z7290,Z3380,Z3380⟩⟩,⟨⟨Z626,(R Z4795 u90 90),Z626,Z626⟩,⟨(R Z1574 u27 27),(R (R Z5344 u90 90) u96 96),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨Z2643,(R Z6786 u99 99),Z2643,Z2643⟩,⟨Z3661,Z7477,Z3661,Z3661⟩⟩,⟨⟨(R (R Z810 u96 96) u112 112),(R Z4943 u90 90),(R (R Z810 u96 96) u112 112),(R (R Z810 u96 96) u112 112)⟩,⟨Z1894,(R Z5515 u96 96),Z1894,Z1894⟩,⟨(R (R Z2769 u118 118) u125 125),Z6915,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,⟨Z3862,(R Z7688 u28 28),Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4010,Z7726,(R u65 Z26 65)⟩,⟨Z879,(R Z4987 u96 96),Z879,Z879⟩,⟨(R (R (R Z1945 u34 34) u46 46) u54 54),(R Z5589 u96 96),(R (R (R Z1945 u34 34) u46 46) u54 54),(R (R (R Z1945 u34 34) u46 46) u54 54)⟩,⟨Z2860,Z6976,Z2860,Z2860⟩⟩,⟨⟨(R u71 Z320 71),Z4391,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1123 u94 94),(R Z5152 u84 84),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u44 Z2196 44),Z5695,(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z7165,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z515,Z4711,Z515,Z515⟩,⟨(R u91 Z1377 91),Z5266,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R Z2448 u112 112),Z5857,(R Z2448 u112 112),(R Z2448 u112 112)⟩,⟨Z3447,(R Z7346 u99 99),Z3447,Z3447⟩⟩,⟨⟨Z679,Z4841,Z679,Z679⟩,⟨(R u98 (R u65 Z1695 65) 98),(R Z5370 u90 90),(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨Z2674,(R Z6829 u28 28),Z2674,Z2674⟩,⟨Z3754,(R Z7526 u28 28),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4134 u84 84),(R Z7766 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u91 Z954 91),(R Z5061 u84 84),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u7 Z1995 7),(R Z5609 u96 96),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2885,(R Z7021 u99 99),Z2885,Z2885⟩⟩,⟨⟨(R u7 Z340 7),(R Z4447 u96 96),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1158 71),(R Z5183 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u44 Z2245 44),Z5715,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u128 Z3247 128),(R Z7208 u99 99),(R u128 Z3247 128),(R u128 Z3247 128)⟩⟩,⟨⟨Z551,(R (R Z4752 u84 84) u90 90),Z551,Z551⟩,⟨Z1447,Z5288,Z1447,Z1447⟩,⟨(R u121 Z2538 121),(R Z6721 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3512,Z7409,Z3512,Z3512⟩⟩,⟨⟨(R u7 Z720 7),Z4882,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u98 (R Z1763 u66 66) 98),(R Z5388 u90 90),(R u98 (R Z1763 u66 66) 98),(R u98 (R Z1763 u66 66) 98)⟩,⟨Z2695,(R Z6866 u99 99),Z2695,Z2695⟩,⟨Z3787,Z7585,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),Z4215,Z7834,(R (R Z190 u66 66) u84 84)⟩,⟨(R Z992 u28 28),(R (R Z5084 u84 84) u90 90),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z2059,(R Z5628 u96 96),Z2059,Z2059⟩,⟨Z2923,(R Z7061 u99 99),Z2923,Z2923⟩⟩,⟨⟨Z387,Z4530,Z387,Z387⟩,⟨Z1198,(R Z5203 u90 90),Z1198,Z1198⟩,⟨(R u44 Z2266 44),Z5775,(R u44 Z2266 44),(R u44 Z2266 44)⟩,⟨Z3335,(R Z7256 u28 28),Z3335,Z3335⟩⟩,⟨⟨Z589,Z4781,Z589,Z589⟩,⟨(R u62 (R u30 Z1510 30) 62),(R Z5331 u90 90),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R u98 Z2596 98),(R Z6754 u28 28),(R u98 Z2596 98),(R u98 Z2596 98)⟩,⟨Z3609,(R Z7450 u28 28),Z3609,Z3609⟩⟩,⟨⟨Z761,(R Z4920 u84 84),Z761,Z761⟩,⟨(R u44 Z1836 44),(R Z5411 u90 90),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2738,Z6892,Z2738,Z2738⟩,⟨Z3829,(R Z7636 u99 99),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),(R Z4290 u90 90),(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R Z1072 u69 69),(R (R Z5122 u84 84) u96 96),(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R u121 Z2115 121),(R Z5650 u96 96),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3019 57),(R Z7118 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z453,Z4610,Z453,Z453⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5239 u96 96),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R Z2347 u125 125),Z5805,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3386,Z7298,Z3386,Z3386⟩⟩,⟨⟨Z632,(R Z4813 u96 96),Z632,Z632⟩,⟨(R u91 Z1591 91),(R (R Z5349 u90 90) u96 96),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2652,Z6791,Z2652,Z2652⟩,⟨Z3672,Z7486,Z3672,Z3672⟩⟩,⟨⟨(R u1 Z823 1),(R Z4948 u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1899,(R Z5519 u96 96),Z1899,Z1899⟩,⟨Z2826,(R Z6925 u99 99),Z2826,Z2826⟩,⟨Z3880,(R Z7694 u28 28),Z3880,Z3880⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3885,Z7700,(R u1 Z6 1)⟩,⟨(R u65 Z845 65),Z4969,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1908,Z5542,Z1908,Z1908⟩,⟨Z2848,Z6937,Z2848,Z2848⟩⟩,⟨⟨(R u7 Z305 7),(R Z4299 u90 90),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1077,(R Z5132 u84 84),Z1077,Z1077⟩,⟨(R u121 Z2125 121),Z5667,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z3045 121),(R Z7134 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z467,Z4627,Z467,Z467⟩,⟨(R u30 Z1293 30),(R Z5245 u96 96),(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨(R u48 Z2408 48),Z5814,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3415,(R Z7313 u99 99),Z3415,Z3415⟩⟩,⟨⟨Z644,(R Z4828 u96 96),Z644,Z644⟩,⟨(R u91 Z1598 91),(R Z5354 u90 90),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2663 u99 99),Z6801,(R Z2663 u99 99),(R Z2663 u99 99)⟩,⟨Z3690,Z7496,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z4042,(R (R Z7749 u28 28) u99 99),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨(R (R (R Z911 u66 66) u84 84) u90 90),Z5012,(R (R (R Z911 u66 66) u84 84) u90 90),(R (R (R Z911 u66 66) u84 84) u90 90)⟩,⟨(R u98 Z1957 98),(R Z5595 u96 96),(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨Z2866,(R (R Z6994 u28 28) u99 99),Z2866,Z2866⟩⟩,⟨⟨(R u71 Z329 71),Z4414,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1129,(R Z5162 u84 84),Z1129,Z1129⟩,⟨Z2209,Z5701,Z2209,Z2209⟩,⟨Z3211,Z7183,Z3211,Z3211⟩⟩,⟨⟨Z523,Z4734,Z523,Z523⟩,⟨(R u91 Z1385 91),Z5272,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2453,Z5862,Z2453,Z2453⟩,⟨Z3472,(R Z7359 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z4859,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R u98 Z1741 98),(R Z5376 u90 90),(R u98 Z1741 98),(R u98 Z1741 98)⟩,⟨Z2679,(R Z6839 u28 28),Z2679,Z2679⟩,⟨Z3762,(R Z7547 u99 99),Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z158,(R Z4170 u84 84),(R Z7780 u99 99),Z158⟩,⟨Z971,(R Z5067 u84 84),Z971,Z971⟩,⟨(R u71 Z2013 71),(R Z5615 u96 96),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R Z2902 u54 54) u64 64),Z7029,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4463 u96 96),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1169 71),(R Z5190 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u44 Z2252 44),Z5744,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R Z3263 u125 125),Z7224,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u44 Z561 44),(R Z4762 u84 84),(R u44 Z561 44),(R u44 Z561 44)⟩,⟨Z1485,Z5302,Z1485,Z1485⟩,⟨(R u121 Z2548 121),Z6733,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3524,(R Z7424 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R u71 Z736 71),Z4895,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1789,(R Z5394 u90 90),Z1789,Z1789⟩,⟨Z2704,Z6876,Z2704,Z2704⟩,⟨Z3805,(R Z7592 u28 28),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4258 u90 90),Z7848,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1047,(R Z5105 u84 84),Z1047,Z1047⟩,⟨Z2075,(R Z5639 u96 96),Z2075,Z2075⟩,⟨(R u57 Z2945 57),(R Z7075 u99 99),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4566,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1207,(R Z5222 u96 96),Z1207,Z1207⟩,⟨(R (R Z2319 u46 46) u61 61),Z5782,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3357,(R Z7273 u99 99),Z3357,Z3357⟩⟩,⟨⟨(R Z597 u108 108),(R Z4787 u90 90),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z5337 u90 90),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨Z2620,Z6764,Z2620,Z2620⟩,⟨Z3620,Z7459,Z3620,Z3620⟩⟩,⟨⟨Z785,Z4927,Z785,Z785⟩,⟨(R u98 Z1860 98),(R Z5416 u90 90),(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨(R Z2745 u61 61),Z6899,(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3835,(R Z7650 u28 28),Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z3979 u84 84),(R Z7715 u99 99),(R u1 Z13 1)⟩,⟨(R u65 Z853 65),Z4978,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1919 u69 69),Z5556,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨Z2853,Z6944,Z2853,Z2853⟩⟩,⟨⟨(R u7 Z310 7),(R Z4311 u90 90),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u30 Z1087 30),(R Z5136 u84 84),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z2136,Z5672,Z2136,Z2136⟩,⟨(R u121 Z3055 121),(R Z7152 u99 99),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R (R Z487 u66 66) u90 90),Z4647,(R (R Z487 u66 66) u90 90),(R (R Z487 u66 66) u90 90)⟩,⟨(R u91 Z1369 91),Z5249,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2438,Z5827,Z2438,Z2438⟩,⟨Z3427,(R Z7333 u28 28),Z3427,Z3427⟩⟩,⟨⟨Z652,(R Z4833 u96 96),Z652,Z652⟩,⟨(R u30 Z1620 30),(R Z5359 u90 90),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨Z2667,(R Z6808 u28 28),Z2667,Z2667⟩,⟨Z3710,(R Z7515 u99 99),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4059 u90 90),(R Z7754 u28 28),(R u1 Z40 1)⟩,⟨(R (R (R Z916 u66 66) u84 84) u90 90),Z5020,(R (R (R Z916 u66 66) u84 84) u90 90),(R (R (R Z916 u66 66) u84 84) u90 90)⟩,⟨(R u7 Z1981 7),(R Z5599 u96 96),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2873,(R Z6999 u28 28),Z2873,Z2873⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4430 u96 96),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u7 Z1139 7),(R Z5169 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2237 u99 99) u108 108),Z5705,(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7193,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u91 Z535 91),Z4742,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u91 Z1389 91),Z5276,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u48 (R u44 Z2472 44) 48),Z5867,(R u48 (R u44 Z2472 44) 48),(R u48 (R u44 Z2472 44) 48)⟩,⟨Z3501,(R Z7381 u99 99),Z3501,Z3501⟩⟩,⟨⟨Z705,Z4867,Z705,Z705⟩,⟨(R u98 Z1749 98),(R Z5380 u90 90),(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨Z2683,(R Z6845 u28 28),Z2683,Z2683⟩,⟨Z3776,Z7559,Z3776,Z3776⟩⟩⟩,⟨⟨⟨Z163,(R Z4191 u90 90),(R Z7822 u99 99),Z163⟩,⟨Z977,(R (R (R Z5075 u84 84) u90 90) u96 96),Z977,Z977⟩,⟨(R Z2024 u99 99),(R Z5620 u96 96),(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨Z2910,Z7037,Z2910,Z2910⟩⟩,⟨⟨(R u71 Z365 71),Z4471,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1175 71),(R (R Z5195 u90 90) u96 96),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u44 Z2256 44),Z5757,(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨(R u128 (R (R Z3315 u96 96) u112 112) 128),Z7243,(R u128 (R (R Z3315 u96 96) u112 112) 128),(R u128 (R (R Z3315 u96 96) u112 112) 128)⟩⟩,⟨⟨Z575,(R Z4771 u96 96),Z575,Z575⟩,⟨(R (R Z1496 u94 94) u125 125),Z5310,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2560,(R Z6741 u99 99),Z2560,Z2560⟩,⟨Z3547,(R Z7437 u99 99),Z3547,Z3547⟩⟩,⟨⟨(R u71 Z745 71),(R Z4907 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u44 Z1823 44),(R Z5404 u90 90),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R Z2714 u84 84),Z6885,(R Z2714 u84 84),(R Z2714 u84 84)⟩,⟨Z3821,(R Z7613 u99 99),Z3821,Z3821⟩⟩⟩,⟨⟨⟨Z269,(R Z4266 u90 90),Z269,Z269⟩,⟨Z1053,(R Z5111 u84 84),Z1053,Z1053⟩,⟨(R Z2080 u112 112),(R Z5643 u96 96),(R Z2080 u112 112),(R Z2080 u112 112)⟩,⟨(R u121 Z2956 121),(R Z7085 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4582,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1230 u84 84) u96 96),Z5229,(R (R Z1230 u84 84) u96 96),(R (R Z1230 u84 84) u96 96)⟩,⟨Z2334,Z5787,Z2334,Z2334⟩,⟨Z3375,Z7284,Z3375,Z3375⟩⟩,⟨⟨Z620,(R Z4791 u90 90),Z620,Z620⟩,⟨Z1557,(R (R Z5341 u90 90) u96 96),Z1557,Z1557⟩,⟨Z2634,Z6777,Z2634,Z2634⟩,⟨Z3647,(R Z7472 u99 99),Z3647,Z3647⟩⟩,⟨⟨(R (R Z807 u96 96) u112 112),(R (R Z4939 u90 90) u96 96),(R (R Z807 u96 96) u112 112),(R (R Z807 u96 96) u112 112)⟩,⟨Z1879,(R Z5511 u96 96),Z1879,Z1879⟩,⟨Z2764,(R Z6910 u99 99),Z2764,Z2764⟩,⟨Z3859,Z7676,Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z3998 u96 96),Z7721,(R u1 Z17 1)⟩,⟨Z864,(R Z4983 u96 96),Z864,Z864⟩,⟨(R Z1923 u69 69),Z5578,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨Z2857,Z6965,Z2857,Z2857⟩⟩,⟨⟨(R u7 Z316 7),Z4379,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1105,(R Z5148 u84 84),Z1105,Z1105⟩,⟨Z2189,Z5684,Z2189,Z2189⟩,⟨(R u121 (R u91 Z3059 91) 121),Z7158,(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨(R (R Z492 u66 66) u90 90),Z4686,(R (R Z492 u66 66) u90 90),(R (R Z492 u66 66) u90 90)⟩,⟨(R u91 Z1374 91),Z5257,(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2443,Z5854,Z2443,Z2443⟩,⟨Z3443,Z7341,Z3443,Z3443⟩⟩,⟨⟨(R u30 Z660 30),(R Z4837 u96 96),(R u30 Z660 30),(R u30 Z660 30)⟩,⟨(R u1 Z1675 1),(R Z5363 u90 90),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2671,Z6816,Z2671,Z2671⟩,⟨Z3737,(R Z7522 u28 28),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4086,(R Z7760 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z941 u27 27),Z5044,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u7 Z1990 7),(R Z5606 u96 96),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2877,(R Z7017 u99 99),Z2877,Z2877⟩⟩,⟨⟨(R u7 Z337 7),(R Z4437 u96 96),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1146 7),(R Z5180 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2241 u99 99),Z5711,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R u128 Z3244 128),Z7200,(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩,⟨⟨Z547,Z4749,Z547,Z547⟩,⟨(R u91 Z1393 91),Z5282,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u57 Z2512 57),Z6713,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3508,Z7398,Z3508,Z3508⟩⟩,⟨⟨(R u7 Z714 7),Z4874,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u98 (R Z1760 u66 66) 98),(R Z5385 u90 90),(R u98 (R Z1760 u66 66) 98),(R u98 (R Z1760 u66 66) 98)⟩,⟨Z2689,Z6854,Z2689,Z2689⟩,⟨Z3783,(R Z7578 u28 28),Z3783,Z3783⟩⟩⟩,⟨⟨⟨Z185,Z4206,(R Z7830 u99 99),Z185⟩,⟨Z986,(R (R Z5080 u84 84) u90 90),Z986,Z986⟩,⟨(R u48 Z2047 48),(R Z5624 u96 96),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2914,Z7051,Z2914,Z2914⟩⟩,⟨⟨(R u71 Z369 71),Z4506,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1193,(R Z5199 u90 90),Z1193,Z1193⟩,⟨(R u48 (R u44 Z2260 44) 48),Z5764,(R u48 (R u44 Z2260 44) 48),(R u48 (R u44 Z2260 44) 48)⟩,⟨Z3322,(R Z7251 u28 28),Z3322,Z3322⟩⟩,⟨⟨Z583,Z4778,Z583,Z583⟩,⟨(R u62 (R u30 Z1504 30) 62),(R Z5328 u90 90),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨(R (R (R Z2585 u34 34) u54 54) u58 58),Z6750,(R (R (R Z2585 u34 34) u54 54) u58 58),(R (R (R Z2585 u34 34) u54 54) u58 58)⟩,⟨Z3564,(R (R Z7446 u28 28) u99 99),Z3564,Z3564⟩⟩,⟨⟨(R u71 Z751 71),(R Z4915 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u44 Z1827 44),(R Z5408 u90 90),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R Z2718 u84 84),Z6889,(R Z2718 u84 84),(R Z2718 u84 84)⟩,⟨Z3826,Z7630,Z3826,Z3826⟩⟩⟩,⟨⟨⟨Z289,(R Z4278 u90 90),Z289,Z289⟩,⟨Z1064,(R (R Z5118 u84 84) u96 96),Z1064,Z1064⟩,⟨(R u57 Z2089 57),(R Z5647 u96 96),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2963 121),Z7102,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z436,Z4598,Z436,Z436⟩,⟨(R (R Z1234 u84 84) u96 96),(R Z5236 u96 96),(R (R Z1234 u84 84) u96 96),(R (R Z1234 u84 84) u96 96)⟩,⟨(R (R Z2344 u110 110) u125 125),Z5802,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3382,Z7292,Z3382,Z3382⟩⟩,⟨⟨Z628,(R Z4796 u90 90),Z628,Z628⟩,⟨(R Z1578 u27 27),(R (R Z5346 u90 90) u96 96),(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨Z2644,Z6787,Z2644,Z2644⟩,⟨Z3663,Z7480,Z3663,Z3663⟩⟩,⟨⟨Z811,(R Z4944 u90 90),Z811,Z811⟩,⟨Z1895,(R Z5516 u96 96),Z1895,Z1895⟩,⟨(R (R Z2770 u118 118) u125 125),Z6920,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,⟨Z3866,(R (R Z7690 u28 28) u99 99),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4014,Z7730,(R u65 Z27 65)⟩,⟨Z882,(R Z4988 u96 96),Z882,Z882⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5590 u96 96),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2862,Z6979,Z2862,Z2862⟩⟩,⟨⟨(R u71 Z321 71),Z4399,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z5153 u84 84),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u44 Z2198 44),Z5696,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u128 Z3102 128),Z7166,(R u128 Z3102 128),(R u128 Z3102 128)⟩⟩,⟨⟨(R Z517 u27 27),Z4719,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u91 Z1378 91),Z5267,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2449 u112 112),Z5858,(R Z2449 u112 112),(R Z2449 u112 112)⟩,⟨Z3449,Z7347,Z3449,Z3449⟩⟩,⟨⟨Z680,Z4843,Z680,Z680⟩,⟨(R u65 Z1703 65),(R Z5371 u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2675,(R Z6832 u99 99),Z2675,Z2675⟩,⟨Z3756,(R Z7528 u28 28),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4142 u84 84),(R Z7767 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨Z956,(R Z5062 u84 84),Z956,Z956⟩,⟨(R u7 Z1996 7),(R Z5611 u96 96),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2888,Z7022,Z2888,Z2888⟩⟩,⟨⟨(R u7 Z341 7),(R Z4451 u96 96),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1161 71),(R Z5184 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u48 (R u44 Z2247 44) 48),Z5719,(R u48 (R u44 Z2247 44) 48),(R u48 (R u44 Z2247 44) 48)⟩,⟨Z3254,Z7210,Z3254,Z3254⟩⟩,⟨⟨(R u44 Z553 44),(R Z4754 u84 84),(R u44 Z553 44),(R u44 Z553 44)⟩,⟨(R u30 Z1449 30),Z5289,(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨(R u121 Z2541 121),(R Z6724 u99 99),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3515,Z7412,Z3515,Z3515⟩⟩,⟨⟨(R u7 Z722 7),Z4889,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u98 (R Z1764 u66 66) 98),(R Z5389 u90 90),(R u98 (R Z1764 u66 66) 98),(R u98 (R Z1764 u66 66) 98)⟩,⟨Z2697,(R Z6867 u99 99),Z2697,Z2697⟩,⟨Z3789,Z7586,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u84 84),Z4219,Z7835,(R (R Z191 u66 66) u84 84)⟩,⟨(R Z996 u28 28),(R (R Z5085 u84 84) u90 90),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨Z2062,(R Z5629 u96 96),Z2062,Z2062⟩,⟨(R u128 Z2924 128),Z7063,(R u128 Z2924 128),(R u128 Z2924 128)⟩⟩,⟨⟨(R u1 Z389 1),Z4539,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1200,(R Z5204 u90 90),Z1200,Z1200⟩,⟨Z2295,Z5777,Z2295,Z2295⟩,⟨Z3351,(R Z7258 u99 99),Z3351,Z3351⟩⟩,⟨⟨Z593,Z4782,Z593,Z593⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z5332 u90 90),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R u98 Z2602 98),(R Z6757 u99 99),(R u98 Z2602 98),(R u98 Z2602 98)⟩,⟨Z3611,(R Z7451 u28 28),Z3611,Z3611⟩⟩,⟨⟨(R u48 Z771 48),(R Z4921 u90 90),(R u48 Z771 48),(R u48 Z771 48)⟩,⟨Z1837,(R Z5412 u90 90),Z1837,Z1837⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6894 u99 99),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3830,Z7642,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R Z4291 u90 90),(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R Z1073 u69 69),(R (R Z5123 u84 84) u96 96),(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨(R u121 Z2117 121),(R Z5651 u96 96),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3020 57),(R Z7121 u99 99),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z456,Z4611,Z456,Z456⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5241 u96 96),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2401,Z5806,Z2401,Z2401⟩,⟨Z3388,(R Z7300 u99 99),Z3388,Z3388⟩⟩,⟨⟨Z635,Z4817,Z635,Z635⟩,⟨(R u91 Z1592 91),(R (R Z5350 u90 90) u96 96),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2657,Z6793,Z2657,Z2657⟩,⟨Z3674,Z7488,Z3674,Z3674⟩⟩,⟨⟨(R u1 Z825 1),(R Z4949 u90 90),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1900,(R Z5520 u96 96),Z1900,Z1900⟩,⟨Z2827,Z6926,Z2827,Z2827⟩,⟨Z3881,(R Z7695 u28 28),Z3881,Z3881⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z3903 u84 84),Z7702,(R u1 Z7 1)⟩,⟨(R u65 Z847 65),Z4970,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1909,Z5543,Z1909,Z1909⟩,⟨Z2849,(R Z6939 u99 99),Z2849,Z2849⟩⟩,⟨⟨(R u7 Z306 7),(R Z4303 u90 90),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u30 Z1078 30),(R Z5133 u84 84),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R u121 Z2126 121),Z5668,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3046 121),(R Z7135 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z470,Z4635,Z470,Z470⟩,⟨(R u30 Z1305 30),(R Z5246 u96 96),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R u48 Z2411 48),Z5815,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3422,Z7314,Z3422,Z3422⟩⟩,⟨⟨(R Z646 u69 69),(R Z4829 u96 96),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R Z1603 u96 96),(R Z5355 u90 90),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R Z2664 u99 99),Z6803,(R Z2664 u99 99),(R Z2664 u99 99)⟩,⟨Z3691,Z7499,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4046,(R (R Z7751 u28 28) u99 99),(R u1 Z36 1)⟩,⟨(R (R Z913 u66 66) u84 84),Z5016,(R (R Z913 u66 66) u84 84),(R (R Z913 u66 66) u84 84)⟩,⟨(R u98 Z1963 98),(R Z5596 u96 96),(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨Z2868,(R Z6995 u28 28),Z2868,Z2868⟩⟩,⟨⟨(R u71 Z330 71),(R Z4422 u96 96),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1132 7),(R Z5163 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2228,Z5702,Z2228,Z2228⟩,⟨Z3229,Z7186,Z3229,Z3229⟩⟩,⟨⟨(R u91 Z525 91),(R Z4735 u90 90),(R u91 Z525 91),(R u91 Z525 91)⟩,⟨(R u91 Z1386 91),Z5273,(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R u48 (R u44 Z2459 44) 48),Z5864,(R u48 (R u44 Z2459 44) 48),(R u48 (R u44 Z2459 44) 48)⟩,⟨Z3489,Z7365,Z3489,Z3489⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z4863,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u98 Z1743 98),(R Z5377 u90 90),(R u98 Z1743 98),(R u98 Z1743 98)⟩,⟨Z2680,(R (R Z6841 u28 28) u99 99),Z2680,Z2680⟩,⟨Z3763,(R Z7549 u99 99),Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z160,(R Z4178 u84 84),Z7785,Z160⟩,⟨Z973,(R Z5070 u84 84),Z973,Z973⟩,⟨(R u71 Z2018 71),(R Z5616 u96 96),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z2903 u64 64),Z7030,(R Z2903 u64 64),(R Z2903 u64 64)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4466 u96 96),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1171 71),(R Z5191 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u48 (R u44 Z2253 44) 48),Z5751,(R u48 (R u44 Z2253 44) 48),(R u48 (R u44 Z2253 44) 48)⟩,⟨(R u128 (R u126 Z3291 126) 128),Z7233,(R u128 (R u126 Z3291 126) 128),(R u128 (R u126 Z3291 126) 128)⟩⟩,⟨⟨(R u44 Z564 44),(R Z4763 u84 84),(R u44 Z564 44),(R u44 Z564 44)⟩,⟨Z1487,Z5304,Z1487,Z1487⟩,⟨(R u121 Z2550 121),Z6735,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3525,(R Z7427 u99 99),Z3525,Z3525⟩⟩,⟨⟨(R u71 Z739 71),Z4899,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1790,(R Z5395 u90 90),Z1790,Z1790⟩,⟨Z2706,Z6881,Z2706,Z2706⟩,⟨Z3806,(R Z7594 u28 28),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4259 u90 90),Z7852,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1049,(R Z5106 u84 84),Z1049,Z1049⟩,⟨(R Z2077 u112 112),(R Z5640 u96 96),(R Z2077 u112 112),(R Z2077 u112 112)⟩,⟨(R u57 Z2946 57),Z7076,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4567,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1212,Z5223,Z1212,Z1212⟩,⟨(R (R Z2320 u46 46) u61 61),Z5783,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3359,(R Z7276 u99 99),Z3359,Z3359⟩⟩,⟨⟨(R Z598 u108 108),(R Z4788 u90 90),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z5338 u90 90),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2623,(R Z6769 u28 28),Z2623,Z2623⟩,⟨Z3642,(R Z7468 u99 99),Z3642,Z3642⟩⟩,⟨⟨Z795,Z4931,Z795,Z795⟩,⟨Z1863,(R Z5417 u90 90),Z1863,Z1863⟩,⟨Z2757,Z6900,Z2757,Z2757⟩,⟨Z3837,(R Z7668 u99 99),Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3982,(R Z7716 u99 99),(R u1 Z14 1)⟩,⟨(R u65 Z854 65),(R Z4979 u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1920 u69 69),Z5557,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨Z2854,Z6960,Z2854,Z2854⟩⟩,⟨⟨(R u7 Z312 7),(R Z4370 u96 96),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1088,(R Z5142 u84 84),Z1088,Z1088⟩,⟨(R (R (R Z2161 u34 34) u46 46) u58 58),Z5676,(R (R (R Z2161 u34 34) u46 46) u58 58),(R (R (R Z2161 u34 34) u46 46) u58 58)⟩,⟨(R u121 Z3056 121),(R Z7153 u99 99),(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R Z488 u66 66),Z4679,(R Z488 u66 66),(R Z488 u66 66)⟩,⟨(R u91 Z1370 91),Z5250,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2439,Z5833,Z2439,Z2439⟩,⟨Z3428,Z7337,Z3428,Z3428⟩⟩,⟨⟨Z653,(R Z4834 u96 96),Z653,Z653⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5360 u90 90),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2668,(R Z6811 u99 99),Z2668,Z2668⟩,⟨Z3725,Z7517,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4070 u96 96),(R Z7756 u28 28),(R u1 Z41 1)⟩,⟨Z917,Z5027,Z917,Z917⟩,⟨(R u7 Z1984 7),(R Z5600 u96 96),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2874,Z7003,Z2874,Z2874⟩⟩,⟨⟨Z334,(R Z4431 u96 96),Z334,Z334⟩,⟨(R u7 Z1141 7),(R Z5170 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2238 u108 108),Z5706,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7195 u99 99),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u91 Z538 91),Z4745,(R u91 Z538 91),(R u91 Z538 91)⟩,⟨(R u91 Z1390 91),Z5277,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R (R u48 (R Z2478 u46 46) 48) u64 64),Z5868,(R (R u48 (R Z2478 u46 46) 48) u64 64),(R (R u48 (R Z2478 u46 46) 48) u64 64)⟩,⟨Z3503,Z7383,Z3503,Z3503⟩⟩,⟨⟨(R u7 Z707 7),Z4868,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u98 Z1750 98),(R Z5381 u90 90),(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨Z2684,(R Z6846 u28 28),Z2684,Z2684⟩,⟨Z3778,Z7560,Z3778,Z3778⟩⟩⟩,⟨⟨⟨Z164,Z4199,(R Z7824 u99 99),Z164⟩,⟨Z980,(R (R Z5076 u84 84) u90 90),Z980,Z980⟩,⟨Z2030,(R Z5621 u96 96),Z2030,Z2030⟩,⟨Z2911,Z7038,Z2911,Z2911⟩⟩,⟨⟨(R u71 Z366 71),Z4474,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1177,(R Z5196 u90 90),Z1177,Z1177⟩,⟨(R u44 Z2257 44),Z5758,(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨Z3318,Z7246,Z3318,Z3318⟩⟩,⟨⟨Z577,Z4772,Z577,Z577⟩,⟨(R (R Z1497 u94 94) u125 125),Z5311,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R (R (R Z2581 u34 34) u54 54) u58 58),Z6743,(R (R (R Z2581 u34 34) u54 54) u58 58),(R (R (R Z2581 u34 34) u54 54) u58 58)⟩,⟨Z3548,Z7439,Z3548,Z3548⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4908 u84 84) u96 96),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1824,(R Z5405 u90 90),Z1824,Z1824⟩,⟨(R Z2715 u84 84),Z6886,(R Z2715 u84 84),(R Z2715 u84 84)⟩,⟨Z3823,(R Z7615 u99 99),Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z270,(R Z4271 u90 90),Z270,Z270⟩,⟨Z1054,(R (R Z5115 u84 84) u96 96),Z1054,Z1054⟩,⟨(R Z2081 u112 112),(R Z5644 u96 96),(R Z2081 u112 112),(R Z2081 u112 112)⟩,⟨(R u121 Z2957 121),Z7090,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4586,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1231 u84 84),Z5233,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2336,Z5788,Z2336,Z2336⟩,⟨Z3376,Z7285,Z3376,Z3376⟩⟩,⟨⟨Z621,(R Z4793 u90 90),Z621,Z621⟩,⟨Z1563,(R (R Z5342 u90 90) u96 96),Z1563,Z1563⟩,⟨Z2635,Z6779,Z2635,Z2635⟩,⟨Z3649,(R Z7473 u99 99),Z3649,Z3649⟩⟩,⟨⟨(R (R Z808 u96 96) u112 112),(R Z4940 u90 90),(R (R Z808 u96 96) u112 112),(R (R Z808 u96 96) u112 112)⟩,⟨Z1885,(R Z5512 u96 96),Z1885,Z1885⟩,⟨(R (R Z2766 u118 118) u125 125),Z6911,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,⟨Z3860,Z7680,Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3999 u96 96),Z7724,(R u1 Z18 1)⟩,⟨Z875,(R Z4985 u96 96),Z875,Z875⟩,⟨Z1924,(R Z5587 u96 96),Z1924,Z1924⟩,⟨Z2858,Z6969,Z2858,Z2858⟩⟩,⟨⟨(R u7 Z317 7),Z4383,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1108,(R Z5149 u84 84),Z1108,Z1108⟩,⟨(R u44 Z2191 44),Z5686,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u121 (R u91 Z3060 91) 121),Z7160,(R u121 (R u91 Z3060 91) 121),(R u121 (R u91 Z3060 91) 121)⟩⟩,⟨⟨Z493,Z4691,Z493,Z493⟩,⟨(R u91 Z1375 91),Z5259,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2444,Z5855,Z2444,Z2444⟩,⟨Z3445,(R Z7343 u28 28),Z3445,Z3445⟩⟩,⟨⟨Z663,Z4839,Z663,Z663⟩,⟨(R u98 (R u65 Z1692 65) 98),(R Z5364 u90 90),(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨Z2672,(R Z6819 u28 28),Z2672,Z2672⟩,⟨Z3738,(R (R Z7524 u28 28) u99 99),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4107,(R Z7761 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z942 u27 27),(R (R Z5057 u84 84) u90 90),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u7 Z1992 7),(R Z5607 u96 96),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2878,(R Z7019 u99 99),Z2878,Z2878⟩⟩,⟨⟨(R u7 Z338 7),(R Z4439 u96 96),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1148 7),(R Z5181 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u48 (R u44 Z2243 44) 48),Z5712,(R u48 (R u44 Z2243 44) 48),(R u48 (R u44 Z2243 44) 48)⟩,⟨(R u128 Z3245 128),Z7204,(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨Z548,Z4750,Z548,Z548⟩,⟨(R u91 Z1430 91),Z5283,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u57 Z2518 57),Z6718,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3509,Z7400,Z3509,Z3509⟩⟩,⟨⟨(R u7 Z716 7),Z4875,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u98 (R Z1761 u66 66) 98),(R Z5386 u90 90),(R u98 (R Z1761 u66 66) 98),(R u98 (R Z1761 u66 66) 98)⟩,⟨Z2693,(R Z6863 u99 99),Z2693,Z2693⟩,⟨Z3784,(R Z7581 u99 99),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u84 84),Z4211,(R Z7831 u99 99),(R (R Z188 u66 66) u84 84)⟩,⟨Z989,(R (R Z5082 u84 84) u90 90),Z989,Z989⟩,⟨Z2053,(R Z5626 u96 96),Z2053,Z2053⟩,⟨(R u128 Z2921 128),(R Z7058 u28 28),(R u128 Z2921 128),(R u128 Z2921 128)⟩⟩,⟨⟨(R u71 Z370 71),Z4511,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1195,(R Z5200 u90 90),Z1195,Z1195⟩,⟨(R u48 (R u44 Z2261 44) 48),Z5767,(R u48 (R u44 Z2261 44) 48),(R u48 (R u44 Z2261 44) 48)⟩,⟨Z3326,(R Z7252 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z584,Z4779,Z584,Z584⟩,⟨(R u62 (R u30 Z1507 30) 62),(R Z5329 u90 90),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R (R (R Z2586 u34 34) u54 54) u58 58),Z6751,(R (R (R Z2586 u34 34) u54 54) u58 58),(R (R (R Z2586 u34 34) u54 54) u58 58)⟩,⟨Z3568,(R Z7447 u28 28),Z3568,Z3568⟩⟩,⟨⟨Z754,(R Z4916 u84 84),Z754,Z754⟩,⟨Z1828,(R Z5409 u90 90),Z1828,Z1828⟩,⟨Z2719,Z6890,Z2719,Z2719⟩,⟨Z3827,Z7631,Z3827,Z3827⟩⟩⟩,⟨⟨⟨Z293,(R Z4279 u90 90),Z293,Z293⟩,⟨Z1067,(R (R Z5119 u84 84) u96 96),Z1067,Z1067⟩,⟨(R u57 Z2095 57),(R Z5648 u96 96),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7105,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z440,Z4599,Z440,Z440⟩,⟨Z1235,(R Z5237 u96 96),Z1235,Z1235⟩,⟨(R (R Z2345 u110 110) u125 125),Z5803,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3384,Z7295,Z3384,Z3384⟩⟩,⟨⟨Z629,(R Z4797 u90 90),Z629,Z629⟩,⟨(R Z1579 u27 27),(R (R Z5347 u90 90) u96 96),(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨Z2646,Z6788,Z2646,Z2646⟩,⟨Z3670,Z7481,Z3670,Z3670⟩⟩,⟨⟨(R u1 Z814 1),(R Z4946 u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1897,(R Z5517 u96 96),Z1897,Z1897⟩,⟨(R Z2771 u125 125),(R Z6922 u28 28),(R Z2771 u125 125),(R Z2771 u125 125)⟩,⟨Z3868,(R Z7691 u28 28),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4026,(R Z7736 u28 28),(R u65 Z31 65)⟩,⟨Z885,(R Z4989 u96 96),Z885,Z885⟩,⟨(R (R (R Z1949 u34 34) u46 46) u54 54),(R Z5592 u96 96),(R (R (R Z1949 u34 34) u46 46) u54 54),(R (R (R Z1949 u34 34) u46 46) u54 54)⟩,⟨Z2863,(R Z6985 u99 99),Z2863,Z2863⟩⟩,⟨⟨(R u71 Z322 71),Z4402,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5155 u84 84),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z2200,Z5698,Z2200,Z2200⟩,⟨(R u128 Z3104 128),Z7173,(R u128 Z3104 128),(R u128 Z3104 128)⟩⟩,⟨⟨(R Z518 u27 27),Z4727,(R Z518 u27 27),(R Z518 u27 27)⟩,⟨(R u91 Z1379 91),Z5268,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2450 u112 112),Z5859,(R Z2450 u112 112),(R Z2450 u112 112)⟩,⟨Z3469,Z7348,Z3469,Z3469⟩⟩,⟨⟨Z683,Z4845,Z683,Z683⟩,⟨(R u65 Z1704 65),(R Z5372 u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2676,Z6834,Z2676,Z2676⟩,⟨Z3758,(R Z7529 u28 28),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4146 u84 84),(R Z7768 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u91 Z958 91),(R Z5063 u84 84),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u7 Z1997 7),(R Z5612 u96 96),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2897,Z7024,Z2897,Z2897⟩⟩,⟨⟨(R u7 Z342 7),(R Z4455 u96 96),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1163 71),(R Z5185 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u48 (R u44 Z2248 44) 48),Z5723,(R u48 (R u44 Z2248 44) 48),(R u48 (R u44 Z2248 44) 48)⟩,⟨Z3255,Z7212,Z3255,Z3255⟩⟩,⟨⟨(R u44 Z555 44),(R (R Z4755 u84 84) u96 96),(R u44 Z555 44),(R u44 Z555 44)⟩,⟨Z1458,Z5290,Z1458,Z1458⟩,⟨(R u121 Z2542 121),Z6725,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3517,(R Z7413 u28 28),Z3517,Z3517⟩⟩,⟨⟨(R u7 Z723 7),Z4891,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1773,(R Z5391 u90 90),Z1773,Z1773⟩,⟨Z2698,Z6869,Z2698,Z2698⟩,⟨Z3799,(R Z7588 u28 28),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R Z192 u84 84),Z4223,Z7836,(R Z192 u84 84)⟩,⟨Z1023,(R (R Z5086 u84 84) u90 90),Z1023,Z1023⟩,⟨Z2068,(R Z5630 u96 96),Z2068,Z2068⟩,⟨(R Z2927 u118 118),Z7066,(R Z2927 u118 118),(R Z2927 u118 118)⟩⟩,⟨⟨(R u1 Z392 1),Z4543,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1203,(R Z5205 u90 90),Z1203,Z1203⟩,⟨Z2310,Z5778,Z2310,Z2310⟩,⟨Z3352,Z7260,Z3352,Z3352⟩⟩,⟨⟨(R Z594 u108 108),Z4783,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z5334 u90 90),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R (R Z2608 u118 118) u122 122),Z6759,(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,⟨Z3613,(R Z7454 u99 99),Z3613,Z3613⟩⟩,⟨⟨(R u48 Z774 48),Z4923,(R u48 Z774 48),(R u48 Z774 48)⟩,⟨(R u44 Z1838 44),(R Z5413 u90 90),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6895,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3831,(R (R Z7645 u28 28) u99 99),Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),(R Z4294 u90 90),(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R Z1074 u69 69),(R (R Z5124 u84 84) u96 96),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R u121 Z2119 121),(R Z5652 u96 96),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3021 57),Z7123,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z459,Z4614,Z459,Z459⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5242 u96 96),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u48 Z2402 48),Z5810,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3390,Z7302,Z3390,Z3390⟩⟩,⟨⟨Z637,Z4821,Z637,Z637⟩,⟨Z1594,(R (R Z5351 u90 90) u96 96),Z1594,Z1594⟩,⟨(R Z2660 u99 99),Z6795,(R Z2660 u99 99),(R Z2660 u99 99)⟩,⟨Z3675,Z7490,Z3675,Z3675⟩⟩,⟨⟨(R u1 Z827 1),(R Z4950 u90 90),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1902,Z5523,Z1902,Z1902⟩,⟨Z2828,Z6927,Z2828,Z2828⟩,⟨Z3882,(R Z7696 u28 28),Z3882,Z3882⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39529 ok39529)
