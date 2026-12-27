import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1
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
private def s35188 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 3375481) (lf 155659) (lf 155659)) (node (lf 1368103) (lf 8634103130781108699160) (lf 1368103) (lf 1368103)) (node (lf 114912455598217) (lf 9150621008329054142554) (lf 114912455598217) (lf 114912455598217)) (node (lf 69826438291535) (lf 7674737337554715590692) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 81000834017446539126980612) (lf 94563100622855) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7449600047) (lf 1144039658134208552) (lf 7449600047) (lf 7449600047)) (node (lf 14027399313) (lf 1071938084302340116) (lf 14027399313) (lf 14027399313)) (lf 206716307161176)) (node (node (lf 10256524826167014998022) (lf 1053952273028038728) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 9076626847213796245654) (lf 9150449851752004452406) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 140202833862863) (lf 107764488667204) (lf 140202833862863) (lf 140202833862863)) (lf 3227927)) (node (node (lf 6375858207) (lf 1117021359777448042) (lf 6375858207) (lf 6375858207)) (node (lf 106115691323553) (lf 8634103152771341254720) (lf 106115691323553) (lf 106115691323553)) (node (lf 65428391780423) (lf 882806691430170636) (lf 65428391780423) (lf 65428391780423)) (lf 3522881))) (node (node (node (lf 1335435) (lf 3359103) (lf 1335435) (lf 1335435)) (node (lf 162730942472228) (lf 1053936877918584872) (lf 162730942472228) (lf 162730942472228)) (node (lf 1053962173196812426) (lf 9371981942711529554020) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 140203773452463) (lf 101166881636400) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1302667) (lf 900819990092513334) (lf 1302667) (lf 1302667)) (node (lf 35737416572945) (lf 864785691555921964) (lf 35737416572945) (lf 35737416572945)) (node (lf 16510599318) (lf 747682209665957914) (lf 16510599318) (lf 16510599318)) (lf 140753327849660)) (node (node (lf 48930482233367) (lf 126452897726540) (lf 48930482233367) (lf 48930482233367)) (node (lf 12819259563) (lf 1144014369366573110) (lf 12819259563) (lf 12819259563)) (node (lf 53332555800609) (lf 114358336815184) (lf 53332555800609) (lf 53332555800609)) (lf 3522845)) (node (node (lf 6510092321) (lf 1143997876691861528) (lf 6510092321) (lf 6510092321)) (node (lf 5033746499) (lf 8486484168583169130568) (lf 5033746499) (lf 5033746499)) (node (lf 135805726941383) (lf 720657310145576980) (lf 135805726941383) (lf 135805726941383)) (lf 3391821))) (node (node (node (lf 10000375941) (lf 83571944030232) (lf 10000375941) (lf 10000375941)) (node (lf 26941055131661) (lf 1008911876090232872) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436465227) (lf 1071933685383413772) (lf 5436465227) (lf 5436465227)) (lf 974947)) (node (node (lf 5436219409) (lf 1144014369366392843) (lf 5436219409) (lf 5436219409)) (node (lf 12282388643) (lf 1035922479140929580) (lf 12282388643) (lf 12282388643)) (node (lf 104576584816600607743361050) (lf 1071944681372106784) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 2105599)) (node (node (lf 828746454143238280) (lf 1117012563684425818) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 69823350956079) (lf 8634112154473037873206) (lf 69823350956079) (lf 69823350956079)) (node (lf 9445746397716005126304) (lf 7453151215494289850380) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3195179)) (node (node (lf 1335331) (lf 9371765728147973521432) (lf 1335331) (lf 1335331)) (node (lf 15369543875) (lf 9150639012831959007304) (lf 15369543875) (lf 15369543875)) (node (lf 59930565173323) (lf 828752501724708890) (lf 59930565173323) (lf 59930565173323)) (lf 3539291))) (node (node (node (lf 7379382255801213173892) (lf 109960491499560) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 6936768500368374268044) (lf 126450682921000) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 16040714443) (lf 936825697434468364) (lf 16040714443) (lf 16040714443)) (lf 8121147447)) (node (node (lf 10134659219) (lf 1116998268757737483) (lf 10134659219) (lf 10134659219)) (node (lf 11437512784544503578646) (lf 8634103141776224976940) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 761933) (lf 936839991085629478) (lf 761933) (lf 761933)) (lf 3449251)) (node (node (lf 1279039888104259596) (lf 1117018059967332359) (lf 1279039888104259596) (lf 1279039888104259596)) (node (lf 12819292319) (lf 1035933474257207360) (lf 12819292319) (lf 12819292319)) (node (lf 15772442787) (lf 828750301761896460) (lf 15772442787) (lf 15772442787)) (lf 3473717)) (node (node (lf 2751766563) (lf 9371846792941266337816) (lf 2751766563) (lf 2751766563)) (node (lf 15503777987) (lf 1117018059967332428) (lf 15503777987) (lf 15503777987)) (node (lf 1941613) (lf 6494001601647080685604) (lf 1941613) (lf 1941613)) (lf 3408231)))) (node (node (node (node (lf 548883) (lf 3473785) (lf 548883) (lf 548883)) (node (lf 88859811084653856798556166) (lf 9371981900930087698456) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1663051) (lf 9372063002007264231514) (lf 1663051) (lf 1663051)) (node (lf 13503584176538181550126) (lf 828759099599880230) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 94567664820362) (lf 1008900880973791243) (lf 94567664820362) (lf 94567664820362)) (node (lf 16040468655) (lf 1144042956669141032) (lf 16040468655) (lf 16040468655)) (node (lf 1522266157645053970) (lf 747680010642702358) (lf 1522266157645053970) (lf 1522266157645053970)) (lf 1007723)) (node (node (lf 100615582834835) (lf 1144024264971190279) (lf 100615582834835) (lf 100615582834835)) (node (lf 136902151184567) (lf 8265042165009354391606) (lf 136902151184567) (lf 136902151184567)) (node (lf 14967070879) (lf 122058139828318) (lf 14967070879) (lf 14967070879)) (lf 3408153)) (node (node (lf 14966595743) (lf 1144050654123114616) (lf 14966595743) (lf 14966595743)) (node (lf 106115288670369) (lf 9150639008433912496192) (lf 106115288670369) (lf 106115288670369)) (node (lf 13208400238163494748198) (lf 101164465717260) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3195205))) (node (node (node (lf 1597603) (lf 3506559) (lf 1597603) (lf 1597603)) (node (lf 90068884478223274941366282) (lf 900819985864507432) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 42336231399437) (lf 9150639029324633423974) (lf 42336231399437) (lf 42336231399437)) (node (lf 2105583) (lf 936859785516154954) (lf 2105583) (lf 2105583))) (node (node (lf 1433735) (lf 981884780365135883) (lf 1433735) (lf 1433735)) (node (lf 106114751783085) (lf 9150449846254446313516) (lf 106114751783085) (lf 106114751783085)) (node (lf 53332287234073) (lf 909811796251590682) (lf 53332287234073) (lf 53332287234073)) (lf 14093884496544902529086)) (node (node (lf 88520954929301) (lf 136348502523980) (lf 88520954929301) (lf 88520954929301)) (node (lf 104466222563498) (lf 8634058111277509328950) (lf 104466222563498) (lf 104466222563498)) (node (lf 12986944728738600452128) (lf 1071978766232567902) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3195173)) (node (node (lf 123705863954585) (lf 8043555118842196099096) (lf 123705863954585) (lf 123705863954585)) (node (lf 13624713411) (lf 8412724213885960978504) (lf 13624713411) (lf 13624713411)) (node (lf 1892581) (lf 7674755343157132083220) (lf 1892581) (lf 1892581)) (lf 3211601))) (node (node (node (lf 13221666949) (lf 1026904284635267083) (lf 13221666949) (lf 13221666949)) (node (lf 59926672416781) (lf 1144019866924613672) (lf 59926672416781) (lf 59926672416781)) (node (lf 5302214727) (lf 666609719791747084) (lf 5302214727) (lf 5302214727)) (lf 1007667)) (node (node (lf 14026940557) (lf 105562176585792) (lf 14026940557) (lf 14026940557)) (node (lf 3422855189) (lf 8265123224305089069100) (lf 3422855189) (lf 3422855189)) (node (lf 122610245001371) (lf 101166076723236) (lf 122610245001371) (lf 122610245001371)) (lf 17249018081)) (node (node (lf 6107160603) (lf 1026943867054456843) (lf 6107160603) (lf 6107160603)) (node (lf 11732417495893667069982) (lf 9371999931821271629878) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 6913040483) (lf 8781316788803793485836) (lf 6913040483) (lf 6913040483)) (lf 3375405)) (node (node (lf 2886000675) (lf 8265006119719660945432) (lf 2886000675) (lf 2886000675)) (node (lf 1026930679425286276) (lf 1026940568519524428) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 109412288176133265261412394) (lf 882806692369694746) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3408225))) (node (node (node (lf 1138699) (lf 123151745089547) (lf 1138699) (lf 1138699)) (node (lf 8707709974640019669132) (lf 1008926169741606952) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1712209) (lf 693635715602530324) (lf 1712209) (lf 1712209)) (lf 17114800375)) (node (node (lf 12013723795) (lf 109960223096904) (lf 12013723795) (lf 12013723795)) (node (lf 101717107957911) (lf 9150620983040286703660) (lf 101717107957911) (lf 101717107957911)) (node (lf 1826911) (lf 792727002032767018) (lf 1826911) (lf 1826911)) (lf 3178765)) (node (node (lf 1279072873453092876) (lf 1144039658738401380) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 140200551833775) (lf 8265123235300205346880) (lf 140200551833775) (lf 140200551833775)) (node (lf 1603340847750594628) (lf 6125057699778824273932) (lf 1603340847750594628) (lf 1603340847750594628)) (lf 3408183)) (node (node (lf 6778331173) (lf 1053925882802569240) (lf 6778331173) (lf 6778331173)) (node (lf 44535120453701) (lf 1117021358502264908) (lf 44535120453701) (lf 44535120453701)) (node (lf 7315693645) (lf 7453250307880231714852) (lf 7315693645) (lf 7315693645)) (lf 3391851)))) (node (node (node (node (lf 1138821) (lf 3219847) (lf 1138821) (lf 1138821)) (node (lf 1035923583015338118) (lf 819749693805658152) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 99739700883462732043010058) (lf 9371972933313251541088) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040943791) (lf 909828290939273254) (lf 16040943791) (lf 16040943791))) (node (node (lf 385055) (lf 1035922479140667403) (lf 385055) (lf 385055)) (node (lf 12819226791) (lf 819749695282135084) (lf 12819226791) (lf 12819226791)) (node (lf 1605780) (lf 891795198718820374) (lf 1605780) (lf 1605780)) (lf 893021)) (node (node (lf 12282175639) (lf 119852807847947) (lf 12282175639) (lf 12282175639)) (node (lf 136352328261814) (lf 9150485880549023481910) (lf 136352328261814) (lf 136352328261814)) (node (lf 17114587295) (lf 891820487486259268) (lf 17114587295) (lf 17114587295)) (lf 3195163)) (node (node (lf 12819095703) (lf 900803493189976088) (lf 12819095703) (lf 12819095703)) (node (lf 9445602264933595545760) (lf 1008916274136842312) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 15504007335) (lf 828747003763834900) (lf 15504007335) (lf 15504007335)) (lf 3260743))) (node (node (node (lf 2483134469) (lf 83565568262155) (lf 2483134469) (lf 2483134469)) (node (lf 11611234467) (lf 1026920777309929512) (lf 11611234467) (lf 11611234467)) (node (lf 59928820162573) (lf 693631316683603980) (lf 59928820162573) (lf 59928820162573)) (node (lf 17248936113) (lf 7674755369545411149892) (lf 17248936113) (lf 17248936113))) (node (node (lf 1695919) (lf 1026920777309929483) (lf 1695919) (lf 1695919)) (node (lf 12953460909) (lf 8412616112101741101100) (lf 12953460909) (lf 12953460909)) (node (lf 1794139) (lf 738678308946083872) (lf 1794139) (lf 1794139)) (lf 140204310388927)) (node (node (lf 101715631349911) (lf 1008926172627337306) (lf 101715631349911) (lf 101715631349911)) (node (lf 104465551409306) (lf 8486511180285328752694) (lf 104465551409306) (lf 104465551409306)) (node (lf 123710025212065) (lf 6051198665889813790732) (lf 123710025212065) (lf 123710025212065)) (lf 3211559)) (node (node (lf 123708011454617) (lf 7379517368183718068248) (lf 123708011454617) (lf 123708011454617)) (node (lf 15235375299) (lf 9371954905720602493000) (lf 15235375299) (lf 15235375299)) (node (lf 1892553) (lf 828752501456273430) (lf 1892553) (lf 1892553)) (lf 3178841))) (node (node (node (lf 319495) (lf 1116976279800709144) (lf 319495) (lf 319495)) (node (lf 11068532859376786292748) (lf 1026930672914726952) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 7449731143) (lf 738667313829806092) (lf 7449731143) (lf 7449731143)) (lf 13651140118577370775602)) (node (node (lf 11879587985) (lf 1008911878707740736) (lf 11879587985) (lf 11879587985)) (node (lf 20669825044) (lf 9150566939844758159404) (lf 20669825044) (lf 20669825044)) (node (lf 120960977551514) (lf 936838891574001700) (lf 120960977551514) (lf 120960977551514)) (lf 17248821441)) (node (node (lf 14698111123) (lf 1117015861950873696) (lf 14698111123) (lf 14698111123)) (node (lf 12953575599) (lf 8412616123096857378880) (lf 12953575599) (lf 12953575599)) (node (lf 15504023779) (lf 6272586616372495335436) (lf 15504023779) (lf 15504023779)) (lf 3506477)) (node (node (lf 15235063971) (lf 9371810764144247308312) (lf 15235063971) (lf 15235063971)) (node (lf 12027628456416746422278) (lf 1144034160575987788) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 131407411962027) (lf 828759099197227040) (lf 131407411962027) (lf 131407411962027)) (lf 3539297))) (node (node (node (lf 614411) (lf 136348502523944) (lf 614411) (lf 614411)) (node (lf 3288719399) (lf 1117012562409111592) (lf 3288719399) (lf 3288719399)) (node (lf 53331750363153) (lf 792714907404861460) (lf 53331750363153) (lf 53331750363153)) (lf 2089207)) (node (node (lf 172051) (lf 1008916274136809479) (lf 172051) (lf 172051)) (node (lf 101717107859607) (lf 9372062976718496792620) (lf 101717107859607) (lf 101717107859607)) (node (lf 12913153249393756454942) (lf 101166882029616) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3162383)) (node (node (lf 2214846487) (lf 1117019159478976519) (lf 2214846487) (lf 2214846487)) (node (lf 35738356162593) (lf 9150566950839874437184) (lf 35738356162593) (lf 35738356162593)) (node (lf 1603340847750348836) (lf 7453223273088327909388) (lf 1603340847750348836) (lf 1603340847750348836)) (lf 3244351)) (node (node (lf 125905692565667) (lf 8634058094784834912280) (lf 125905692565667) (lf 125905692565667)) (node (lf 1477229061658452036) (lf 8486511200076538052698) (lf 1477229061658452036) (lf 1477229061658452036)) (node (lf 15906726117) (lf 891813892295540772) (lf 15906726117) (lf 15906726117)) (lf 3211631)))) (node (node (node (node (lf 1204359) (lf 3441021) (lf 1204359) (lf 1204359)) (node (lf 26940786663461) (lf 981879282806915112) (lf 26940786663461) (lf 26940786663461)) (node (lf 129207314768067) (lf 9150639026026098540640) (lf 129207314768067) (lf 129207314768067)) (node (lf 17114718383) (lf 1071957877524906022) (lf 17114718383) (lf 17114718383))) (node (node (lf 1187975) (lf 1116987273641295883) (lf 1187975) (lf 1187975)) (node (lf 35737416622125) (lf 8486322023603420708908) (lf 35737416622125) (lf 35737416622125)) (node (lf 16577716375) (lf 999881589775908886) (lf 16577716375) (lf 16577716375)) (lf 2105533)) (node (node (lf 6715326495144419672198) (lf 123154631229516) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 136352328261784) (lf 1026920777310109750) (lf 136352328261784) (lf 136352328261784)) (node (lf 53332690051105) (lf 936857583271673926) (lf 53332690051105) (lf 53332690051105)) (lf 3391773)) (node (node (lf 6509830175) (lf 1026904284635398168) (lf 6509830175) (lf 6509830175)) (node (lf 1597507) (lf 1117002666804346952) (lf 1597507) (lf 1597507)) (node (lf 16577781959) (lf 6051252713483388846100) (lf 16577781959) (lf 16577781959)) (lf 3162443))) (node (node (node (lf 9463472261) (lf 864774695634010123) (lf 9463472261) (lf 9463472261)) (node (lf 15771984035) (lf 1144014369366392872) (lf 15771984035) (lf 15771984035)) (node (lf 100344827939109294114947084) (lf 855760903269236748) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 2105521)) (node (node (lf 3288473613) (lf 1053942377691824182) (lf 3288473613) (lf 3288473613)) (node (lf 1466419) (lf 9371846803936382615596) (lf 1466419) (lf 1466419)) (node (lf 50033349713947) (lf 882793497022201888) (lf 50033349713947) (lf 50033349713947)) (lf 1153061708849987774)) (node (node (lf 101715094446217) (lf 1035947767908483083) (lf 101715094446217) (lf 101715094446217)) (node (lf 1564735) (lf 8486529194683838267446) (lf 1564735) (lf 1564735)) (node (lf 141302345375905) (lf 828743704692031500) (lf 141302345375905) (lf 141302345375905)) (lf 3326247)) (node (node (lf 1008911880453079192) (lf 8412535036313332006936) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 55530505150531) (lf 9371972920119112007752) (lf 55530505150531) (lf 55530505150531)) (node (lf 2040009) (lf 7231844337501482516506) (lf 2040009) (lf 2040009)) (lf 3391835))) (node (node (node (lf 1368199) (lf 94567328481320) (lf 1368199) (lf 1368199)) (node (lf 97318390292621) (lf 1144024264971190312) (lf 97318390292621) (lf 97318390292621)) (node (lf 14966989007) (lf 101164466110476) (lf 14966989007) (lf 14966989007)) (lf 16510632114)) (node (node (lf 1204243) (lf 1035933476472012864) (lf 1204243) (lf 1204243)) (node (lf 34638307581975) (lf 8634085127377715462188) (lf 34638307581975) (lf 34638307581975)) (node (lf 6241869901) (lf 101166210940966) (lf 6241869901) (lf 6241869901)) (lf 3260675)) (node (node (lf 1812111373) (lf 1144037459110920203) (lf 1812111373) (lf 1812111373)) (node (lf 140200686117047) (lf 9371846814931498893376) (lf 140200686117047) (lf 140200686117047)) (node (lf 15772475619) (lf 7674539165976971395084) (lf 15772475619) (lf 15772475619)) (lf 3309873)) (node (node (lf 12013887651) (lf 8412616101106624823320) (lf 12013887651) (lf 12013887651)) (node (lf 13490512067) (lf 1117015860944044108) (lf 13490512067) (lf 13490512067)) (node (lf 1071986469458690218) (lf 909828290536620064) (lf 1071986469458690218) (lf 1071986469458690218)) (lf 3457381))) (node (node (node (lf 1663115) (lf 819749693805658123) (lf 1663115) (lf 1663115)) (node (lf 4228243499) (lf 1117015860944044072) (lf 4228243499) (lf 4228243499)) (node (lf 14027448521) (lf 909808497716707348) (lf 14027448521) (lf 14027448521)) (lf 2023607)) (node (node (lf 10268876933) (lf 1026930672914726923) (lf 10268876933) (lf 10268876933)) (node (lf 135802505322647) (lf 8265006136212335362102) (lf 135802505322647) (lf 135802505322647)) (node (lf 140202833862875) (lf 936845488643768368) (lf 140202833862875) (lf 140202833862875)) (lf 3293455)) (node (node (lf 4228112411) (lf 1144040758250029158) (lf 4228112411) (lf 4228112411)) (node (lf 175926222913568) (lf 8634085138372831739968) (lf 175926222913568) (lf 175926222913568)) (node (lf 15906676933) (lf 747674509863337996) (lf 15906676933) (lf 15906676933)) (lf 3375425)) (node (node (lf 1026915284114751620) (lf 8486511163792654336024) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14027399367) (lf 8486529214475047567450) (lf 14027399367) (lf 14027399367)) (node (lf 15906676909) (lf 1071957877390688292) (lf 15906676909) (lf 15906676909)) (lf 3482023))))) (node (node (node (node (node (lf 286731) (lf 3408249) (lf 286731) (lf 286731)) (node (lf 56628540153895) (lf 9150611964845915668504) (lf 56628540153895) (lf 56628540153895)) (node (lf 13490495625) (lf 9371981937213971415130) (lf 13490495625) (lf 13490495625)) (node (lf 69826438291503) (lf 891802892078989348) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 95117487743109) (lf 94563100622859) (lf 95117487743109) (lf 95117487743109)) (node (lf 11879702699) (lf 1117019159478976552) (lf 11879702699) (lf 11879702699)) (node (lf 15101206673) (lf 693636815114158102) (lf 15101206673) (lf 15101206673)) (lf 25233924184)) (node (node (lf 10256632915856673923078) (lf 1117002666804314119) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 9076653869361651826838) (lf 9371810780636921724982) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 140202833862815) (lf 108864000294982) (lf 140202833862815) (lf 140202833862815)) (lf 3277079)) (node (node (lf 10805829787) (lf 1144042956669141003) (lf 10805829787) (lf 10805829787)) (node (lf 106115557171377) (lf 9150611986836148224064) (lf 106115557171377) (lf 106115557171377)) (node (lf 61029808136231) (lf 891813890684928012) (lf 61029808136231) (lf 61029808136231)) (lf 3547567))) (node (node (node (lf 1597579) (lf 3383707) (lf 1597579) (lf 1597579)) (node (lf 1400875) (lf 1116987273641295912) (lf 1400875) (lf 1400875)) (node (lf 8634058124478159274122) (lf 9150639028225121796196) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 9372022478413690945710) (lf 855780692129726512) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1433739) (lf 100060658843655) (lf 1433739) (lf 1433739)) (node (lf 11215841098488869093392) (lf 8043645201829859950636) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 16510402710) (lf 765696608175472666) (lf 16510402710) (lf 16510402710)) (lf 2089087)) (node (node (lf 48930482233365) (lf 126450682920971) (lf 48930482233365) (lf 48930482233365)) (node (lf 12819259547) (lf 8265123229802647207990) (lf 12819259547) (lf 12819259547)) (node (lf 53332287299617) (lf 1071971069651173456) (lf 53332287299617) (lf 53332287299617)) (lf 3178785)) (node (node (lf 53330676293657) (lf 7084324427007554584600) (lf 53330676293657) (lf 53330676293657)) (node (lf 5570617411) (lf 8634058121173113978952) (lf 5570617411) (lf 5570617411)) (node (lf 131407143297191) (lf 828753600833699860) (lf 131407143297191) (lf 131407143297191)) (lf 3457357))) (node (node (node (lf 11074117765) (lf 1008889888475185176) (lf 11074117765) (lf 11074117765)) (node (lf 24741897609229) (lf 1026926274868150312) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436465223) (lf 101165808181280) (lf 5436465223) (lf 5436465223)) (lf 974931)) (node (node (lf 9731940489) (lf 900825483422728199) (lf 9731940489) (lf 9731940489)) (node (lf 12282388627) (lf 1053936877918847020) (lf 12282388627) (lf 12282388627)) (node (lf 122610379350219) (lf 747687707224096804) (lf 122610379350219) (lf 122610379350219)) (lf 17249067233)) (node (node (lf 828750302635278472) (lf 1144034160575987723) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 69823350956063) (lf 9150620988537844842550) (lf 69823350956063) (lf 69823350956063)) (node (lf 1153045214564843680) (lf 7674512144379207122956) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3244331)) (node (node (lf 2617548835) (lf 7379562404179991855128) (lf 2617548835) (lf 2617548835)) (node (lf 15369576645) (lf 9371999941716876279880) (lf 15369576645) (lf 15369576645)) (node (lf 61030076604459) (lf 7453223280784909303834) (lf 61030076604459) (lf 61030076604459)) (lf 3277151))) (node (node (node (lf 900799099506311300) (lf 5100601355) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 8707709976289488486564) (lf 128649974612008) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14966972615) (lf 76974941470732) (lf 14966972615) (lf 14966972615)) (lf 8523800679)) (node (node (lf 10403094675) (lf 1116998270033264704) (lf 10403094675) (lf 10403094675)) (node (lf 11437512780695877238806) (lf 9150611975841031946284) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15101305051) (lf 91268592631846) (lf 15101305051) (lf 15101305051)) (lf 3514795)) (node (node (lf 10478164982626674442252) (lf 1117018060974129252) (lf 10478164982626674442252) (lf 10478164982626674442252)) (node (lf 17114325175) (lf 1053947873035124800) (lf 17114325175) (lf 17114325175)) (node (lf 8634112179769926238370) (lf 7305631306099873546252) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3506485)) (node (node (lf 6778298403) (lf 981868287690899480) (lf 6778298403) (lf 6778298403)) (node (lf 15503843527) (lf 1144039658134208588) (lf 15503843527) (lf 15503843527)) (node (lf 7315742821) (lf 828753601907441700) (lf 7315742821) (lf 7315742821)) (lf 3424615)))) (node (node (node (node (lf 548899) (lf 3506553) (lf 548899) (lf 548899)) (node (lf 88859811120685952419553286) (lf 9150638986443679940632) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 50032947060803) (lf 8486529217773582450784) (lf 50032947060803) (lf 50032947060803)) (node (lf 16040943847) (lf 855785095410728998) (lf 16040943847) (lf 16040943847))) (node (node (lf 94567463469188) (lf 1026915279751708683) (lf 94567463469188) (lf 94567463469188)) (node (lf 11745452199) (lf 1144050653250650152) (lf 11745452199) (lf 11745452199)) (node (lf 14832672917) (lf 765694409152217110) (lf 14832672917) (lf 14832672917)) (lf 1007707)) (node (node (lf 10268893331) (lf 1144024265575612488) (lf 10268893331) (lf 10268893331)) (node (lf 136901614297241) (lf 8412616117599299239990) (lf 136901614297241) (lf 136901614297241)) (node (lf 140202699612367) (lf 130854232850542) (lf 140202699612367) (lf 140202699612367)) (lf 3424537)) (node (node (lf 10671579287) (lf 774702701744554008) (lf 10671579287) (lf 10671579287)) (node (lf 141300197630113) (lf 9371999937318829768768) (lf 141300197630113) (lf 141300197630113)) (node (lf 13208400242012120989734) (lf 7674737324360576057356) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3162439))) (node (node (node (lf 7158066364012550996100) (lf 3539327) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10994736874783114616842) (lf 100060658843688) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 59928551710733) (lf 9371999958209550696550) (lf 59928551710733) (lf 59928551710733)) (node (lf 1958097) (lf 111063023157322) (lf 1958097) (lf 1958097))) (node (node (lf 1695879) (lf 1008906381149601846) (lf 1695879) (lf 1695879)) (node (lf 11879702701) (lf 900814488574951468) (lf 11879702701) (lf 11879702701)) (node (lf 66526963769369) (lf 936833394015862810) (lf 66526963769369) (lf 66526963769369)) (lf 14093884496544902398014)) (node (node (lf 84122774184073) (lf 136347495530507) (lf 84122774184073) (lf 84122774184073)) (node (lf 104466222563482) (lf 9150566945342316298294) (lf 104466222563482) (lf 104466222563482)) (node (lf 12986944728738332016672) (lf 5534689831825006821388) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3227941)) (node (node (lf 123708011454623) (lf 8412490000317058220056) (lf 123708011454623) (lf 123708011454623)) (node (lf 15235326147) (lf 8486511190180933402696) (lf 15235326147) (lf 15235326147)) (node (lf 16711999717) (lf 8781559987581718446100) (lf 16711999717) (lf 16711999717)) (lf 3244369))) (node (node (node (lf 13221798021) (lf 1035911486239457304) (lf 13221798021) (lf 13221798021)) (node (lf 59926403915789) (lf 109956263641128) (lf 59926403915789) (lf 59926403915789)) (node (lf 6375989323) (lf 675616919046504460) (lf 6375989323) (lf 6375989323)) (lf 811091)) (node (node (lf 10805715081) (lf 105558217064459) (lf 10805715081) (lf 10805715081)) (node (lf 20669939748) (lf 8412697176895033917484) (lf 20669939748) (lf 20669939748)) (node (lf 122060556427466) (lf 882795696045457444) (lf 122060556427466) (lf 122060556427466)) (lf 17249018049)) (node (node (lf 10404368998033136959498) (lf 1035951068658057312) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 11732696719620923834398) (lf 9372062982216054931510) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 7181475939) (lf 6493929530858903093260) (lf 7181475939) (lf 7181475939)) (lf 3391789)) (node (node (lf 11208532131) (lf 8412580072309605793816) (lf 11208532131) (lf 11208532131)) (node (lf 1630279) (lf 1035947767908483148) (lf 1630279) (lf 1630279)) (node (lf 109412288167125515646877738) (lf 828752502127362080) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3440993))) (node (node (node (lf 106507) (lf 125351036780555) (lf 106507) (lf 106507)) (node (lf 8707709976289488437388) (lf 1026940568519524392) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 53331750412361) (lf 720657313366802452) (lf 53331750412361) (lf 53331750412361)) (lf 2040055)) (node (node (lf 12013756563) (lf 109960491532360) (lf 12013756563) (lf 12013756563)) (node (lf 105015777091751) (lf 9371981911925203976236) (lf 105015777091751) (lf 105015777091751)) (node (lf 53332690034767) (lf 909820592344612906) (lf 53332690034767) (lf 53332690034767)) (lf 3195149)) (node (node (lf 1279072873855746060) (lf 1144039658134208523) (lf 1279072873855746060) (lf 1279072873855746060)) (node (lf 140200551833759) (lf 8412697187890150195264) (lf 140200551833759) (lf 140200551833759)) (node (lf 1603340847750594596) (lf 6272631652368769122316) (lf 1603340847750594596) (lf 1603340847750594596)) (lf 3424567)) (node (node (lf 6778363941) (lf 1116976278525280280) (lf 6778363941) (lf 6778363941)) (node (lf 48933166964805) (lf 1144042956669141068) (lf 48933166964805) (lf 48933166964805)) (node (lf 7315693613) (lf 828759099465662500) (lf 7315693613) (lf 7315693613)) (lf 3441003)))) (node (node (node (node (lf 1204357) (lf 3375485) (lf 1204357) (lf 1204357)) (node (lf 1035927981061849222) (lf 864785690750451752) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 99740291179273090748661770) (lf 8634112177562782056544) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 17114718439) (lf 936849888703545382) (lf 17114718439) (lf 17114718439))) (node (node (lf 647215) (lf 1053936877918584839) (lf 647215) (lf 647215)) (node (lf 16040452263) (lf 8043600165833586163756) (lf 16040452263) (lf 16040452263)) (node (lf 14765555860) (lf 909809597228335126) (lf 14765555860) (lf 14765555860)) (lf 208915397443676)) (node (node (lf 10671546515) (lf 119856096297036) (lf 10671546515) (lf 10671546515)) (node (lf 1116998273120780440) (lf 9371846809433940754486) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 9371954918371161129118) (lf 909834885995774020) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3277083)) (node (node (lf 14966579351) (lf 83567984312344) (lf 14966579351) (lf 14966579351)) (node (lf 9445602264933595480224) (lf 1026930672914759752) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 16577847527) (lf 7305604288900155785236) (lf 16577847527) (lf 16577847527)) (lf 3293511))) (node (node (node (lf 4630618117) (lf 83572212170776) (lf 4630618117) (lf 4630618117)) (node (lf 129204227498147) (lf 1035927976698888232) (lf 129204227498147) (lf 129204227498147)) (node (lf 59928551661581) (lf 738667312957390860) (lf 59928551661581) (lf 59928551661581)) (lf 16040730801)) (node (node (lf 7600842271574581133446) (lf 1026920779927552054) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11879686289) (lf 8486403088396713525292) (lf 11879686289) (lf 11879686289)) (node (lf 51133398278219) (lf 747685508200841248) (lf 51133398278219) (lf 51133398278219)) (lf 140203773386943)) (node (node (lf 101715094462601) (lf 1026940568519524363) (lf 101715094462601) (lf 101715094462601)) (node (lf 1581245) (lf 8634085132875273601078) (lf 1581245) (lf 1581245)) (node (lf 141302345490641) (lf 6124985642184786214924) (lf 141302345490641) (lf 141302345490641)) (lf 3227943)) (node (node (lf 123708011454609) (lf 819738700165857304) (lf 123708011454609) (lf 123708011454609)) (node (lf 1017924579749298371) (lf 8486529204579442917448) (lf 1017924579749298371) (lf 1017924579749298371)) (node (lf 2040037) (lf 828753600967917590) (lf 2040037) (lf 2040037)) (lf 3227993))) (node (node (node (lf 581639) (lf 1143997877296545816) (lf 581639) (lf 581639)) (node (lf 11068532857727317475340) (lf 1035937872303685672) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 7449862223) (lf 747674513084563468) (lf 7449862223) (lf 7449862223)) (lf 2023651)) (node (node (lf 14027071633) (lf 1008911876090232843) (lf 14027071633) (lf 14027071633)) (node (lf 1499191) (lf 9371927868729675431980) (lf 1499191) (lf 1499191)) (node (lf 122060489179290) (lf 90169081004068) (lf 122060489179290) (lf 122060489179290)) (lf 3195139)) (node (node (lf 981871590588432522) (lf 1117015860944044043) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 12953575583) (lf 8486403099391829803072) (lf 12953575583) (lf 12953575583)) (node (lf 15772459235) (lf 828747003226963980) (lf 15772459235) (lf 15772459235)) (lf 3522861)) (node (node (lf 11476983971) (lf 900803493458673688) (lf 11476983971) (lf 11476983971)) (node (lf 98531217785703672605851654) (lf 1026943867054456908) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407411765419) (lf 855785095008075808) (lf 131407411765419) (lf 131407411765419)) (lf 3375461))) (node (node (node (lf 1155211) (lf 136347495235595) (lf 1155211) (lf 1155211)) (node (lf 4228259887) (lf 1144034160575987752) (lf 4228259887) (lf 4228259887)) (node (lf 101553310987325458780586000) (lf 101165002981396) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 17114783927)) (node (node (lf 204821) (lf 1008916276754251848) (lf 204821) (lf 204821)) (node (lf 135802102669479) (lf 7379562420672666271798) (lf 135802102669479) (lf 135802102669479)) (node (lf 12913288357382577569822) (lf 882802293115224112) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3211535)) (node (node (lf 4228128799) (lf 1117019160485757030) (lf 4228128799) (lf 4228128799)) (node (lf 175926223028272) (lf 9371927879724791709760) (lf 175926223028272) (lf 175926223028272)) (node (lf 15369789637) (lf 738667310608580620) (lf 15369789637) (lf 15369789637)) (lf 3277119)) (node (node (lf 125905692565637) (lf 9150566928849641881624) (lf 125905692565637) (lf 125905692565637)) (node (lf 114912455614661) (lf 8634085152666482901082) (lf 114912455614661) (lf 114912455614661)) (node (lf 15906726061) (lf 909828290805055524) (lf 15906726061) (lf 15906726061)) (lf 3285391)))) (node (node (node (node (lf 1335431) (lf 3473789) (lf 1335431) (lf 1335431)) (node (lf 1333091880732508196) (lf 1008900880973791272) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 981897982089117834) (lf 9371999954911015813216) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 140203773485287) (lf 8191264187117543702566) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 1302673) (lf 1116987274916986924) (lf 1302673) (lf 1302673)) (node (lf 35737416605737) (lf 8633895976193365557292) (lf 35737416605737) (lf 35737416605737)) (node (lf 16577519767) (lf 1071939183813967894) (lf 16577519767) (lf 16577519767)) (lf 1941725)) (node (node (lf 1253401) (lf 125351037075463) (lf 1253401) (lf 1253401)) (node (lf 12819341483) (lf 1035927976699068470) (lf 12819341483) (lf 12819341483)) (node (lf 53332690018385) (lf 108860778676294) (lf 53332690018385) (lf 53332690018385)) (lf 3440925)) (node (node (lf 4362346521) (lf 1035911484024356888) (lf 4362346521) (lf 4362346521)) (node (lf 4765294659) (lf 1144024264971223112) (lf 4765294659) (lf 4765294659)) (node (lf 15503777959) (lf 828750302298767380) (lf 15503777959) (lf 15503777959)) (lf 3195211))) (node (node (node (lf 10000343173) (lf 900803497418096664) (lf 10000343173) (lf 10000343173)) (node (lf 8633859947400709554314) (lf 900825483422728232) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 100344827939107644646129676) (lf 891789700288266252) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 1712305)) (node (node (lf 5435957261) (lf 1116992772206690358) (lf 5435957261) (lf 5435957261)) (node (lf 450611) (lf 981879282807177260) (lf 450611) (lf 450611)) (node (lf 104576584825608357357961290) (lf 891800696276959264) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 1153061708313116862)) (node (node (lf 101715631349897) (lf 1053962166686400523) (lf 101715631349897) (lf 101715631349897)) (node (lf 35738356211759) (lf 8634103147273783115830) (lf 35738356211759) (lf 35738356211759)) (node (lf 1153045214564942032) (lf 7010429357724455305228) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3408169)) (node (node (lf 1008911880453079184) (lf 8486322012608304431128) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 55530505183301) (lf 8634112164368642523208) (lf 55530505183301) (lf 55530505183301)) (node (lf 136354878750920) (lf 7305631313796454940698) (lf 136354878750920) (lf 136354878750920)) (lf 3440987))) (node (node (node (lf 1630343) (lf 100059182333963) (lf 1630343) (lf 1630343)) (node (lf 95119232770189) (lf 119852807847976) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040730831) (lf 882782501905924108) (lf 16040730831) (lf 16040730831)) (lf 2023543)) (node (node (lf 1543675923) (lf 1035933474257109003) (lf 1543675923) (lf 1543675923)) (node (lf 65425170161703) (lf 9150593961442522431532) (lf 65425170161703) (lf 65425170161703)) (node (lf 761947) (lf 882796795557085222) (lf 761947) (lf 761947)) (lf 3293443)) (node (node (lf 2214764557) (lf 1035953267681312868) (lf 2214764557) (lf 2214764557)) (node (lf 140200686117039) (lf 981890277923455040) (lf 140200686117039) (lf 140200686117039)) (node (lf 15504007363) (lf 693631314334793740) (lf 15504007363) (lf 15504007363)) (lf 3375413)) (node (node (lf 15235113123) (lf 8486403077401597247512) (lf 15235113123) (lf 15235113123)) (node (lf 13893181639) (lf 1144037459110920268) (lf 13893181639) (lf 13893181639)) (node (lf 1071986469458493610) (lf 936849888300892192) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 3506533))) (node (node (node (lf 1155085) (lf 864785690750451723) (lf 1155085) (lf 1155085)) (node (lf 7449468971) (lf 1144037459110920232) (lf 7449468971) (lf 7449468971)) (node (lf 15101206735) (lf 936830095480979476) (lf 15101206735) (lf 15101206735)) (lf 2039929)) (node (node (lf 83572884127876) (lf 1026930675532202056) (lf 83572884127876) (lf 83572884127876)) (node (lf 7010591510958326464662) (lf 8412580088802280210486) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101321423) (lf 96766150770736) (lf 15101321423) (lf 15101321423)) (lf 3326223)) (node (node (lf 6375596059) (lf 1144040757645852683) (lf 6375596059) (lf 6375596059)) (node (lf 106115691421881) (lf 9150593972437638709312) (lf 106115691421881) (lf 106115691421881)) (node (lf 15369543845) (lf 7453250294686092181516) (lf 15369543845) (lf 15369543845)) (lf 3408193)) (node (node (lf 125355399856260) (lf 8634085116382599184408) (lf 125355399856260) (lf 125355399856260)) (node (lf 114912455614601) (lf 8634103167064992415834) (lf 114912455614601) (lf 114912455614601)) (node (lf 1957999) (lf 7305793448880598712356) (lf 1957999) (lf 1957999)) (lf 3359091))))) (node (node (node (node (node (lf 548875) (lf 3424633) (lf 548875) (lf 548875)) (node (lf 56628540203047) (lf 9371972893730832941080) (lf 56628540203047) (lf 56628540203047)) (node (lf 14027399305) (lf 9150639022727563657306) (lf 14027399305) (lf 14027399305)) (node (lf 13503516619794991923246) (lf 936838888352776228) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 774698310208405636) (lf 94567328743468) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11879702695) (lf 1144040757645852712) (lf 11879702695) (lf 11879702695)) (node (lf 1008921229322158224) (lf 720658412878430230) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 140754200477880)) (node (node (lf 10256632915856606773254) (lf 1117002667811340360) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 9076653868811560468630) (lf 900819986133090358) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14967070927) (lf 114361558433872) (lf 14967070927) (lf 14967070927)) (lf 3293463)) (node (node (lf 10805829783) (lf 1144050653854679160) (lf 10805829783) (lf 10805829783)) (node (lf 106115557171361) (lf 9371972915721065496640) (lf 106115557171361) (lf 106115557171361)) (node (lf 13208400242012121219142) (lf 909828289194442764) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3391811))) (node (node (node (lf 1335443) (lf 3408255) (lf 1335443) (lf 1335443)) (node (lf 58826892337187) (lf 1144008871808172072) (lf 58826892337187) (lf 58826892337187)) (node (lf 44535388921925) (lf 9371999957110039068772) (lf 44535388921925) (lf 44535388921925)) (node (lf 1958125) (lf 909834889216999492) (lf 1958125) (lf 1958125))) (node (node (lf 1695883) (lf 100064618446902) (lf 1695883) (lf 1695883)) (node (lf 11215908654132681342992) (lf 8412580083304722071596) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 135254830006422) (lf 792718205939744794) (lf 135254830006422) (lf 135254830006422)) (lf 69826438225983)) (node (node (lf 1261056275853262868) (lf 128649974611979) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 12819194011) (lf 8412697182392592056374) (lf 12819194011) (lf 12819194011)) (node (lf 12986944728738600517712) (lf 122054918258776) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3326241)) (node (node (lf 87046201075363972919787536) (lf 7379472332187444281368) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 97322144410151951708749891) (lf 9150566955237920948296) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 135805189808295) (lf 7674611227969055965204) (lf 135805189808295) (lf 135805189808295)) (lf 3490125))) (node (node (node (lf 13221601413) (lf 1008889888743620632) (lf 13221601413) (lf 13221601413)) (node (lf 26941055082509) (lf 1053947873035026472) (lf 26941055082509) (lf 26941055082509)) (node (lf 6376005711) (lf 101166076616740) (lf 6376005711) (lf 6376005711)) (lf 974899)) (node (node (lf 10805715085) (lf 900825487650652224) (lf 10805715085) (lf 10805715085)) (node (lf 1466531) (lf 1116987273641558060) (lf 1466531) (lf 1466531)) (node (lf 122610379350171) (lf 765702105733611556) (lf 122610379350171) (lf 122610379350171)) (lf 17249067201)) (node (node (lf 828750302635262088) (lf 1144034161448697946) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 69823216672815) (lf 9371981917422762115126) (lf 69823216672815) (lf 69823216672815)) (node (lf 1153045214430625952) (lf 666609716570521612) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 3309867)) (node (node (lf 2885984291) (lf 864774696439644184) (lf 2885984291) (lf 2885984291)) (node (lf 13490495621) (lf 9372062992111659581512) (lf 13490495621) (lf 13490495621)) (node (lf 109412288176133265261609034) (lf 828753601236353050) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3318163))) (node (node (node (lf 900803497552822404) (lf 119852807553035) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 8707655931444491223180) (lf 136347495530536) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 16040714439) (lf 1071933686255829004) (lf 16040714439) (lf 16040714439)) (lf 8523800631)) (node (node (lf 12013707411) (lf 1144019866924613643) (lf 12013707411) (lf 12013707411)) (node (lf 11437512784544503480342) (lf 9371972904725949218860) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1810651) (lf 999890385868931110) (lf 1810651) (lf 1810651)) (lf 3547567)) (node (node (lf 1279072873855795220) (lf 1117018059967332363) (lf 1279072873855795220) (lf 1279072873855795220)) (node (lf 17114325167) (lf 1116998268757835840) (lf 17114325167) (lf 17114325167)) (node (lf 1876069) (lf 7674566187574735667212) (lf 1876069) (lf 1876069)) (lf 3522869)) (node (node (lf 3020234789) (lf 1008889885857775640) (lf 3020234789) (lf 3020234789)) (node (lf 8486430125394151096454) (lf 1117019159478976588) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315742797) (lf 7453232293481722200100) (lf 7315742797) (lf 7315742797)) (lf 3457383)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539321) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88859811120685952352403462) (lf 9371999915328597213208) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 58829979623499) (lf 8634103170363527299168) (lf 58829979623499) (lf 58829979623499)) (node (lf 17114718443) (lf 882806693175001126) (lf 17114718443) (lf 17114718443))) (node (node (lf 253969) (lf 1026915282369413164) (lf 253969) (lf 253969)) (node (lf 12819226795) (lf 7084369473998944649260) (lf 12819226795) (lf 12819226795)) (node (lf 1802436) (lf 792716006916489238) (lf 1802436) (lf 1802436)) (lf 1007725)) (node (node (lf 100615985504407) (lf 1144024264971190283) (lf 100615985504407) (lf 100615985504407)) (node (lf 136902151184537) (lf 8486403093894271664182) (lf 136902151184537) (lf 136902151184537)) (node (lf 140202699612319) (lf 104462732165182) (lf 140202699612319) (lf 140202699612319)) (lf 3490073)) (node (node (lf 12819095707) (lf 819738698689347608) (lf 12819095707) (lf 12819095707)) (node (lf 7121298999747529801888) (lf 9372062987713613070400) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 16040911075) (lf 6051225691885624573972) (lf 16040911075) (lf 16040911075)) (lf 3211591))) (node (node (node (lf 1089541) (lf 100064618266635) (lf 1089541) (lf 1089541)) (node (lf 10994736874783047434250) (lf 981884780365135912) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 59928820162629) (lf 9372063008604333998182) (lf 59928820162629) (lf 59928820162629)) (node (lf 1958065) (lf 114361558040656) (lf 1958065) (lf 1958065))) (node (node (lf 1433759) (lf 1008906378532012043) (lf 1433759) (lf 1433759)) (node (lf 12953460911) (lf 8043681230626878980140) (lf 12953460911) (lf 12953460911)) (node (lf 66526426767385) (lf 84671522865178) (lf 66526426767385) (lf 66526426767385)) (lf 141304358887615)) (node (node (lf 101715094462613) (lf 136348770959436) (lf 101715094462613) (lf 101715094462613)) (node (lf 104466222497946) (lf 9371927874227233570870) (lf 104466222497946) (lf 104466222497946)) (node (lf 12986944727638820388896) (lf 5682263784414951669772) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3309861)) (node (node (lf 106113677861009) (lf 8633850929201975492632) (lf 106113677861009) (lf 106113677861009)) (node (lf 13624729795) (lf 8634085142770878251080) (lf 13624729795) (lf 13624729795)) (node (lf 15504023753) (lf 8781587009179482718228) (lf 15504023753) (lf 15504023753)) (lf 3342673))) (node (node (node (lf 1105927) (lf 1116976279532273688) (lf 1105927) (lf 1105927)) (node (lf 11068262641749675245580) (lf 981894675969933352) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 7449731147) (lf 693631317556019212) (lf 7449731147) (lf 7449731147)) (lf 811059)) (node (node (lf 11879456905) (lf 981890277923356683) (lf 11879456905) (lf 11879456905)) (node (lf 20669939732) (lf 8486484153190006341676) (lf 20669939732) (lf 20669939732)) (node (lf 122060556427418) (lf 891802895300214820) (lf 122060556427418) (lf 122060556427418)) (lf 2105569)) (node (node (lf 10671579283) (lf 1035951066443415563) (lf 10671579283) (lf 10671579283)) (node (lf 11732696719070564040734) (lf 900825483691229248) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 7181492323) (lf 6051225687487578062860) (lf 7181492323) (lf 7181492323)) (lf 3440941)) (node (node (lf 11476967587) (lf 8633941001194523066392) (lf 11476967587) (lf 11476967587)) (node (lf 56629748359235) (lf 1053962166686400588) (lf 56629748359235) (lf 56629748359235)) (node (lf 109412288176132714901618730) (lf 7231862355198526914592) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (lf 3490145))) (node (node (node (lf 221195) (lf 126452897726504) (lf 221195) (lf 221195)) (node (lf 1433647) (lf 1035947767908483112) (lf 1433647) (lf 1433647)) (node (lf 53331750395977) (lf 747678911131074580) (lf 53331750395977) (lf 53331750395977)) (lf 16712130743)) (node (node (lf 801725406134829203) (lf 981894678989979720) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 105015777091735) (lf 9150638997438796218412) (lf 105015777091735) (lf 105015777091735)) (node (lf 69825498701915) (lf 936842190108885034) (lf 69825498701915) (lf 69825498701915)) (lf 3244301)) (node (node (lf 1302559) (lf 1144039659006836836) (lf 1302559) (lf 1302559)) (node (lf 9371810785588483047582) (lf 8486484164185122619456) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1603336999258325028) (lf 828752500785184780) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3473719)) (node (node (lf 6778298373) (lf 8265123213309972791320) (lf 6778298373) (lf 6778298373)) (node (lf 48933703852103) (lf 1144050653250650188) (lf 48933703852103) (lf 48933703852103)) (node (lf 7315497005) (lf 7305703376888051138596) (lf 7315497005) (lf 7315497005)) (lf 3457387)))) (node (node (node (node (lf 1335429) (lf 3391869) (lf 1335429) (lf 1335429)) (node (lf 1035927981531652230) (lf 900814488306286632) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 99740291233317385788735498) (lf 9150621011627589025888) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040911055) (lf 101166210547750) (lf 16040911055) (lf 16040911055))) (node (node (lf 81605370723245044590002182) (lf 1053936877918584843) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16040583343) (lf 8264961094718503436332) (lf 16040583343) (lf 16040583343)) (node (lf 14765555860) (lf 936831194992607254) (lf 14765555860) (lf 14765555860)) (lf 2105581)) (node (node (lf 12282159251) (lf 123154362794060) (lf 12282159251) (lf 12282159251)) (node (lf 136351858475160) (lf 981884780365316150) (lf 136351858475160) (lf 136351858475160)) (node (lf 1843297) (lf 936856483760046148) (lf 1843297) (lf 1843297)) (lf 3326235)) (node (node (lf 14966841503) (lf 981868287690604568) (lf 14966841503) (lf 14966841503)) (node (lf 9445602264933327044768) (lf 1035937872303718472) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 16040911047) (lf 7674539170375017906196) (lf 16040911047) (lf 16040911047)) (lf 3342663))) (node (node (node (lf 2483200005) (lf 774702701744422923) (lf 2483200005) (lf 2483200005)) (node (lf 15772000427) (lf 1053942375476805672) (lf 15772000427) (lf 15772000427)) (node (lf 100344827939109294114947140) (lf 765688910721662988) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 1941681)) (node (node (lf 1187857) (lf 1035927978913873974) (lf 1187857) (lf 1187857)) (node (lf 12953460881) (lf 8633977040986658373676) (lf 12953460881) (lf 12953460881)) (node (lf 51133398212635) (lf 792721504474628128) (lf 51133398212635) (lf 51133398212635)) (lf 1153061708850118878)) (node (node (lf 88520954912905) (lf 1026940571136852058) (lf 88520954912905) (lf 88520954912905)) (node (lf 1548461) (lf 9150593966940080570422) (lf 1548461) (lf 1548461)) (node (lf 123710025113761) (lf 6272559594774731063308) (lf 123710025113761) (lf 123710025113761)) (lf 3260711)) (node (node (lf 864779649745617040) (lf 8043600154838469885976) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 1613893) (lf 8634103157169387765832) (lf 1613893) (lf 1613893)) (node (lf 1876169) (lf 6051252716781923729434) (lf 1876169) (lf 1876169)) (lf 3277145))) (node (node (node (lf 1122439) (lf 1143997876691730443) (lf 1122439) (lf 1122439)) (node (lf 11068532859376786243596) (lf 1053952271081603112) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 14027448523) (lf 765688911594078220) (lf 14027448523) (lf 14027448523)) (lf 2023603)) (node (node (lf 14027202705) (lf 1026926277217255488) (lf 14027202705) (lf 14027202705)) (node (lf 34638307680295) (lf 8412724198492798189612) (lf 34638307680295) (lf 34638307680295)) (node (lf 1810525) (lf 1071946880395362340) (lf 1810525) (lf 1810525)) (lf 3227907)) (node (node (lf 2214813717) (lf 1117015862219309152) (lf 2214813717) (lf 2214813717)) (node (lf 17114341567) (lf 8633977051981774651456) (lf 17114341567) (lf 17114341567)) (node (lf 15369789635) (lf 7305604284502109274124) (lf 15369789635) (lf 15369789635)) (lf 3178801)) (node (node (lf 12013854883) (lf 8043681219631762702360) (lf 12013854883) (lf 12013854883)) (node (lf 12027736546106405347334) (lf 1035951066443415628) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 129207851638955) (lf 882806692772347936) (lf 129207851638955) (lf 129207851638955)) (lf 3391845))) (node (node (node (lf 1269899) (lf 136348770959400) (lf 1269899) (lf 1269899)) (node (lf 7449485359) (lf 1026943867054456872) (lf 7449485359) (lf 7449485359)) (node (lf 12396576851988690042896) (lf 882786899952435220) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 2023655)) (node (node (lf 172037) (lf 1008916277022687304) (lf 172037) (lf 172037)) (node (lf 105015642841255) (lf 864791189114060854) (lf 105015642841255) (lf 105015642841255)) (node (lf 15101321435) (lf 891809492369981488) (lf 15101321435) (lf 15101321435)) (lf 3244303)) (node (node (lf 6375612447) (lf 1117019159478976523) (lf 6375612447) (lf 6375612447)) (node (lf 175926223028256) (lf 8412724209487914467392) (lf 175926223028256) (lf 175926223028256)) (node (lf 15369789605) (lf 8781388846397831544844) (lf 15369789605) (lf 15369789605)) (lf 3309887)) (node (node (lf 94569074278532) (lf 9371927857734559154200) (lf 94569074278532) (lf 94569074278532)) (node (lf 13490512069) (lf 9150593986731289870426) (lf 13490512069) (lf 13490512069)) (node (lf 1941733) (lf 936849888569327652) (lf 1941733) (lf 1941733)) (lf 3309935)))) (node (node (node (node (lf 1597575) (lf 3506557) (lf 1597575) (lf 1597575)) (node (lf 162730472685604) (lf 1026915279751708712) (lf 162730472685604) (lf 162730472685604)) (node (lf 1053955576127045770) (lf 9372063005305799114848) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 140203773485263) (lf 936839987864404006) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1433745) (lf 1144008871808172043) (lf 1433745) (lf 1433745)) (node (lf 26941055115281) (lf 9150404810258172526636) (lf 26941055115281) (lf 26941055115281)) (node (lf 16510599366) (lf 720660611901685786) (lf 16510599366) (lf 16510599366)) (lf 1941693)) (node (node (lf 18143619768341) (lf 125351037075467) (lf 18143619768341) (lf 18143619768341)) (node (lf 12819341467) (lf 1053942375476985910) (lf 12819341467) (lf 12819341467)) (node (lf 53332690018337) (lf 936859782294929482) (lf 53332690018337) (lf 53332690018337)) (lf 3473693)) (node (node (lf 6509830169) (lf 1053925882802274328) (lf 6509830169) (lf 6509830169)) (node (lf 5033730115) (lf 8265123239698251857992) (lf 5033730115) (lf 5033730115)) (node (lf 131407143526599) (lf 7305631310497920057364) (lf 131407143526599) (lf 131407143526599)) (lf 3244363))) (node (node (node (lf 11074084997) (lf 900803493189845003) (lf 11074084997) (lf 11074084997)) (node (lf 1417261) (lf 105558217064488) (lf 1417261) (lf 1417261)) (node (lf 100344827939109294114897932) (lf 909804098797781004) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 1153052362329948336)) (node (node (lf 3288604689) (lf 1116992771199516683) (lf 3288604689) (lf 3288604689)) (node (lf 417811) (lf 1008900880974053420) (lf 417811) (lf 417811)) (node (lf 104576584825608357357961242) (lf 936836692550746144) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 1148553160883421374)) (node (node (lf 720660063086346376) (lf 1117012562409111559) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 35738356211743) (lf 9150611981338590085174) (lf 35738356211743) (lf 35738356211743)) (node (lf 1013431976714698912) (lf 7231790286609372577804) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3457321)) (node (node (lf 8265006124671624741008) (lf 8633895965198249279512) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 11953832472922519257092) (lf 9150620998433449492552) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1925227) (lf 7674566195271317061658) (lf 1925227) (lf 1925227)) (lf 3473755))) (node (node (node (lf 110511187435657) (lf 105557411561483) (lf 110511187435657) (lf 110511187435657)) (node (lf 130303739125925) (lf 123151745384488) (lf 130303739125925) (lf 130303739125925)) (node (lf 13893198023) (lf 891789701160681484) (lf 13893198023) (lf 13893198023)) (lf 8523817079)) (node (node (lf 5570207763) (lf 1053947873035026443) (lf 5570207763) (lf 5570207763)) (node (lf 11437260579116744491030) (lf 9371954890327439704108) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 6510321741) (lf 891803994811842598) (lf 6510321741) (lf 6510321741)) (lf 3318163)) (node (node (lf 6241394709) (lf 1035953265466703883) (lf 6241394709) (lf 6241394709)) (node (lf 140200686117023) (lf 1008911876090331200) (lf 140200686117023) (lf 140200686117023)) (node (lf 15504007331) (lf 8781343810401557757964) (lf 15504007331) (lf 15504007331)) (lf 3391797)) (node (node (lf 8338730055520019054755) (lf 8633977029991542095896) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15503794375) (lf 1035953265466703948) (lf 15503794375) (lf 15503794375)) (node (lf 1062978719843958954) (lf 101165807894560) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 3539301))) (node (node (node (lf 5167489029) (lf 900814492534374444) (lf 5167489029) (lf 5167489029)) (node (lf 4228243495) (lf 1035953265466703912) (lf 4228243495) (lf 4228243495)) (node (lf 15101206729) (lf 81372987981844) (lf 15101206729) (lf 15101206729)) (lf 206716307161176)) (node (node (lf 1237015) (lf 1035937874518523976) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651925158) (lf 8486367065097252634678) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 17114603743) (lf 1071953477465129008) (lf 17114603743) (lf 17114603743)) (lf 3162391)) (node (node (lf 4228112407) (lf 1117021358502264839) (lf 4228112407) (lf 4228112407)) (node (lf 106115691389105) (lf 9371954901322555981888) (lf 106115691389105) (lf 106115691389105)) (node (lf 1062975421309026468) (lf 7674611223571009454092) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3440961)) (node (node (lf 1026915284114751620) (lf 9150593950447406153752) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13490512009) (lf 9150612001129799385178) (lf 13490512009) (lf 13490512009)) (node (lf 69826438324327) (lf 7674728330355460833316) (lf 69826438324327) (lf 69826438324327)) (lf 3391859))))) (node (node (node (node (node (lf 286739) (lf 3449251) (lf 286739) (lf 286739)) (node (lf 88858040197222780681601030) (lf 9150620972045170425880) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 936859236700815496) (lf 9371999951612480929882) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 13503584176538449985582) (lf 828755801064947750) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 79174300680324) (lf 981879282806915083) (lf 79174300680324) (lf 79174300680324)) (node (lf 12819243183) (lf 1117021358502264872) (lf 12819243183) (lf 12819243183)) (node (lf 6107586627) (lf 738672811387944982) (lf 6107586627) (lf 6107586627)) (lf 1040507)) (node (node (lf 87421443301523) (lf 1117002668079775816) (lf 87421443301523) (lf 87421443301523)) (node (lf 106115288719513) (lf 8043681236124437119030) (lf 106115288719513) (lf 106115288719513)) (node (lf 17114587355) (lf 12349145176) (lf 17114587355) (lf 17114587355)) (lf 3326231)) (node (node (lf 12819112095) (lf 1144050653250650123) (lf 12819112095) (lf 12819112095)) (node (lf 106115557105825) (lf 9150620994035402981440) (lf 106115557105825) (lf 106115557105825)) (node (lf 13208400242012121219110) (lf 936849886958714892) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3178821))) (node (node (node (lf 1597587) (lf 3441023) (lf 1597587) (lf 1597587)) (node (lf 10994466657705893576714) (lf 864791188308672552) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 44535388921869) (lf 9372063007504822370404) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040960177) (lf 936856486981271620) (lf 16040960177) (lf 16040960177))) (node (node (lf 1302663) (lf 100060658843659) (lf 1302663) (lf 1302663)) (node (lf 11215908654132681310224) (lf 8633941012189639344172) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 66526963769417) (lf 882790198487318554) (lf 66526963769417) (lf 66526963769417)) (lf 14093884496544902529118)) (node (node (lf 1261056276323049492) (lf 128652189450316) (lf 1261056276323049492) (lf 1261056276323049492)) (node (lf 12013887643) (lf 8486484158687564480566) (lf 12013887643) (lf 12013887643)) (node (lf 12986944728738600517664) (lf 130851011412056) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3178789)) (node (node (lf 106113677910169) (lf 774702703892070424) (lf 106113677910169) (lf 106113677910169)) (node (lf 13356277955) (lf 9371927884122838220872) (lf 13356277955) (lf 13356277955)) (node (lf 9076870067985174806694) (lf 8781415872393642328084) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3178833))) (node (node (node (lf 11074183301) (lf 1026904286984699928) (lf 11074183301) (lf 11074183301)) (node (lf 59926672416805) (lf 1116998268757737512) (lf 59926672416805) (lf 59926672416805)) (node (lf 7449747535) (lf 101166210834470) (lf 7449747535) (lf 7449747535)) (lf 1007715)) (node (node (lf 11879456909) (lf 900825483422728203) (lf 11879456909) (lf 11879456909)) (node (lf 1466515) (lf 1144008871808434220) (lf 1466515) (lf 1466515)) (node (lf 121510733373595) (lf 792723703497883684) (lf 121510733373595) (lf 121510733373595)) (lf 2105593)) (node (node (lf 1269787) (lf 1026943869403299936) (lf 1269787) (lf 1269787)) (node (lf 69823216672799) (lf 9150639002936354357302) (lf 69823216672799) (lf 69823216672799)) (node (lf 1859683) (lf 8191020978444014092300) (lf 1859683) (lf 1859683)) (lf 3326251)) (node (node (lf 3422855203) (lf 8043645190834743672856) (lf 3422855203) (lf 3422855203)) (node (lf 15369543813) (lf 1008926169741606988) (lf 15369543813) (lf 15369543813)) (node (lf 109412288176133265261609002) (lf 7453250302382673575962) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3342687))) (node (node (node (lf 900803498022609030) (lf 123154362794024) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 8707709976289488486540) (lf 139646433067048) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 16040845519) (lf 675621317093015572) (lf 16040845519) (lf 16040845519)) (lf 7986798647)) (node (node (lf 10403111059) (lf 109956263641095) (lf 10403111059) (lf 10403111059)) (node (lf 101717107957927) (lf 8634112148975479734316) (lf 101717107957927) (lf 101717107957927)) (node (lf 1843421) (lf 1071947979906990118) (lf 1843421) (lf 1843421)) (lf 3383707)) (node (node (lf 1279072873855795212) (lf 1117018061242564708) (lf 1279072873855795212) (lf 1279072873855795212)) (node (lf 17114325151) (lf 1144019866924712000) (lf 17114325151) (lf 17114325151)) (node (lf 59930162274341) (lf 720652912099065868) (lf 59930162274341) (lf 59930162274341)) (lf 3359031)) (node (node (lf 55528357437477) (lf 1026904284635693080) (lf 55528357437477) (lf 55528357437477)) (node (lf 1646665) (lf 1144040757645852748) (lf 1646665) (lf 1646665)) (node (lf 7315742765) (lf 828755800930730020) (lf 7315742765) (lf 7315742765)) (lf 3359083)))) (node (node (node (node (lf 1106053) (lf 3187075) (lf 1106053) (lf 1106053)) (node (lf 819750800901554310) (lf 9372062965723380514840) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 58829979607107) (lf 9150612004428334268512) (lf 58829979607107) (lf 58829979607107)) (node (lf 16040943823) (lf 891813892429758502) (lf 16040943823) (lf 16040943823))) (node (node (lf 385035) (lf 1035922481355735084) (lf 385035) (lf 385035)) (node (lf 16040452267) (lf 7379517379178834346028) (lf 16040452267) (lf 16040452267)) (node (lf 1802388) (lf 101165137199126) (lf 1802388) (lf 1802388)) (lf 1007709)) (node (node (lf 10671562903) (lf 1144024265844047944) (lf 10671562903) (lf 10671562903)) (node (lf 105565532897432) (lf 8633977046484216512566) (lf 105565532897432) (lf 105565532897432)) (node (lf 17114587343) (lf 999903580008464446) (lf 17114587343) (lf 17114587343)) (lf 3522841)) (node (node (lf 14966579355) (lf 864774695634141208) (lf 14966579355) (lf 14966579355)) (node (lf 9445602264933595545776) (lf 981894675969966152) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15504007367) (lf 6272586620770541846548) (lf 15504007367) (lf 15504007367)) (lf 3227975))) (node (node (node (lf 1409392645) (lf 126452897726475) (lf 1409392645) (lf 1409392645)) (node (lf 11745468587) (lf 1008906378532012072) (lf 11745468587) (lf 11745468587)) (node (lf 44535388872717) (lf 9372063010803357253738) (lf 44535388872717) (lf 44535388872717)) (node (lf 17248936145) (lf 130854232637528) (lf 17248936145) (lf 17248936145))) (node (node (lf 1695903) (lf 1026920779659116598) (lf 1695903) (lf 1695903)) (node (lf 106114751766673) (lf 8265042159511796252716) (lf 106114751766673) (lf 106114751766673)) (node (lf 1549291054346862616) (lf 1071941382837223450) (lf 1549291054346862616) (lf 1549291054346862616)) (lf 140204310388959)) (node (node (lf 88520954929289) (lf 1008926169741606923) (lf 88520954929289) (lf 88520954929289)) (node (lf 103366039781530) (lf 8412724203990356328502) (lf 103366039781530) (lf 103366039781530)) (node (lf 123710025212113) (lf 5903624713299868942348) (lf 123710025212113) (lf 123710025212113)) (lf 3162407)) (node (node (lf 123705863905425) (lf 9150359763266782461976) (lf 123705863905425) (lf 123705863905425)) (node (lf 15235342531) (lf 9150593976835685220424) (lf 15235342531) (lf 15235342531)) (node (lf 2040039) (lf 828750302432985110) (lf 2040039) (lf 2040039)) (lf 3277139))) (node (node (node (lf 188423) (lf 1116976278524854283) (lf 188423) (lf 188423)) (node (lf 11068532859376786292772) (lf 1008916274136809512) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 6375989319) (lf 720652915320291340) (lf 6375989319) (lf 6375989319)) (lf 679987)) (node (node (lf 14026940553) (lf 1008911876090232839) (lf 14026940553) (lf 14026940553)) (node (lf 169328146415636) (lf 8634058105779951190060) (lf 169328146415636) (lf 169328146415636)) (node (lf 999920078253801626) (lf 909817293809729572) (lf 999920078253801626) (lf 999920078253801626)) (lf 2105537)) (node (node (lf 14698143899) (lf 1053965465221333003) (lf 14698143899) (lf 14698143899)) (node (lf 12953575607) (lf 8043681241621995257920) (lf 12953575607) (lf 12953575607)) (node (lf 6913024067) (lf 6125012663782550487052) (lf 6913024067) (lf 6913024067)) (lf 3457325)) (node (node (lf 12013838499) (lf 9150449835259330035736) (lf 12013838499) (lf 12013838499)) (node (lf 56630151028807) (lf 1117012562409111628) (lf 56630151028807) (lf 56630151028807)) (node (lf 131407411962059) (lf 828753601639006240) (lf 131407411962059) (lf 131407411962059)) (lf 3514795))) (node (node (node (lf 352267) (lf 126450682626059) (lf 352267) (lf 352267)) (node (lf 3288719403) (lf 1053962166686400552) (lf 3288719403) (lf 3288719403)) (node (lf 53331750395921) (lf 765693309640589332) (lf 53331750395921) (lf 53331750395921)) (lf 17114783975)) (node (node (lf 1220629) (lf 981894679258415176) (lf 1220629) (lf 1220629)) (node (lf 135802505339063) (lf 9371999926323713490988) (lf 135802505339063) (lf 135802505339063)) (node (lf 69825498701855) (lf 1071950178930245674) (lf 69825498701855) (lf 69825498701855)) (lf 3293453)) (node (node (lf 2214846491) (lf 1053968763756265483) (lf 2214846491) (lf 2214846491)) (node (lf 1581121) (lf 8634058116775067467840) (lf 1581121) (lf 1581121)) (node (lf 13134568224772871192612) (lf 7305649320498383061004) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3522871)) (node (node (lf 88255274378863047984037892) (lf 8412697165899917639704) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 48933703852101) (lf 8412724223781565628506) (lf 48933703852101) (lf 48933703852101)) (node (lf 1941739) (lf 792723700276658212) (lf 1941739) (lf 1941739)) (lf 3506539)))) (node (node (node (node (lf 1597573) (lf 3416479) (lf 1597573) (lf 1597573)) (node (lf 8486322024707295297670) (lf 94563100622888) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 129207314800843) (lf 9371981940512506298464) (lf 129207314800843) (lf 129207314800843)) (node (lf 17114718415) (lf 999900283486847014) (lf 17114718415) (lf 17114718415))) (node (node (lf 1187979) (lf 1053936880133685292) (lf 1187979) (lf 1187979)) (node (lf 1450033) (lf 8412535047308448284716) (lf 1450033) (lf 1450033)) (node (lf 14966907031) (lf 82472499609622) (lf 14966907031) (lf 14966907031)) (lf 2105565)) (node (node (lf 12282224791) (lf 123151745384459) (lf 12282224791) (lf 12282224791)) (node (lf 1116998273120780440) (lf 1008906378532192310) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 53332690051161) (lf 107761267048516) (lf 53332690051161) (lf 53332690051161)) (lf 3375389)) (node (node (lf 1318945) (lf 1008889885857480728) (lf 1318945) (lf 1318945)) (node (lf 9445602263833815416992) (lf 1053952271081635912) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 16040911015) (lf 693635712381304852) (lf 16040911015) (lf 16040911015)) (lf 3457353))) (node (node (node (lf 4630814725) (lf 864774695634010119) (lf 4630814725) (lf 4630814725)) (node (lf 15772016811) (lf 1116992771199516712) (lf 15772016811) (lf 15772016811)) (node (lf 100344237589254090412032012) (lf 101164466003980) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 15906513073)) (node (node (lf 2214731789) (lf 1053942377423388726) (lf 2214731789) (lf 2214731789)) (node (lf 864788446912544912) (lf 9150485875051465343020) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 52232909840411) (lf 101165808287776) (lf 52232909840411) (lf 52232909840411)) (lf 1153061708850118846)) (node (node (lf 101715631349909) (lf 1035947770123173978) (lf 101715631349909) (lf 101715631349909)) (node (lf 12953559213) (lf 9371954895824997842998) (lf 12953559213) (lf 12953559213)) (node (lf 123709890896033) (lf 6493920523659648335884) (lf 123709890896033) (lf 123709890896033)) (lf 3309863)) (node (node (lf 1008894837821472912) (lf 8264961083723387158552) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 55530236715075) (lf 9150611991234194735176) (lf 55530236715075) (lf 55530236715075)) (node (lf 16711983305) (lf 828750302701420570) (lf 16711983305) (lf 16711983305)) (lf 3359067))) (node (node (node (lf 1237127) (lf 94560953106443) (lf 1237127) (lf 1237127)) (node (lf 97318390292645) (lf 1117002666804314152) (lf 97318390292645) (lf 97318390292645)) (node (lf 14027448519) (lf 792710509358350348) (lf 14027448519) (lf 14027448519)) (lf 1859763)) (node (node (lf 7674638256168252833928) (lf 1026926274868150283) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 34638307680279) (lf 8486511174787770613804) (lf 34638307680279) (lf 34638307680279)) (node (lf 6510321755) (lf 792724803009511462) (lf 6510321755) (lf 6510321755)) (lf 3252619)) (node (node (lf 2214813709) (lf 1144037459715145824) (lf 2214813709) (lf 2214813709)) (node (lf 106115691372703) (lf 9150485886046581620800) (lf 106115691372703) (lf 106115691372703)) (node (lf 15369789603) (lf 7453178237092054122508) (lf 15369789603) (lf 15369789603)) (lf 3211569)) (node (node (lf 15235080355) (lf 8265042148516679974936) (lf 15235080355) (lf 15235080355)) (node (lf 12027736546106338197510) (lf 1053965465221333068) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1071986469458690250) (lf 891813892027105312) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 3424613))) (node (node (node (lf 1400971) (lf 139646432772107) (lf 1400971) (lf 1400971)) (node (lf 3154468903) (lf 1053965465221333032) (lf 3154468903) (lf 3154468903)) (node (lf 12396644407632502259728) (lf 891794099207192596) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 16577781943)) (node (node (lf 10268876947) (lf 1026930672914726919) (lf 10268876947) (lf 10268876947)) (node (lf 105015642841239) (lf 8043645207327418089526) (lf 105015642841239) (lf 105015642841239)) (node (lf 123710025195727) (lf 909823890879496240) (lf 123710025195727) (lf 123710025195727)) (lf 3260687)) (node (node (lf 2080595991) (lf 1117019160754192486) (lf 2080595991) (lf 2080595991)) (node (lf 1441187619047604256) (lf 8486511185782886891584) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 125909316706469) (lf 828753600296828940) (lf 125909316706469) (lf 125909316706469)) (lf 3350935)) (node (node (lf 125355869642914) (lf 8412724187497681911832) (lf 125355869642914) (lf 125355869642914)) (node (lf 110514274869385) (lf 9371954915616207143002) (lf 110514274869385) (lf 110514274869385)) (node (lf 1941677) (lf 101166076330020) (lf 1941677) (lf 1941677)) (lf 3342703)))) (node (node (node (node (lf 1204363) (lf 3539325) (lf 1204363) (lf 1204363)) (node (lf 162730942472230) (lf 1035922479140667432) (lf 162730942472230) (lf 162730942472230)) (node (lf 1053962173398212746) (lf 9150621013826612281444) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 140203773485231) (lf 891813893100847152) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1695889) (lf 864791188308672523) (lf 1695889) (lf 1695889)) (node (lf 35737416605713) (lf 9371765739143089799212) (lf 35737416605713) (lf 35737416605713)) (node (lf 14899789974) (lf 738675010411200538) (lf 14899789974) (lf 14899789974)) (lf 1810621)) (node (node (lf 48929945346069) (lf 125353654517836) (lf 48929945346069) (lf 48929945346069)) (node (lf 12684976283) (lf 1116992771199696950) (lf 12684976283) (lf 12684976283)) (node (lf 53332689952801) (lf 111059801931850) (lf 53332689952801) (lf 53332689952801)) (lf 3490077)) (node (node (lf 6509830161) (lf 1116976278524985368) (lf 6509830161) (lf 6509830161)) (node (lf 5570601027) (lf 8412697192288196706376) (lf 5570601027) (lf 5570601027)) (node (lf 127008828350631) (lf 7674566191972782178324) (lf 127008828350631) (lf 127008828350631)) (lf 3342667))) (node (node (node (lf 13221568645) (lf 900803497686532120) (lf 13221568645) (lf 13221568645)) (node (lf 26941055131685) (lf 981890277923356712) (lf 26941055131685) (lf 26941055131685)) (node (lf 1695823) (lf 999876091345354764) (lf 1695823) (lf 1695823)) (lf 1007735)) (node (node (lf 5436088337) (lf 1116992772475125814) (lf 5436088337) (lf 5436088337)) (node (lf 1499315) (lf 1026915279751970860) (lf 1499315) (lf 1499315)) (node (lf 104576584825608357357895706) (lf 87970057748512) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 17249067257)) (node (node (lf 828750302635278484) (lf 1117012562409111563) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 69823350956087) (lf 9371972910223507357750) (lf 69823350956087) (lf 69823350956087)) (node (lf 1153045214564941984) (lf 7305577262904345001996) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3522857)) (node (node (lf 1008911880453030032) (lf 9150404799263056248856) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 13490495683) (lf 9371981927318366765128) (lf 13490495683) (lf 13490495683)) (node (lf 61030211084363) (lf 720660608680460314) (lf 61030211084363) (lf 61030211084363)) (lf 3490139))) (node (node (node (lf 684626317392527492) (lf 109960223064104) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 103915728511117) (lf 125351037075496) (lf 103915728511117) (lf 103915728511117)) (node (lf 14966972619) (lf 909804099670196236) (lf 14966972619) (lf 14966972619)) (lf 8121147495)) (node (node (lf 1812127763) (lf 1116998269764829248) (lf 1812127763) (lf 1812127763)) (node (lf 11437512784544503578662) (lf 8486529189186280128556) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 794717) (lf 909818393321357350) (lf 794717) (lf 794717)) (lf 3350935)) (node (node (lf 6241394701) (lf 1053967664244621323) (lf 6241394701) (lf 6241394701)) (node (lf 12819292335) (lf 1026926274868248640) (lf 12819292335) (lf 12819292335)) (node (lf 15772442819) (lf 6051252709085342334988) (lf 15772442819) (lf 15772442819)) (lf 3424565)) (node (node (lf 1351717) (lf 9150485864056349065240) (lf 1351717) (lf 1351717)) (node (lf 13893165251) (lf 1053967664244621388) (lf 13893165251) (lf 13893165251)) (node (lf 1071985919098699946) (lf 7305793446681575456800) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 3359079))) (node (node (node (lf 5167751181) (lf 900814488306286603) (lf 5167751181) (lf 5167751181)) (node (lf 7449468967) (lf 1117018059967332392) (lf 7449468967) (lf 7449468967)) (node (lf 123709085524113) (lf 999880490264281108) (lf 123709085524113) (lf 123709085524113)) (lf 25233924214)) (node (node (lf 84022336846697872777953286) (lf 1035937872303685643) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 9076653869361651925142) (lf 8633941017687197483062) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101321375) (lf 104465953783870) (lf 15101321375) (lf 15101321375)) (lf 3211543)) (node (node (lf 6375596055) (lf 1117021358502264843) (lf 6375596055) (lf 6375596055)) (node (lf 106115691389089) (lf 8486529200181396406336) (lf 106115691389089) (lf 106115691389089)) (node (lf 1892455) (lf 8781415867995595816972) (lf 1892455) (lf 1892455)) (lf 3506497)) (node (node (lf 125355869642884) (lf 9371954879332323426328) (lf 125355869642884) (lf 125355869642884)) (node (lf 14027399365) (lf 9371972930014716657754) (lf 14027399365) (lf 14027399365)) (node (lf 61030076833839) (lf 882795692824231972) (lf 61030076833839) (lf 61030076833839)) (lf 3252619))))))
set_option maxRecDepth 524288 in
private def p35188 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x144a7d0c60d1f3f1b0435d47758f8a1dd21cac6970d3e0e3a1c6c3950d320e323cfc7770f3d3ad601e8eb480bf00ec02f4f9d83d2392a7cdc5b906213e6602c859704213e5e0c280b29f2b042407646f787ba128a04ac0950dee1fcc3e184f08e831d041164f93851e188a7c8c055007a018a25ac4b9096a1b9a7c7c5b100c53e3637b80949f1700f473b4f8987fa018a7c3c0d51f0b11640594f319e6202027a1c11900263d0a02fc12b00bd3db603786d68de302547b686f09f071ff43f04f6787423d9a105c20b01293e0606a8f7c9eff1e343cdc8110f353df603b82830165107e03c841e9eef03447bb4f7b856602ca7bcc0d1036d3dde1c481b4884701e4211478b8f16203c7bac7a708ed3dce02c828501653dc60bc806d01be3dbe16c86d69edb203c3d384748df71bec04a4f6b8d4a13ca7b4c5a903f53d9e2e184149eb3147c7ac4f658de202520ffc1ff04111ff640b87fd0ca13d8e15883929ec30dc415347598a3e11da105c75904151dce3f987728e47025439181a48de7003404a86f30da51d163e287449ebf07341334f5d81c23cfa3cac7770f293cc679880949eb707340fa4e67812a399c2394f59812a11dc733ce670de103fe06f80fe9e1f0164787422780de089a39ecf090e7a20223aec8170eb93d5e14d83788e7b1fe439e821a9eab0ac40fa46ef8e8a1f143774f53831206ea7a8c8050ef93d3e4018f089e9b19fc7a5c6931006205c40a4f498ff21cf27a3cf2705993c3e1428f0e8f73205c3dc4805900e201237cc6f901293d1623e85449043208c4108f029e87032c097805e9e83116c05940858186021279fc05703220bb408c4741812a1bcc3a04f3d80aa033c20280669e7707242c1820c8e671ffc3994101809e040236bc04f0dad3ce61658f279e0219fa375cf270dd53cde3a08f279e4e0a8a09ac03b02691d763ae82ca9c9f1d5415146e78ca21a4c72787fa8d571b9c3554f358dce3c0a799c8110e811d663ac87329e5b01447964f318de2203c3744f2f81720914151408580e6021236fc795012a1b7c37d46f58dea02523c7c7ff0f1d1cde39b87c50f253cb60e482089e570e841eb4f29807a39d2793c8110ead3c9679280948e031ffc3804f258e021d663ff86f48daf025437a86d70e020412152c0950df20a9436ec6dd0eb11bf640786fc810b00e40424f1b809e3c6a791c29100b20bac10747138fe61c4a790c3f307913c7e02a805e8e2320443884f11901e1e2a379c8110de51c8e78887229e3b026c15b4f1b81be3c6604a86f50dae1c040804f1781c20462381c7030fe61cd2741c0791d053c5636e87369e2720943f4c8170fd107fe39b80950dba1be20fbc1f7002a07fa3aac0950eaa3c4640786f09e1f072c107406580aa0192340c65d0d021aa2786c017005207d272fc03f1cbd3c2e35486e790421b9c409c8130d2538fe32e8e3e9e13197433f476f8d82184c35b46e58dca1dba783c1d503ae1962340c68110413b6e26f8eda9e0b04441804f038cba3baa780c8031dff205c3ae46e1900a1b843be83728d031b9c40086809dfb0a5c1b94efb81a606ea777c6930a523bbc40a4ef981de0b3277bc66d0d960c243424ef58cba1a02779ce87005507e60e6804303f13bc633286aa8ef31de43b3c8230ecd3bbe40b87c89ddb06841ba4eeb8d0e1aaa774c6610cfd1d7e3af83750dc21df2773c82110461d6a772c2cd1d131a4c744875e9dc71394770c48f1dbf03bc76ec2bb05993b6e0ce85269db3080c16f470d8cd21ada371c6e30e193b5e02381f88f6f208c3db4ed581a20ada769c32b065a0b1411d4ed19d921962767c71b1d9b201c3af4ecb856a0ab40594ec9804a009c2b14ec783b60a3c11d4ec5851608ea761c525100a201c3e54ec18cca0cfc16f4ebf839e07341974ebd86560cbc75dc077039a0a3411d4eb986aa0caa75bc49701d93ad602a80cd00bd3ace34b869f09ce06e40db8187071d3ac607280fa9ccb0eb47324eaf80f211741d684229d5b04a4755c0e101f53aa607d802503f53a9e151872f8e5e203c3aa4ea5866a0cba751c09b013e144c33884a29d431b1474fc3370d413a7604f80af036d3a4674884a29d37016c33a83e4826b0154065813500c13a663c88e978fe61c0a74ac3e50b33163c2cc86589d2701dc1974e91831219c42894e8f814a02ac0154e8d8ae23a2e34987d71d13201c40c4e87839e074432c4e858cea127c02d845d07c93a0e22f84229d03032c0c2812f036939fe23380b29cfb194c2504e7b89da14a273cc0cb030a04bc0db4e778196015409d805e837f026405381ba837306fc04d81b89ceb015420280629ce70d5460e4e718cd21a12737c0ad037539b602a80cd00c539ae02a840300c539a6239878b1ccf203c3d34e6580f2117420d45398a7214dc3504e638942127c33a8e609caf01e41d48e569cc3115c02d83f3074e0f9272fc055019e10040314e5d831214d472dc4590a25396602a845707f60f9272bc455083539563498373102a205c3bd4e5389b21a2c20685e51ca312ec34987b71c9f208c4094e4d8d16179420685c89c9719fc2b58e4990061f5640b87d49c8f1a4c3a787f91035391634584d9081a1302721c5a31c65390626b84bc9c7f19fc3548e3d900238ee41188209c73129c3414e378cc21a0271ac645059538ce0e9828b042d) (ReplayFast.packedGroup 6 0x1314261850d1246371c6ab85ed051e41147b18890a0df1a7c348806d00d6059c0cb8393124617b41588890a0bf172482f867120de257435083351122179c4b785530c1a176418d86b6a0df172482f85eb20d32244831c3350d4121be11a85d88b93137c437896f0d1219c4038806f0d26204c39087e70b9217ec35b835520aa236a437d05f20c641a446d886f0d4141b6349863f0cf921be035806f20aa0cd438e88910e9e094c0f2886ea0d341a449c867106aa41ae28386b8a0d3418c82f86a10d161a4c39090530666236a833c2350651418e83188db20a61c8427289390d161a4a832c5b512b9418e338835520c3183435b505f8bc2416482685ef0fce25bc3448812a0bb073411d505b80e201bc825505989ba248a82bcf4b0cf9415626f905380da01ac828c1a102cd413e22c848301654126038806f0bf61834824504d80e201bc2fa85ef12ba25bc825c54b0b9541262e4896ea08f01443c9878f1e2a1bd40018208a08b01cc06280b2a087004c0fa4f839f06161a820c0c9207f0114043503d808e07ea7fdc0d31ff540ee0c480d31f09205602788151d3204121a4c27306e20d2281cc5590bad40de05c84290066390281ac4e302a6004c04345438072021a282c505099514f62a186970a7940ce0668e6b807e39aa818c12d023140be272848ea05b138c27a84caa05702ec019842f0101189e31386a09f5b15847d645a18b3a168432c50298ac61962813c0d10369409605681b4a04713f429d5021875e196280fc06f04f21d02396c72d00190e2e1c583870d41407622b83e4a037101403350198c2e1ad280bc28701a20e0415b501587ea0f92809ce89059d404602b81910165403e33886c309fa1ae2806c1930231402e3bc8372a013187435a4feb8bde3faa803c1331e7e004c78f50058bde400e30685da9f2f015c7cb50018a9215ba7ffc0b109093ff6258814a9ff714d40dd4ff98d8a1ada7fbc36d057e0cba7fac35301653e1e14381951f0d39fe0ca8e7e9fe715642ee4ff18a4611ca7f7c39b07a13fb630780b29cff0a5473f4feb8aa617727f4c5ef0bb939d60678e749fcf0b2c77f877b06e53f9674381fa9fc704047f0ce970db13f7e22b84849fbb03240434fdb83fa3f6601483c89faf3afc0fa4fd5823606d27e9c4e11ec93f4674381fc9f9f11947e6c3a707c93f2e01e8f1e9f9319c435a4fc78be6098a7e2c1911f87038408c426582ee037c080426184ca1a741304f37839209bc11f8f369f831e9c2394fbf9d2e04027dec6b3052a0db27c7ce8b0add3e261b783109ee30fd471f4f6b8be6099a377c6ef04513d9e06981b69e6f3cdc1144f658d261e041ba4f6187561962356c2950d5a0db2738c6bf1ce13cee361867109fa1ad279ac6fd02013cc616f8f2b8ece1d6a778c03b1e3d3aa606984849d2b1cd474b81049d270384742c12d01f50c0e33c830485f70bec32a83028e6f1cdc1e94e4180d63cc20ffc05103fd082e028820a8d571a1c3554e3f80b63a52411ce8509411d662228758903f09cc7b0481d80e23d9a40dc4531ed5206613e8f70902f014c79d481588963caa408c6871e69203e3438e3e900f01d474947ff808e3aa23fcc0551f1d1fde02d8f888feb011c0fa46818d0e1a023f9c6871de1173634485cc8b931a242e445cb8d12172a2e3c6890b8d171634485c4897f1a2c25f44bb8d1612ea103c051040d02060358080845301bc114414b80da052a1e9c05307a5104e038841287a3014c1e843d780a60f5a1eac05307a90836028820c841301441044105809e0412081c04f020510460388410845b01bc116441580e21052353c6870d4d130634584c0897b1a2c25e47e38d163902354c6870d5108ae037822a80bf015c02f47d7900e1f8a3b5c8070ed51c2e403870a8f9f201c3eb47af902e1eba1d2c81707491e8640b87a08e97205c3a54719902e1c6236ac7ff0da91ece3ff87b28e571ffc3954799901e3d923c1c80f0f311e063c187808ecb1e0c3b247538f061d4a39fc7830e7d1c863c187208e1f1e0c38747cd8f9e1f323dfc7cf0f7d1e963e787a48e3f1f3c38f47ed8ff21fb23f2c7f90fc91e8e3fc87a28f2f1fe43cb47d98ff21f62328c8230ca11f9e41187e68fbf208c3ef47778eee1fda3e3c7770f8d1eb63bb87ac8f8b1f143fa472d8f8a1cb2244c7f309111f0e3f987c28f6b1fcc3da46d390221b4a3c4c8110f111ca640887288d27207c34947fb903a1a4a3d7c8150d251e1640d86928db7206434946518ff61942244c7af09110e963c283a4801b1b6c00646d98db2003236ac6d500191b4e369800c9f7705e413c83489f73030c01c8f1e9f6f19ac3424ec780ee3b1a762c0771d893ed60238eb0883701e420d408b80e6022a721c0591c85083e02c820e883b01e420e442180f2108210bc059042d084e02c821284230164108421580b2085211dc07704750f9602d83e48233015c08c406180aa0182033c05500cd021e0398086811301cc044406380aa018a0a9c07502a53d760968f5c9cdb00f47364f29819e3ca2719c0591c653ece36186a09f63015c0c2813102313ebe2aa83b29e2f31e40ac8c5e8253061402b81291e2d3eb62af802a9f571d843a7c7f90e9d3ea6366853a9f4f0cdc1314f4380ae06140978f429f4b086415140ff82f2014416c80fe8ee31c043b84fa389a2)) (q (ReplayFast.packedGroup 6 0x9b40bb806d009e1d0c169837f1f7a04ec1148cd719d233f40e485c3045908a602d818708c64114148826d0e860dfc7de813b192a1bd40608c8b19c233b469181c90b8608a414e829f148932560c38fbd089a11046458d228e8701dc14680b28e57046c06f817700da061c7de81bb1ff613f41b6826d050e315c6328c61018235f21dbc74705a60dfc32a8131094208ac251813702760b141db8291041d0ede1918c4d0642061c191805b08c6046c822826d050e312c043802d008a32940278c69194632b46508ca7193e036c03781c9043208fc11387430e561ecc36a81ef076e06ec28a84ae98e3036c06f8d2c8e8f0b4c0c3837f0caa04c4250822b0e8e32546a5828718e1325632a81310946016c25084630276061c82282871919322e0c38ffa9897010c043474785a608ac09886550942061c1bf8fbd02761d1c0608ffb19291d1e19086550262128409d837f030e35fc1488c4b1916021c3a380431912321c10c8f368e8f195425184a10b7a1d1c7578d8f89ea06ea6bfc37f1927061c638c36d09fa06ea115c6550262128425181370276046c1bf818705a6027405a80d3018a03441b686a30a0e1acc1908323058a31c41158c4b18cf319c0ac8c828e8f326c2e18c9284571d1c6bf806b1b1e36946ca8dad04de09040bb80df02023c6437f844d1e6608ac6d44d8f80d636ac6c78da702ee037c13a8d7c9b5701ac137824118d205dc06f81011e321bfc22384411e6636ac115c22b0b7a3aba6bfcd351a9234b46a1806f04de05dc06f8d7d888e3c623a3c0db0e8e42d46bf8d7d1aa209d4223806d02ee3c6285ac0db00de09bc62681771e3231842238c648e8f0b4c85a8159194632bc1378241088e42dc3a38f330eee1d5c30482a30afe080c1088ca0a16f089c0e4820f19413c660278f18a16b056465550b3809615ec0fd4c7198e232940ac8c56a1631b0c35a50af8ab642b633b8658a15709bc0e2823f045142a621382450dd60202853c0b1013e084400a806291ff117447f4f2582e23c9408150a58b8e0ce41118328a1433b343be507b869e25ee15f832892eb06c427390a092bb080c705494d8a9215aa49cc6cb0d41143627386a08873139c246416382c641ec38f806b00da059c0cb84390a1a2534491c4e71e89143638f806d00d641ec0b480ef0f7e14344bd8071209240bc49c4163a14a058c4ba895d1245429683d850d12f61a1c3fd50a3851a0db284ec5ef0d4123fe1d683e4887310e4077850d12f601b4038806b213a253447f84d509ca24e482487c10e4205a284bc335212d42862a2853f072e3e1c1c8509f8bf21a8284ec4e711ff23fc246509b8f9e1faa47fc92309c223fa84cc5f50d41425e2fb86a091ff0ed40358071124623fc21d87a30a1a25ec343878491ff058c4ae8974887310e447f50958d8e1a823dec2bb0eca0b2a21cc16312ea14344bd806d00e201ac8178939091e13542738923129a11b482487bd0f4610e44aec5e90b66257283ec7a30875419627684d70a4d058e0b1880320f941662f1905a82c741644ae81630bd2248a0b1d065129a139c0b1848ea0cb137c83250938c9a15a2832c50d12f61a1c3d75059924617d4270907d1006419482c894d20ef139c83b50658a1a25ec343833520ca1eba82cd07d10061ee40b187a10a1a25ec036807100d64164824893909ca124c1da83c311fe248c2368436a12319e4252508f8cf20bfa846c3c30921422e1e18494a1131b4429d4f458d9a3d12843c4e90d4d421615d9083867e0b82840c7850fda172a83fc4e7091d41f62868f0912f51d263f3874882c7058c83dc4e11245058e077806d00d6058c0b450778d9a1a820b1c163127203bc03680710e3641dc38b50798cf2044417f50778f6e3b34260904d8c9e0b320b1c16301de413283ac2351d494136286897b0d0e1fec38f904c912313a426641638bc2058c4a684e30d9a1a8419a8890a0e7154c2eb4891912217b449150658bda224282fc339065525be38f87fa82c7417c077806d00e201ac0b181690e361c7438b88050f461edc4b7851d097e4192838c3b5091939ee33c81110941058e82f80ef00da01ac0b1850d12f601c4035871d0e421e8c3e88e7b20cb24e4272848d12460ed421b505f81de14344bd868700da01ac82f84a70a4623fc49181630e421a4c2f49064a0d30ae4166505f8a1a25ec32e867d10061c64077904d80da01ac0b4504989da12fa4b7c50d1dea25ea286c6c10a1917262ab855500551436826896f0b9214344a690691272138c27c9049099a417c35d504d8b9214344a690691272138c27c8fa10c1a133435a8653064a17622e4c5c90f7a1fb482650698a1a253427e90689ef70aac7bd50698b921ef43f689231f9201bc2fd860d1c9a25ba824c5c90f7a1fb482690490bce41a2837c61901651726286894d09fa139c2e4853a905f3d441ba45c98a1a253427e86710d6a185c30c86b909ce20bc03484830166248c0c684e1099a172449c504d8bc2413282fc31d0d41414e33886b89b8f0f0c24648db8fda1e122e4c50d129a139c0368071097e13a4338849d0a763984246450d8b921a4428688db20a61c7c3bf81a11b8e3d8e19c83749b8f172433886b70c1a25bc2f289228a1b417c34f85c90d2219c4417806d00e201ac03783550d721adc274846720de1c5c3db84bf1272) (q (ReplayFast.packedGroup 6 0x45a631c86a107060c627bfc57b207936ee33a8c909ac71b3c8894d299dfe0b42692c0ab0132121268fcd1f1b7605646b14d1f82b605546aa4d0d8156016c02b80551a4a04f48178e9099cb19743534cad89be149a64cc2d904fa3c9240cc6750b7502a623691570152129c49440a98152015402d8d1a86f71b7c1eb40a988da11ac1f6837b0d9e18a43608ce5103202a402c805519c502a62588055015213246938cad1a3d02a605480a700b6015c02a8d29094a160c33c867506da326445a4cad874232a47bf8410903311c423583ed06f61b3c36080a70152016402b8055192e338c6488cad0cf220641b68d0c99cb02ac053851300aa01646728d290b06016c02b91691932129433c8675116945a605380a900b6015c848836c86f70fa41f6805506f6345a8b2c0ab003a459278dc019001e03ea635c3a1082131a60bb8f1a86f70f9c2bc83ed08d611c402a8d251a0e0dec416c67119210dee02c805519c6015c64b80ab0152029c00c800f1922144c33c902f09ca1a8407d811b026e32fc4168d0d06f60db2416c04d05b209f44168f24989f1d744014c4d989a31ac624815718d131366268c4f02b23272626c15b02aa31328b3c1eb0bd615c22bcc01d001e15e41e451658bde10728b1c4d70d55458684f81fa9a4b01546924fe785763f9a8afc21919f5457686a82ca9937016c02a8d270b06346a648c05b00ae128a646c05b00ae01546488c87193632348adc58310db086443651598f120ef28abc05b00ae19ac2514e959d2a015c02a91559a0e04846475153823a323a74ac055196d343e74a820c9933015c02a8c9905b2343a8a8c33f0fe60dcc8a7c7811055453676687caa2970d548a4c3330725451e0ff800b07ad4516263841a869305cc1a4514384e207fa8a0c2bf227f0cd4195513d87360fac1e8513b838644e613f8208a26f3a3c1f2513588ca0f922efc5590bbd44ce3609018a2630ea420d512f8ce61ada896cf07041d44ae25b814aa253013c0bf86f8a24f0ec432c5125802a03ea891c4c91cc9448613b820ca23f030c031511d878e011c2be511b834620bc34150e988c2173c1d8841c8b3b13f479d900f0d8641fc72490e90a7604a417b849d091a39842ce8658a2331e143f685c4a0f70ccc83d511790061f542b451158c4a1c32889c3330d414446309910f8cde1ad2886c6790cb144162f491049d3f1b4474f510b80760192884c54b0ad1430e33983592185441e26588ff094944161dd8568a207061c3a147db8f4a1f6a880c5ed00fe1e143d1843ca1ff19e424e44bb89ae13b425d50fd8bd6079c14d8254a1f70cfc1ba50f9808a022a7f9c07900ee3fca87bce071c22170c70c50f581de0b3a879c6db1d9a0b2a878c4e90a5143be25390ed89be415a875c6670a9a1b9a3b7c66f0edd43a627e867109413f2e2f78fca924f17b449350e78f5e200c3414d919b3636440ab8d38a197138c86550e58cc23d32871c8030cfd225e03c8077112d438616690df8eca203433e48978bd217944468feb112d437676682cca1b7138426d8912a1b301cc0088077004207ec13450d78ad643563ec8760a17b0cdc0398077056242f2869c2bb01e60b3237bc6750ded434603f840d1ae1433e6cc81571a61433627181b6a19701e403a84f9099d249e03c80770bce17ac49350c9881a17127b8c66b09223dc425150c780f201d427284d0a18b10342e550c38d8a1ae22c6c58d0cb1430627487f2a17f1b1c7db50bd8bee099a85dc7850fb215a285cc69f0d2e0e540988392a16f1fb42e350b58aa21962854c8db0b8d3c5e78b867e924f249c7f5891ea02b01e403a90038a0e134a7e5c07900ee400a7a5c66105c23cde33e8f178dca2032724c4fd0a7d35660ad81551ab138c619b82b1072d36b634f83969b57183431e4da78cd61b2e36586849acf05646b34da58bd23d326c7c28b03a608426bfc28519d935f6088848d0942128c2318cae9a973bfc3d7824b05a107660ec81db0cb133b60e5821099bf11241d083d71efe1052657c3a7202932ae0688389056d32a622683a10b060f5a653c58307a9329633186a899470344650c187016532560688c93831202ca645c0cb1f952086410880098f3392433f42e580ae0b9263ac54b0add31be3a180b300ea0cba633c427084a34f2377c6ef062d1d1e1dd840d1c611cae7a58e368ddf19ac0c381bd0d920fce187868485cb016c24f42dd88ca1ad214ec0d3018a350a116c2dd0c8a0b92114c37f05a608a4187422b806242a2114c65506fe061c169813b026e04c425084a308c6016c1158fbd06461d0c114829d1cca08b46548c69194632bc017827b0b860fcc3958291050e328465281c901720904377808087e7118c213842919560fcc653422d823604ec09b81310caa1284251822b06fe0c8c114829d1cca319c03d818708c6016c3a182d306fe3ef43a38f1702b205dc06f81010dfe1e6c7998c6f190209ec2e1844d0826002c116474788c6056463c8427085231ec63a83f38a6a0fcc242472b86fe19540988c9309410ede3e687fa853b061c6c7422985a6061c1bf8655026212847de84a308c6016c11587430cae0edc3a3817701be046c08086ff0e22052c2588e650bbe04ec3959045050e0a441368f330e0208a467b8ceb19be07241138c4b047e333a114c05b030e118c82282870522) (ReplayFast.packedGroup 6 0x38c263ac5e318e91b2e18686ca8b3b19c42ce51ab867e1fca7dec1951f793fee0c48ffaa00f033480351a7819a1fda75cc3331d71461e3629186a0e717c48394f1b8b223c6a88fc6c91f6d225e2f68896a2231b0488840398072447a8c9c30d1b4d3f760208fdc9d8f1744763470d8d7e1c32675c087008a46923fcc5ef19d61fe403580710bee17d48c981f71ae1464e2fa85f72325467e20e919d8752124a3fcc5f719d601ac03785f50ff2027c8cd841d0052005c8cf47f98ff233ac035806f0bee17d40fb919ca33f07f48ced1931ad51fe62fb87f920b7005400b823b016210723fcd05b233e1784344807100de1fe48ce8162a33f467c2fb85f519d601ac0fe919318a1467e2fb8ceb00d6073462885f5232533ae8d3919f018602742fb8ceaa353192c2604ceb80e201bc0458015047633aa8d3d19f013e107400b85f70115467e2fb8088a327467c0f481e51115416e82d869b0bc201c4035806f232546960208492a3471a6c34a853aa337027404f823b005210728c9d19b0bea257c0f582530e9a1d4476687a508760ed48c951a188ce0a3c059519f90d607ac42b4cf7999e086467b519d8a9a42028cdc5f711294666343868b1285465e32a8328a32b07ac12951938926464607782d0a31f201433f505b8bea416a128ce4704a1416e48e85f70bc201ac03788830bde07ac49282530e92416a8c6c2bf05f9462e0f48856a31343fc094518786b244ba8c2c1e70bd625328c1c285042946060f385eb043a25343ea873aa2ff009400981fa9ff319c47fc517d86560cc419a8ec6a2f7004c01383c885cf0b9c10951798d36123a8bbc1cb04251bbe1bf86eea2eb0324044517388ce06543598512a243072489051718ce2141c24e4dbf8a0e13326b3c6c30d7131966328d671b7d3af619782571d7945be0e1827d040d150e0618542a2db19647b0916b8aba00aa8adc6cf0c7910461ce8425082145661b68333065d450e2ca9134a273033c20280609d8b074c762511788be132428950cd81ce3cfa818d0cd02a53e2600b80fa9eff038417490309e5b08d41314f1b8ca63c1c14282109d2b0fbc217803308860e6c89e91590f19037e03680df02ee1bca36fc06d00a605ec36f913c9b3b00fc20180609b2717a42b44d7d8cbe152488b867e886f137421b46e785761b9a6adc5e91c95349e2c1913898f7070c63d4d1d8dd621b21dbc3b70a5934362648152998305c46604cfd83ea15f2673ce9907ad31960ad81551ab5013602680ef18ca20b605580a700b6015c24f902f105a144a66bc0ef0921330605e8f18993703bc2474c978d821a82646c0db020132260bf8100990340bc72b4c7fa0fe1212632c04d18bb03bc83f4c5380d609c405c86fa926f09c413b8ce8911f19d4252486d848a0202429c7c709e1210e3b282d09043195425247299a060fac680404d809a13a41724579839207fa299c5eb03d60b441bdd0d50ae10a9613b8f2c815319e46be404d8152210c02d8055009a0a942998d1b1a320fbc1bd8d108a670a9402a85331a420fa41bd8d168a670a9402a83ed07d634541bdc6cd06f50f3e4108f0886f7122c2a281371e350a9602d80550547340c68383ed1a09013605482e500b6016402b80550a6614d40268d0319b2050c74a84fd1f6e214c426865d1e12200471d8dbb0d4e160c425404d8152210c172837b07ce016c02a804d054631fc62e83eb18b50a8e02d805900aa0074007801b079231fc62e8c530c7618ac7bf85a918ae31948ad8c50809b0dec1f3853500b6016402b8055009a0074007801b00d60a8c66e8c8919660fac31d862b024205c405b8cdb19ae339c1e48f7f04ea11442d98cc31e4a09141698f8905490a8e1f3853500b6015400e800f003610e41e48565079e32ec05b8f7f0c76333467a81c300620864122827103de0a8c3948756879f0f9c2bc800f003a0f241da85350a5e11a400d8f7f0c7618ac2d485b3191a0f3c49084fd09ea32444bc89370cf21a1c26c831122023a7c44743cf80d6015402683cf0b06330467e8cd502e202dc1388219048a393a1bdc53500b6016402b8055009a346c64b8ce3197e05c463f8c6300d602dc4368d17073618ec3158cfb1936349c138845106f521b602a83e700b2338c00e800f00360f247bf863b0c5616a46698cfb193621b263fc099001e021a63dc219228531de7938edc98c334742148c6092af0afc19548ab8c8a0b32054c0a922ae25444168c9112ae19e478488ab100631b677f8edc9087210c02d805518ed21c66c98d9d02ae34fa421d1570152015463f884310e231b463d83ed1a1921c602b805510e204f2636c05500b231b402d80570c5632042c1894b18fb19d4251484398fa41fc42184ad12a131f602a8c7c9a4b19f4328880090e314d463e83ed18f502a602a8871015231f24b9c7910f1e3a5c37a8001020102a6438851500b601540548d1a90e314548ab80ab014e016c02c805700aa129c6dd8973093e20b464885130cf240bc45d80a919ba080c43846258ec23d2410e452b8a96178c2b540a98152455c312852b094e324433c84df117614a48a68edc8a57015429587cb100a1c2c0938d251a0e04dc65f4d259c722132691c6530945189631283e71a491896054915700b201546708d21094e36ec1f589731a2a122c2c18d23034218a446f86252225)))) (q (q (ReplayFast.packedGroup 6 0x196420e855d013e00ac989cceb262309a4987c4e520bf012c02384929e0713b43dd882720923c0c0a3905ea61b17d467e530b867e3952984c2bf0cda1962983cecd2559475e8eb823aa607179c98151cb8bea107c210845508c2472c67e5305815e054a981c4ed1e254c062fb91caa5ff0a5c370c6e10cfd4816902929ea5fb197c7a652038cba178c901929ea5f70afc1984fe7867e3f9a63cc5e318f2442297cc67525dd4bde2f292069e274a7c78992e6a5eb17ac3d752f383d607a450952e58d820ccc1aa86bb24aa118430c92e508454bc67459108a5df083c2d351d78aae475a71ac7651c694bb622a841ea5d71f3c3be52e98bca178c5f1497b867225ea973c5fd0cc61a9a692c2bb1a494b96014823aa5c7068490452e182b210ea96fc07f02d54b76012823aa5b71a6494b52d9a36e2f8c8fa8c209fef054c7fb832ca5af1fac3e7894ca5ab200c0798d28a33745942fb869d0d2a01e435d925508c218648cd80b2a5a7088c83d52d183d2289282dc67700f241ec82d81d924b600aa3efc7df10014b3e6df831d0d714b362a4865f1c954b2e3ec894c8ca30aec3338650a5930ce477e50d590063bfc165864d1c950ede86a82d08347068c1db52c781a2409415b4c4f989e38da962d0a105a14b0e1da9108a58319a435a52bf85764af695e876105954af62a587d90ad54aee0f586671c954a8667e92a08fb710ec3ed856ea5434a8420e52b98086022a95bc6891e9d4ad60f5924aa567179495252b1836214fa957c1eb255b0aec16552ab83d61a1c421c8430d254aa6578929f15d14a9e3448ac517da2f942f392a58f0a1fb494f52a3866624e294cc5e3253133f6014801719f94a86058809f252d4a7e2a685fd0b894a7603f843a8f7b1ef4349501395862fac58e81eb0d0e0aec809529b86660afc1a7832a95c32b842f585e915852b8657085ed17bd4a662f385e5157d4a5e15b9266a52b391c129529380fe1fec3d2843a99fb0ec41d48cfca52301344504f69a4fa3da41b6528fa4ee1a4a936c2bb24d94a360d08f64a517178c7a752778eca1e0419a81a106ee0de415c829724ee0b2a944c33f1ec94a1e86a82cea50b07a45234a4983d22922941c29704c54a062f291b38bc62d7a8cbd0ff236612741b69196a4ff191433f527d813a02c4155841d04ce005c0434f698d9e0ac4933826304ce10740218029010e027406491cb1ed2188a904c33f24110dde390878103420cd47528329028e0ce4828837700f60a5c133527b8bca178c5e952798bca178c5f0527783be098a93ac3b124e6107400a81d1013e021c13452738762158a938c65f0cfd49be32f8c76a4db077c165526b8342415c33e880310161c643e69051086214b2934c6cd09c6418a933c45508c218f2932c1510999498e0f4894c9b4b1a1c32e8da49d73195475c526180f609aa92fc5e91af949761b186730d7147d62f291f4a4b70afc8575259875a117420e4ff782a63fda92ad1970d7146ce92a91b2a4af0afc1b08328a4ab06340c88821065d46ce194832d0caa46ca929c65d0cc6307a928cea5065206340a9524f83d2492a926cc4f1e11492e344854b0bc64926745856a989f0aec62751198d12152c2f191189a9f01b403581631b1e160c6a752478aa2491633a8658a313462424f52438342066c4fb5241a3e619f28cec079005603ec8ce523f894e12ac4ec523d815e0db291cc0792472123291dc6710cb148e61d4802b01c6123a91bc7eb0f9e442291ac0e301f548ce3609052a4631afc8dd522f809a2412462c04d1189474e19f91d292030134480522d81de46f2915c0af023148a615d82cea437007490d52278d921a82912c223236d412e2f1904aa44746dc6135221a36e2ff290fc64f05954876332833f0d51486e05584228d7b0d8c35e52198cea1272871c6890a9a197c3fe90e2a42f19ac24e46bd8ce61af28d4c81321021edc8d451cfa39e209a90ac10b0055484e1a08e40a4230bfc907c18b01ce054a906c1df076a15f2905cc4f0d0548263af8edca40f1a1c7a752058cba480e8c787eaa4031ebc36d88031d9a22ae455867ea3ff06840b551fd9d9a0b428fdc75b059547e678f8406a3ef0ce489f51f58a9a42028f9cd29100547c63389132a3df00ac1638658a3db17f434051eb822a03b28f4c1e9150d47868f08c18a3cf06848f2cedd21420de28f1c3210d7147862768c048de3030437851df83420de47a8867ea3bb005c0fd51db8d9a15028ecc54d0bfa17328ebc1cd0af947563b282cca3a720bc71b51d183e615f28e7c8051e1147360c180b2a3970ac48ad51c98db63b3476e51c7809609aa7a7c7af1e9d3c960278f24a1031a2484051c58cd619628e1c6390af609aa8e0c19d139546fe0fd826aa37b06840b2473d84061cf28ddc6690d7146e60e681faa36f1a242f1854b210146d6343865d20ad46ce0c584a4a3631384880511b8956446a80fc179203d1b7e22786dea35f0304153481582fe20528bec279069940c632b917c9e5b060c818486d8be63cb2018c03110d9314e0288c52a22b1b1c88a512b82f644aa653c451194d328e1438ca29c931b0c724504989ae412240fc279044d1d6605f8758903b02f440f481b8892207240bc18110350b9e13d881683ab075417344118882104288bc18f222d46b60c78d0c905b41fc4164e318d9e) (ReplayFast.packedGroup 6 0x19743c286930f461c84941927520b63da42a592b51f3a28427b4ca971ed22c6293ac6891ac6178494187850fda4a7c34987210f4617d42fb9275236e088c83d92b515314a0e36d8ecd1dc149d65ee8f6915bd468e27284cd029e358c4bd85f522ca17dc2f0814724ca1a2420491a324ea416c2a592b5153e19847ce8a24a4eb358c2fb85e1238548b60778168a3871a2436d8805256a49c457551a397c62d9c572519b89ca123481790f58752292602483c891031394266814f1ac625ec2fa91650bee1784367926511021394524506988fa468a524c48d075241a420e488189be13844408bda92f70d548cd488196ee137c2708abd03d610244408bd520b62c5c15d82cb0ec21f6487a4881a5ae4a7a28cc4e5099a051c28c8881003a48b452485f520c61b042d48409250625ec5b285e524e925ee2fa90630d8216a419a86890812470c38e87170e421fb471d86930bca2fb45f285fd23b24874652822312f62c7a941c68917b230549598c1c949317d4344840925421b042d492a70bca1fec409871f0fce2924954927524fb01fc8285275970e1a249528b8ca40b137c5bd48818a32220427284cd003a17d42049275240a4a8293ac5f509ca102483192058b521b048cf869109c2137c9028bd4a1bb415c36d864521b948e6272848c9103146434488811155484e0f8921291571b6c7668805205e03bc4555213846209a2440c4e5099a17d42f285e7110223245508335091a0f1c1d49239083a07c4118809f263122062f385e509ca133400e85f5028e49d49508881157a1b0456392131b8e2aaa93ac5e50bea13949328409066a418c2d486c117ce49d45ed8bd50cfe17f42f2880310021fa471d91d9243a3294111897b162d49d62d486c117ce1394266814723861c6c76688050cfa129c246902f078e0f0c07780fb1dba39ec5824be78cba197c5f351c38bea41448de807b01de470c249522d803a2c0a8e9c4e117c114668e98519245949ce3308c76a4d3079453a522d89ca133400e8b7709c2137c55e81eb205e43d407783b6a417392c322920aa427129c277c1a10cba19f4401880b101a1c643e68781237a4144293852d1dda03d422284ef0176484a8e9c51908121a2427284cd028e4a6400e91d3245a1b6c3e7848d076a4bcc63a522d96be2a945b3c7fb00fe1c7c3d28b66a3a74a6434486db0ff61f3c38f87a523a643d694c84e521e9474e27284cd028e10248e98bd31ed22b528e9c4e5099a051c93a50f5a586123200ed0ad083a00a400e8017247142b6366906988aa14ea7b4c07f16cf10ec0b48811876a03bc2494521a1ae0b4228cc5f709ca418c3609269099a051c93286890812146493c8b030a422e345c1854b21021b6c88c82231d9a1f3c2fe9285170e31d440883b51602124c15d90f49607138426f8bd88a4349e42728335081214845818689183a303c59a91b70f7a0cfc11181df25063952581d2790d121fec38f92748a431a2493c88130fce1a4c20482bf0a42088c40883771493307494f8c1490230afc19a84e50cee496c32c841d0aba027c9898e8e8a431a2440987e7244646dc8ec9081183e151c85645198bee49a4408851911a21a24272851925022924266814f08120cd42fb90630d824a0429092590d121b6c88c91b71d9a17ec2fe822324fa3da419486550cae0b149778ee115f929269398afa92d348b436d45218d122e1458186db05763b3452482ca8a3317dc27290630d8249a44b4919f09be19742708b1705762d9c0ae8f468a2f0cfc28c85210a2e0dd48a787f28a330cfc71b91d31002146471d87f296ef137c98d49698bee139483186c124d20cd4266814f028e1a24204896916ee178c8db86db04463b347b4902f065203bc8344b778d122ddc93d8b2f24e71b6c15d922d9d9a0b3464dc0ef205d2dde34481a116ce2c642f287fb0e3e48b48174b6789ca326c9044969a4b217dc27290630d8249a419a84cd029e1a2420492e90db63b344028969223246dc93885fb044649f47b483290caa195c162928f25de305a4b4cee1167d20462fb926912d22044468c4df09c22d72408c409066a17dc27290630d8225a45b382bf24d2499403c92731022234488c91b70bfa088c98a8b76902313942fb896920c61b045b384e524ca49cc94082bf066a13340a3868908121fec8db871f04460ca419c8811236a147481780ef02c949ce94082bf09ca0cd434480790812235440987e7253e2dfc33b925b0cb210742a3855d013e42040158ceb04464c425b3cb67170a1384524924a92d317dc27290630d8249a4266814724ca25a432e92730d22137c98d854b1f3a138452e531b89c22f4a939c4e5066a4994344927324f61b6c766848d205e0ea40778049083a0b44747809f03be08c498ccceb04d149de33b916ca4e71394266814724ca0afc272833500f20684939867724b6196420e855d0156027c0158ceb261e09ac14b83790ef61c6493acc9b237949ce15f833524e649d48865273857e08c4939910c92d325a48cfc4df09c22f6a4b4d2e9057e0cd434484090db61ebc766877b12d246dc111832906720dcc14b826304ce077c67582d1013e03bc8cf4969a5d21a243d7877b0ff61c7c34982bf066a01e42048969182249dc8de90510342088c077807b06f24b6424982970cee471c8b65317834243ea98ac67724b6)) (q (ReplayFast.packedGroup 6 0x48862fa9094a427079416551fd8aae154489b4ef99df2124a8f8c1df1e711d7674381f48d530aec354875d104947a68fe874ca3471d7c956519d8d0e1a2c6035197857e0d8c1955191857e0d8c194516d83ca4ab2880c7af21bb1dec1bc5069834222ac0b5501380560b148b64f69848a0b426d2c3a90841356e35f92c099fb051c94d4c1b8cba19845a44b67a1ba18fc32490e08acf435478445198c8a457200ec01d1ed20074757851919fa159c6ad897b242e10841d88c23180a2fa42f4868b0db63b3482d8b4723d24ab22b3ccfd003a107c5b38519183647c428c801d12f6159c6038bfb1b4a2f322b3c519003a25ec21083b10d16159c5f58c250bd23d3432d86610cb20afc5a44567803a107c23084550a3210244bd9301066a404c2b38b630bd22e022b3c4ed1e120f3c4018805067e1f5477f87b91e0612ec15c82bf0c960b2c59d8b1d0ace364a809c65d0d163d3260dcbf3181a2f5c34585e909b23d3432d865d2266306a67ecb67003a108420f9013075217dc1d8857d015e1b0489992670caa095c67e5013883e118422a919c9d1f47cc3414d5ba42e30625b3c01d084200a420f8027015e3abc5b3833302a642b4675c65509392d9e00e91a292f7137426b8bcc88770ce4370401d89ca10ec00e84cc9103434c50044ef833a059221dd2210a3213bc27284cd029e358c4bd85f70bc2051c204888108762fa46178aed16061a1c5b34901a32240ba21dc4e5099a053c6b1897b0bea17dc2f09259028e102426f8901205e123407783b519d610ec34387fb0e3e1e940b28523086933ae5ef90ff202524062728d630bea17dc2f08409120246d421dcaef184a01fc0f58ceb01de124c1da843b0fb61e8c323878499d705a45c5c71b0e423b343498649059d24068da8bea89df146427284ef0d8249745c5909722221394266814715c224046118be9171230645768b0318522d1c0f5927d0a920aec834871a920344446758ae109ca13340a3890099d72f5c6068ad9182607ac2a4865f1ab52e2e2fa9063254113be277833524b21394932902f091a01241d4841d01623a3c118919689df102428c84e5099a051c93284ef15c22204480d02f01de137c45591bd02d22d8c03f8aa691571c6c3908ecd0d261924166488198362f5c56c8687110113be27280790bea48e41d483c3078e1074480802b013e33ac2778335242513be91c83c312020ea403c83c70056155c16286590cb60ed42778be9185e30645768bc116064402277d223171613bc2538bc3172e2ad434384dd11552e2e5b18aa716aa2e2c26f910188da1a1c88044ef8cfa200c38c84df09de49ac93e868715dd13be26f84ef17d5488e60d8bd715b21a1c27088ab8bda22aa8dec4df237947960d0829b23c9224e2f592b689df19740d091b50cfa200c40687190f0241441bc8249112613ba28cc5192443496490b516583d607a450d4ebd81e6066c90445198a323af47b4c4e71ed13af628c841f23e23af267ec0270bea33f40a98ea49d7b146420f846108aa459498083350842009c05780b11d7a102490d8ff704464a148db92792442488c5f08c0f24b613b495352858a32107c230845522ca467698080af0842009c05883351fee17dc1d483b10afa095c942863ca2cb146475e8421004e107c057815324364c3493c8029016208ec1d884611d5e10248b2833320f6467495986890f0a1fb495a92a8a5772cac5b8833f18114ade0f587bca5672ff46138c0f15c64c0c60f529f8cee157432c528f97fa135c607528183d607a4511521b89be136c5fa519da15a19542d392ef1d8a0a4419650ad865e0cac146823a9d7b146490d8ebd083e108422a84610052009c00b9301233a4b94856519d89ce476c0d8919ca407195478151c3a502135c26e8bd0a15b472c20f845508c24c042108029016208ec1d88027015e0ccc757815325360cbc32a92ef215a1154230930125321a24204928f256a470c925920303d2287a947c6db100a3c2433f865f184142b694c8b770a9642b2940cbdb09b22fda93ac46d0a4948960f58a18a3eb179c5654ebd8a32102475e85e30a96107c21080b1015e49d4013815323ea0cd492d91330caa4894752525b9fee088c84051f58a32468a856c4db09be2b2459192bb17e13af628c8eaf0812107c21080af08c2009c1d883a902a6468c2fb833524ea42b492d86c1222244cc7cf92670caa196c19c82971d4a3af4111857d0dc22d7c8fa8b7ea15b139c856525b815e02c401383351fee088c93a85f707520ec42308409251e123434b9267052e496c32e929f23be2dac5af928109da4204953c64b1ca54a7e93d92b6a4b700a496c925b25f14a3e2fb857d04ae499c942c697091949d626a84db09c2137c8568bc6a3471084013841f015e054c1d48029016208ec8b291330caa0cbc34f848ca2cb1084014841f016208ec01380af013e3fdc34e92daa0fb195c194505b857e44327b4c6cd25da14ea440c4e116cd146644084e50a32358c2fb85e10d1210247b4905b0a9641f436d91b7044641ec54e82bb144607a4834507d8a32220482d8f69256941a676687cf059e20442b7505b9ed213946b185f50bee1784344840915c62f8403f848d0f0a0ed483e4f6989ca358c2fa8b0320d2466a440c5191102468c2728d630bea45942fb85e1099a051c93286890812) (q (ReplayFast.packedGroup 6 0x1a842fd84e5239e13b44764f9d8cf219c4937804d10ce242c45084dd0d0e4a0c05580a709ca3e72a0ac5ed240d49be33886790156029c172882d0a2603bc91c83b5078649bc452925f115d254607d882c922b33642c18d0291e71394265486790ce24544a8804d0b7223ca7cec51305c9252e2f187d50fd225344a3d4172695245602688f30b6a251c48a85e9282a252c2a4865f1f39505e0ef822304c5505602685b111e5419e19a9066a82721bc11a907c90df17cc43745a38b464e6a8d7c275235d45f60bc917ca7d717bc9f553718d824dc29bec5e326f94d2e2f1934aa213178c884486d866a21b2018c0b900614fc627193f0a82319b4364830b0d0943ae34490eaa81f1a2c25a4c9980a232624bac6d112e925ce0278972a1bb160c39b8d269ed301b463442af855e352e34682491a964372157c7af0db61dec7668f6906f10aa615782a9016522de27388b71c914a9e26c86da8b3b139c2ce4f4180760182310c66f0c421ada6b3c0d31e8122e635b828f254e0cb40758152916f13f433884e70d8622e445b86b51ace44cc14a81870166034c29d482f905e19fa870c0f321c141be30b906ea81b14048994c9585123252a05c35d06b602ca656c1a11959502627687f2a80f41ec1a782570725501601f8064a80704546915401822a4ffe25193bb09410bbe177865891eb19540764845908a129c255883e908b211425688f4a7fb19e425153fb89d214fa9fcc5f50c72418a9fbc10b01d93c1615f8f04a7eb4e5c31e53f3830e428a9f8c4f509994fbe32f8f26a2a732dc8a98c72a7db0f0424953eb8c1617629f4c5ed0bce2d8a9e9c07927a54f9e0ca832a856f025c05182b6a7cb0bf498d8318a7c74e7c88653e1a61a10729edc0b127b54f7e14182890bb14cde04d93369e3b02b478e53dd8c5a41ca9edc09f056d4f6694d8314a7af062c0738118a7ab027405884850c79410e0129042a7a70ea401553d18752499c20d53cf884215541d4857ca79b04040008798a7970ac41355215827a015c90a53c9a72e456a9e3c465093d4f1614d8a70a78717b452e475f8ebe0b2a9e0c1111e0a423c9dfc29104214ef614a8622a777118c1f250858cca42129dcd32509a14ede9568f2b21094ed6933841e90bf0134678885ea76717b453353b188da10f29d7ca5714f211b453253ad8cee4e7c32c53ab8bda09529d4c3a7226d33c66788cc8a74f065424f53a5a5f2415a9cfc2c1273d4e8e05783e4a7430c440a25397813a027c3114cf1a72e33c29cfc2c300554e7622c8484a7370a4c108539989ba11b42965397843233629cac679058619629c9ca2d09da28ba086c10d02793c1633c8f04a7232dc42768b7aa71f1dac413538d81ca1962773cee724394e2e1018ec0a713072480f538794f2080c60a51cfa39e33927fac3511fe914860f58520a70b128c806849ca707152c882456783d6159a9c0c9f309b227aa9bfc09d01360db26f3cde71bf2170c6f94c6f88f6120c637537d8a9617129bdc28706d94de61b1876ea01f0d8c8075377867e0dca6bec3b51af94dd627e9110a0471b0c8115373a69209529b8c3650c321ada953c365254e0ca29b7c6cf07254a1e0f5928718e9129699984a4a6db13645eb52858d12136494245198a3215aa8b5c6750cb2156e2ad916a9fb7012c7ed536b8bd64daa392c7ad0e4945761da915d18e94dae0f586db269f1f3c76682d1059603bc326934f09254da62f08d62a6cf012c7e8536586723d929b1c11b062d4d8694d8b3ca6bf17ac2f18aeca6bb13b44f9535b8d821ae29acc6c10d6d4d5e28786b4a6ab1b048975237a46e4d2a9a9c68b0e5534963308d24a5a307ac968522583d24892983c1eb260d093e0f5829b049d4d4632187e2a69f0ed42b7534da3563b9e77392aca697152c2e351e983d647a412952bf83d24afa978c68925e1459e0f5916704a64d263a987dca68f1a2c3448acea68b1a2c3448bfaa303080c8c050b78f0a152c85b534385a23bfc38453418406161a8ddc6bf0e1a119c8dd50f383d643ca99fd0d705954cf695681e514a14ace0f28a5e886b146c21a52998cd24aca570d29915c14cee1878fb6a673128425184630a254cde0578484a66b17ec19c870ca667117c20f53318d161a245e6532f83ca29ca996cec526570bac19450a3865e428c19553298f5e2094353522b86aa48aa993c6870d1230ba992c45f08394c8e0e692b6a6430c1c83c531f89d21ae298ec67125413b0e761867ca63704441815319a0f63b14911c34f24454676344919ca0db41b43b282cb0c92191482b5315a62a17942f38abca62b2f5c2f68ad8a6270aec33082de9cc704a4731531185360dca41dc04d10754c0e9548328a5f31974330865f16894ba6195832d00ee4aa2972c07500ee0cb2954c2c5058e00aa915c32d065601dc32a92a8894b3abc20f922b09493ae675c92a0a5b30ce435c52d78d161a2460252c38d161a245b752c18d161a24594506d901a41b295bc28304754ace35f83f2a5531b141aa8ed3065a4a9e14786b69d8f0ca47638658a5431b141aa86b8a50b204c3db8e44992f17d464b526b87521072826c2c50aae1962577caef0bca179c5634aef95de17b45f541a38952068a25ed04d097942962a685fd214a329292dd25b0bca179c562525b95da17b45f452238cf2463277cc64f1df1) (ReplayFast.packedGroup 6 0x3ec409880e71a5a05ec0bc8d471a760dfc377937f09fa06e26c5c16f1a5a4f5c39bc13318910b9ea7583e7206634f41fe84051a7e362c2c1839b0e6e0b9aa75c0cd200f539c03342e7a06634f4066806f04fe01442c182e708a20e6c1698f431a5e34e480381331a76019c1f3840507a6515c6a154e9802e39d2a73c1331a7153962c1839b08a20f5a2c9c1c5047e089a2c6c5930b1942861fa91429a434c4485092129a2f345c1f48d20a9c726aca70c5ed13cd36462f585e9158d1f7e2f489a68b1349c43ef85889aa7354c6c845898a921622a65c3352995126e24d8658a9bf045ca6ec6790941536e36093e69b53536c6d484291a85536e21784251a8153662848e64a9af110c29183ed08ed53560b88102a9a716c410854d183d2295a083c10701d9533e18c908ea99b3c644b9800980120f42a65cea5031a0ca2a62c1a90a79290652094c4a993195c2e89158a98f196419085dc948306740cd8a40a98b265c0d0898e9e83033c7a054c3a5e6290aa60c5ed04a552fe2f48aaaa97b0334a5dc03f00c54a16261944a9b2f17949424c658a9a43225b3c4e91cf524c66328d96923303cc5b349139262246426b89129263136426e8930a29f453c8d554b980e601dc7b5528d8376050a867c333100d177e03c80770bbd36d60ef8260887b01fc21e4d9989be4a326c6d0cf1b19357e6af8db502b23662a5bc19b01e63662a5ac1a1220152ce3c7926e9a3f0afc4034c5780ee01d415f8ea490e3347c4384c5580e601dc121cc550486314411f8c56848709041218cc6a96301dc03a836325f552be3c783d2a8af1e54a2b54ad80ee01d46624ce980ee01d419a832c998b0ccc1964c5598aa33141228ce8859f189416751f383d247cc78454ab8bee4252a54c0f702160502a53c6890bca13843d752bf8bc64afa8ead10918f21f7432291d4a94b0cd412c8287065e063405954a38d2251b2a50c335294208c498154a180560544974536d8aa6009c11a82c710de3fac752846102a2106a4bdc97b26da2fcaa4fc07700f23faa8e8c5f9078e4742a4ec235066a21b4a4dc2692933031c0435497864e1962a4ac5071f910af615e80f10599524e26f87aea92317a428c548f9b1e0ca2934c6611e4e4ab28b2d16524d22b52a46c64d0595522e78887b0a8e317aca3854899e221e1aa43c4431cd339a49374c8d82fa3232a42c54921754bc62f192f0a907198441754818a1e44caa3ec48328f951fe0f58a02a8fb06bc2a2547b87c6127a3aac0c10ea951e633b8304a683199c9a054778312060c75c5475864e3b1aa39c355071d51c60f5851885eb19642d38f0705e951be1188ea49fb300547ec42f585220bd41075459a8b2123aa35c5a913ee265c2d789fd28d651b60f48518a8d716a44fb85e913c932562338c94a7cf19c428886b8990b063c9f3417782ee05bc64245678cba17ac2b354698cf20444251546789ca1a82672c4ed19c951962718152a8c71a6c34f82669d0b123c742848ca8c3197463c545fa0fe139ca2cc04909194fae2f98235065a0ca432b80eb235a17726dbc55927d5354ea2c8db71aa53a9e12280b91d4d517607184cca8b7182c81c545982b6354aa2bc173017e1bea9a8c4ed1c761edc9a886a6a29f453c87d4da18a76034c29f4d979a8a365c0ab8da09aa735840aa8d529b6f05646db545583d2079454b545392ce07ac44d42f3842a08441798f06a8a3009407d544f80460f229c6d38d01f55136743903c9d0b03840248e84a897117c89841d383a63e62a24c4f101b2511e2588152a88b0eac1e454438b221962935c45524d55106368943f89ce1512a1ec07f135d07f6025802b078207f2a1dc06f00da35426c5c44708a2362a8d7c57703f91d5613a8755235d3c6e08e8d389cb7064c72d4eab83a60a2c1074b7d80763aaa4ffd04707a6002e002800b03fd27464ff8b7d033a27424ffc1a1033627fa6bfcf1b1afe15f27f8c3ed1fe1149622984470a4925e62f88978a86b013c02882e29f4f17dc7d34fe185c650d40278fe0a873138c27c84cca86f0a4c10a50d589ca36fa28cd0d50c82146286ad0d50cfd07f602581fc9f53139c23e8fa88763133426883b1264950d616f82e302fa0402a19c6710d6a141ca18c45f083550be32a84a0a85b499c30785d686af069c1ab838ca857106426554298bf64c02a13c4e1240d251e2a587d90fda251c2b5536f866e0ac49b754258bee358aa11c05725d2039c01553b78cca4edaa10c5e124f2175ca0fcc23283b17a45f4541ba076115c24e54199e0e084a42cc07700e6098442c541782fe3232a0ac44f22794c7e221913c9f0b033c02a81951f094a0e03b828b016549be22483a107a1473e07391ac9f3b061409881b698db05fc08249798aa617624b1c60d0bb1256e27284cc92a317dc750492986724c7a490c55910dd23f66368824815719ac05581bf0032003c33c895100ae0154188814291db1f3465648e988a2070c86e487d8812175a423c5d3083920b692f8846815721f4335867911760aec4338671130a1a1c05580a7245e0b9441689290a2603bc26e92390786258c2f48ee490fb19c433a867910ce02ac053804d10fa25e445a88fd0d0e0b94490851309ba48e427283c312b617a4941487d8ce20134937890b10ce02ac04c848511d21374a0a887d066e3e742f086cf2602))))) (q (q (q (ReplayFast.packedGroup 6 0x62e0818d330002350c645827d000d023e0008d431916040c699806d011e34b40c5818d1a56001c69d4c8b817e3c92633c57f0dbe34fc62483fd005a34bc36f8d3f0002350c0818d33015e026c1f288ff002e0e9c6a0806100e2319c08d810f1a56326469d818d032a34b42698d47096e2e3a36fcc8b0dbd1cbe1f48fee8dbf00046a1872f1a56061469781931a8e147c6a2853d0dbe0fb408789d6991700046a1872f1a56062c696806d02da040c6998051030a34bc05f81911a7609f40c98d4707ce1cd236fc72f1a56064c6a381910dbe34ea397cd451e4a00046a180bf0e5e04840818d3329aa322c7ac4001989200b469781031a6618ec69b8271017a3124202809b000203fe08d80668003312420281031a6603fc6a38fa521ba01b40008d2d031606346958d3b1f7e0b648b740ff81fe064c69540ff831e34b40ca8d3b020634cc16c80ff22df1c0c8b74fa5889e3e9469f516f9a76040c6998c491e5234c4a59916ea1bb312420281031a6601440b68f8d1d2e4c7c86e8d2aa63f026c803513b8266019a86ecc49005a34bc0818d331f7e31c40c68c991a753efe0b681009f4b114c2258d491a820eb48a14f5985b234ea799c0bd1e4b34bc73bc02d1891322e0b68191031a322c69542eb85d634ea645cc710201040e04d80ad020634ac6248c8b041e0054a738f1e991739dc081cc8b02063122645c09b015a083c00a8c8b02363c7c6244c8b815a08542cd80ad042a165c69f80ad041e005404d8c4900c63aac69a806f02da3524228827b07ce00b46458d2e82073c942bf802d1a5e165c2cd8d491a7e040c63fc1211a89040e228809b1cd634f4169802d1a5e3ccc6a18405020634ec63f8f43817a4f32799c451073602fc1f48c7f07a634ec3c8818d032a3a5c6388c6d1a8d3c9604d80ad0422085400a802905a63c7c031811b005a34bc73590a7080a351469e8d3f1a86535474c931e9cb306449d346df9a8a026c056811b189200b46978f1f024200546958d390dbe34cc178820e8dbf3514624802d1a5e0484695818b1a5a026c13e86de99cf1f0c3c846df9892046c6ce8d3d00ce0ff42028d3f1a8602fc36f4c8ba99a02fc2028d4298ff05b414084510f5725cc792806f0f27001469a83d70afe363a399c2d3041d1cbea6b87ad0e0d11d60688f968713110c3d5878f2279040e14880cf005a34bc0b88e5f00c634f400a839b042215fc6738102805b1cbc69f83891a921ccc1c48d491a8a00b4221862b1a8500b60658e6b1a7a11d469983891a92037c89e802d0f2634ac78a8f43025e0b4c6458c7f1a611cbe1fe872e9a1f40841f24c7f8386081c10c87338c5a34da397c0cb29f9083614a914308ca008c059400782fa013c16c80030dea1b5c39980070419000e00080031a1d0f56060826d05220a346998d3507aa53b469882a50e5e3e923a1c71102951cd62228f588b270fe46a1420984fe033c7df82091a7e115c2c98c7f0afe1cc6a748e588b27015439887351e663a5c081810105b231c469d80751f2206343a18d31016634d414385931a6d31fe89d8f911a6108267df80cf04fe160c1048ca91a82115463f42098f221e4c74b8f150202001c1044fbf87ce0fec2008d3f1a7a0e6c22894e521ba1e440038fbea9d71014a69c0cf1f2234c4a59c219279b18ec69b5283807a34c410c8d3729d634e40668067027634bc00b91431a9209fc941863b1a854a0e6958067023602fc73384471a8223fc33a8f691a5a448c25050ab8f561e9c38093cc9ccf110403880bf07fa39ac03380631a7a319c00b91431a92429c699805104fe34e40998d451a56148c1f781711ccd429e1fe859b214e0f9280dc01100f2025c6a08063080a350c1fe81d31a7d3e2e02a80cd01653e0603782790de93ad613882771a6e3e0469a4e779a720bc469541d3a9ea02fca5987ab29ae351206fc26d04de09c413a8d351a66074c6a4402d88ea34cc13880cb00a639ac6a28d3d073634e409d8f8b1cee019c698802d080a070c10c8d430886030498f80df0f1a1e4c6968f331e2a081c16c8d3b0b2611de1928d3488eb0e246a482930b2e084400a94f8871317ec80d8d2b071234dca7d8474871353ec8198d3d08a2351489e87931e2a032c75a80671e3e34c400a8389050a534a1c4cd3304fe160c0e1820d1a720b641c48d3b030e409a23ac0cb1e3e032c6ce8d3d08a2015400b803d1a6253fc69980671a8a0f9c202913d1a861e343c780c11e661eac23a84771b52146c6a3818908be4c9494185bd215634d2a7fc21929ca160c3c98f152275406e065812f29fe406c6a154ff825e0614a7f8d37204e0e2469c42e780aa3dcc7be8d3305ce34d2a7fcd4908a2032c0978d9d1a7a0e6ca7a83d10f1e1eac0c280c108ee14540db54fd80ce53ee09d8d38a9f339dc69c54f7818211daa7ac3ed1a8953ce14784610ba6188c20e841f0d8200a4263909704753e9611f8fa4a9e30bc469c42eb85d634e2a77c3f7297515e60378578a9db08646988c4922730f547948d4287ab160c22880c1189234e47c58d451a5e535c1f683d50f551cde0b887369f6316f430241ff84e201440ff86f91c9e07040e487c5047a34d4302831b064a16f419090ac9b17125c6a34737892e34aa1eac78f07a91bbe0c886ef0232004c6a283ed1a8644e462446ef8e6e34e21bfcd8b1a5e) (ReplayFast.packedGroup 6 0x350416d801f003202cc05a8d2d0122036417c836d06de3b2c69b82a70eae1c4489584991a8d0dfe2e785d306fe196220ec31b02120b5469d80e90b1a4ef2105c2db003e00640008109016602d416a8d3b05d634cc0738d2d01221124105841582de3c92105c06d041627fc16986ee87a705ec7c6871322550c6e00f80190002042405980b505aa34ec1758d3300a2039c696806d01d2024401386a30d621acc32c8d4702f63efc6a0844b096e3e343e184f285b70424074802705b634fc7ac8e3e85b7007c000810905d634cc16d8d4929da34dc7c58c4885b7007c0848019000202cc16a8d3b01d2163416d8d350636188c31585d31a863504624802d03a634ba18dc0e90b1a009c01286b121ba196411d856306360acc2fb857504d50b6e01380e701d2042400f8019000202cc1758d330b1a168405a82d51a760144696806d0122088c1bf865907a61acc6a3817b1f1a1bec3e1879f05b63efc6a043d3800245641768d3886ff1ac417c915885b705ec1d084b7082a16f49de86a309e504260848c491916350c0168f431a5d042616a8d3b021234e4176837e821310fc1758d3300a2039c696806d01223e3437c87130f8a0b6c6a4810908ba117c69f85831f620072084c0e71a5a01b4048843f05d634cc0288f8d0e260b6c6a486f50f1e027c16a8d3b01b2004c6a0912b1a8e118c69f858307420f4c62483e70dde042403042db81b20b6a16ac0e71a5a036440b85930e260b5416dc46708c21c546a342d5902e03a42c685930e26205c65380e71a5a05e41758d3301d2036401385a1083a0b546a0916f1ffa3a0a16ac027102e107465380e71a5a01b4048817905d634cc02880e90b421be43a285930ee61c4c19c80d9004a17442d286231a6a1a8c35781c922fa207c32c901f02960b6c16a85470bce503a2e8c0510b7a126432c85d11fdd107640b8ca701ce34b41758d33004e03a42d085930e2603646a387151a5a10748b7c0510b7a174c7f7d3891a6916862d08d47089e112c69f8d411fde126a2d0c4971a7e16842248d408b4343a424c86588b27205c65380e71a5a05e41758d3300a201b40748091004e3e342c98d470b42110c673c4971a7d168640b80e71a5a05e4036809105d634cc0288ca71f1a007c00c8001087e02cc6a180cf1891164e222844f1a7e16842c99134994f006400f8001016a322c059845b1a85205e0738d2d05d634cc00c801f0002352465380b5191602cc6a1845708b2115469f8d471a8212dc6548ce7102d329e6a480e71a5a05e41758d3300a201b40488eb51f1a1bd43e1878f021645bc69f94e5194e34f41f39405189145be0738d2d092e351c40b84b1096e39946a04f998b4a0cc275ac0e901ce114c2288d471d6e34fa2d2d13f04750baea7882ea8b3f167c2d2865890a719d4a2142eb804a083a048c09104da0094175820e8e2b44ac6a042eb81221c546a4828105d51c56048826d004a3e62049d13f1d8a0cc2048c26d0032007c01280011a6609c413b8d371a6a45bc0488f7b0475024669982771a6a09f469d8325004e007c00c8013255209fc6a480250ba202446a391ef093203b2048cd3304ee34d413f8d490ba6350413e8d3b064a34b41388d37003e45bc00c8ca31a5e3ad46a180930122036428f84b72256214c38a516f9a6609fc6a484611a82119c6a380191d6a350c13b8d3504e234dc13e8d3b01b20c9469684b722561c543cf84111a7a40cc6244eb584fe3524000845b1d69437635885d10cb13fbe2308fbf8b9e10721edc029002a0f6c7d2c3e51eb30ff462443db813e0f6c0318c488e6b05d439a4da99a7e0f9c6a283890eb1326669e8d3f0736110c029807907ce322c000845f0c5a352464c8d2f1b5201540668f8b1ee63df41438d331a6a34ec2c18173295e3e026d4c469080d3266234802d080d13c62788e6498e3119400082891f1600448d3420d80e21114645802d1a5e01540008121193234ec6348d37019a0832634c12100a201c40ba84450a46322c00082710df631a478c87c7289234b2278c4b109e123a614a802d1a5e015400080cd06fa406c1b6861701651cde19a826a8dbf3514067845902da34fc0168d2f00aa00047948d310dbe34dc819901b1a7a02cc7b9839b07d60a246998d4929a623a236fce5f1e52033c22c816d1a7e01540008d3d07360fac39b8d4100f202cc69c80df005a34bc05e82971a6244ec695817118ce11446a48293051e34cc69a826104321b7a633c97307a11cde0b68d3f1a7a0fac06f802d1a5e02f40678071089234e489d8d2b02e2533236fc23f142905b60b680171cea082600b91a71a6e037c0168d2f017a0eb46a08071074e34f46a18da90882351429183ef08e6239c3d387370f3105b69dd816d0b3634ca0c5c00104da09d4104416d88c6125c69593bb0afe062c6a1816d1916165471f8d4904fe3da40038d2d064634ea104cf8b1a6d05b60c58d43088e05b20c5c497020205b68a18d4882073c548904101805a34bc695817129d60822047c02d18fe34ba000cc49011e0f9c0008d4301363514a5d83ef1a79023e0008d43011e11146a386df1a7e1104a6c8d40811f00046a1816d1cee34bc0478d3b032206340ca8d2b18e2351c63f81010e0e1eb43ac408f8002350c6458c67011e39dc69781031a6601440b6827d031634ac0c987351a8d)) (q (ReplayFast.packedGroup 6 0x34dc066901b0122040c0808d491a8e117c1734091805a34bc6a081d3012234fa080c4e9000634dc8198d3d005a0404234810507fa469c1d68d450a7a429c1f78109949e4a0c6994105888a000c69b90331a7a04046458d3f07d20e6c3c583d0820711841448f8a812335040168d2f000634dc0668e668007000c00080911a7e34e41fe813322760464032809f05d2005c71f4091812234f401f84031a7204cc0324101805a34bc2918d4481230e6c1f484431a7200b46978003000204cc08c8f3f05a634ec1e887910ee60d22047c17118cd02360808d328017154c2be4007874e4282001c027011e34fc16a8d2d000610fc22784491a8e3504264841a80073c94003800b1a920b6c0018d4703fe0424695809101b205c417c400b8006351c00381ff021234ac04880d90026007c000800b1a6e39dc697817118923e2c066845f1e3e350408d80711e31002e0478d3f039234cc2c180031a8e001c0ff81091a560244a76800b02e23c92003c1c91a66023c69f81091a560244107808d053a35242c180071a760a1c1468d371a6a53b41ea82a51a861ce43ca8ca929ca350472b8d3c811b02c40e48d330006351c0478d3f021234ac06c808d19163ccc6a18d37054e0a2414181051a9234d4382858302050a760e48d33021234ac04880d9052a0a3c69d8d3502fa0b647b6420f839234cc0018d4705aa34b40848d2b012203642648d4100e2083c14e8d49052a34ec0be8f6e853b083c16a8d2d0006351c2648d4109620724699808f1a7e042469580910b06001c66f8d3b0b860a3469a420f8162000c6a381091a5603640468c8b1e66350c69b82a705120a0c0828d491a6a1bfc3cd820e8393072416a8d2d01d6214a107c2d51a5a023c69f84b10992206c6a041c9841e0a1469b8f33021234ac1488d3b02fa0a2c69a806f0391083e01380130032007c012820f042216449d641ff8032007c00080b5191602cc22c8d42800700940018d3303fe0a4439980031a6607fc14881091a5605fc16a8d2d0122036414e86d700de11da14ec025053907fe0018d33004a07fc1758f331a6e0a1414ec29d0afe0842175cd3b05d6023c69f80d9021234ac0ff8c6d0e0e1e5438080031a6605fc16a8d2d01d6013c04880250dae3e040028d3507ae0a2c2bf908f042d0bae0478d3f01b2042469581ff18da1c1c3ca8701000634cc0bf804f01220bac36b8f810f250bae7998d37050a0bcc2bf829c83ff000c69982d30212023c2748025111e084a001c1091a56000c16c83d31a75000e1758d37011e34fc18d8d490b0607fc0848d2b02fe024406c829d00061b5a1e9c2eb1a6e023c69f831b1a92160c0ff84e905aa34b40848d2b012203640098019003e00041698d3906fa0c941b68d351ab601bc1e980b5191602cc6a18c4908f2018a1e9c17f26c63c621bfc007064a34ea0ffc1091a56036414182871a6a34ec16c81ff18d90c6e1758d37021234ac0bf809101b200041448ca705b63c6436b831b02360b646978d3b0702409a16dc2d51a5a009c16d431b85d634dc1448ca7021234ac0bf809101b23c6436b8f1b05a60b6462488e91a750bae0848d2b02fe024406c8f33189200b469782eb05f331fc78c42eb80de34d416a8d2d021234ac06c83251a760b64636877106910b6e03780711a6a350423085d302a2108a005d04700160f5a16ac01f003204240a3802700264aa4076429d811e34fc0848d2b01b2006400f8001016a322c0598d4308b211546a388151a81023e624829d07ba023c0848027002605b4031809f1d361282047c109011e34aa153c1091a56006400f80011f0e035469d8f7305b234ca14ecc49004e0a740848d2b0122036421f846308ba115c6a38d411a8605fc0388c8b1e3234ac0478c48841700b40b681211a5d07fe38191208393024406c80250dae05ee1698212821304240bd8d49051e039c14a81c882f704240bd8d3701ce0a1c14181c981d20cc20bdc17b1a6634e4074802505e2214c109417b82120274009817b29da31243fb8d3e82f705ec08480b101ce34b40368091004e07246a38453189207fc69f820b0afe0a761fe83e4841700b469780511e661be436e85791a6a0a3440e8d3a83ff3ccc2c18c7b227234c20e4ceb500a23ccc0bd810901ce34b403680910df21b7478a81c91a763124016881d1a5d07261468d350392349c673417b81ce1054696410981ce34b417c8d3f021205ec6c54109803e006400081090166082c697829d054e352423a8d37088e0b6c05a82d51a760bac69980e71a5a01b418d81fe84170a9c6a48eb504150c6e17c8d3f0212009c2bf8fa48417039c696816f00da024400f80190002042405980b505d634cc02886fb0f5a0be469f80e9004e082c2bf83e51d6e0f9c1fc8d470eb2350a105c2eb1a6601440738d2d00da024400f80190002042405980b51f1a1c4c17c8d3f0416350416d80e901b2009c2bc8d35029612c421185d509350be61538d4905b6007c00c8001021202cc05a82eb1a66039c696806d0122160c2288e771a5e05bc823914684170a9c6a4844d003e00640008109016602d41758d3300a2039c696806d01d2024406c820b1a7e3adc1e98d4684170a9c6a482eb1a66160c10542a780020b5469d80e701d20c6c20e82a70cb20454a6442a78636042400080e701d20b5469d841d06fe) (q (ReplayFast.packedGroup 6 0xb6213ec0e10b41023e13e808e9a8b0cd49f54d438bde50b26a0c4df20a131ae2248c6a91d31b4447444778d9e11da397c4430e5d34fe360906083f3096c0fc4b7d82562df269ec1d1235d34ee1588fa69a73047ca0b49638bde258a1abc30706ad345e2fb8d169a6f19c4a404d358bde516a699c06b287534c6343928891730d9445c4d2f8d1646a2696c5e325790fce36383f28fb717a43ed422b817208aa695c337280d349e2f591669a3717ac8ca4d198bd647a268bc337279534562f192369a270ccc9154d118aaa47f2160c2c1253d339e19992e899bf07dc0fd81cd28c5335e062903e996b23cc0a94cb3818a021a658c0471de532a607d80492471329e02283a9079102360c780e30119081e1038d1707da0fac68a4207840e34441f78d1899430a4410a4c99874e3c82649c19d034227322b4c7850f5e1f64401867f0c8219142b48ee519230ed466b4c8f8a0e13948b892590995322e3d68fb698ff19ac2838dbf246243348834c718c26461a285c50b22651c1e2fb82b10e0e4f2a10fc203043d31b60d0914e98d303e41e2849098cf46149758f56989319cc8cb82bf06c648424ffc3dd243125ce22d80de9037206c21c49218a9217a4745910491d3139c9584209866e1b3c104488f83a215d481e485384323a9a40fc07f09c2391c12a481d8bda524a172d0c720fe13d49f8902d28be038c17283a924d6208c29e812923120afc93b88fe903714ec731853e902f128c07093848de345c4a4a800724710b3e50a86f1151e0aec07785b30b5e2ac455981e904060b3a40ac23903b91bc6378905a8fef19b418586c70d091bc62a380ef142a16cc55881e905a21d843ec94bf0ad50bfe22386f080070bfc180829100051f1e14882168d9719a436547c389da3b6a3d6c48f091a01241e4802707560e9c24e84a3032604b408c8f7f22191de63bc82de8f570d3c15f90788f3f0d541c8c39125411e562838e7a801717c4005479383d21dc23c7c6c5066651ca3b8c7850d261f643b287708f1717ac0f587d51dfe1dc6a46856a8eaf12ac8da4739876a03bc943473390563baa38ac4a71de91c461858fb68e0f07dc0fd85f71ebd1c0e7d68fe88c63137493a46278c62189a380c2870ac63b2489246f9a816536c83746f58b2e50da377c65f1e710e463628391071e325435b46df9a2a109c68946d7813a4092358c0c501111abe36891128ba318348c345c3889e14741e8948b095d169633786b88b4739942c984068b4304b47ae93e70231164e22a841a8b1b0fe47ef45798db6191c2b444f3866a08d49b6925089e33e4c9de8328893717a42f28c2488ef0cdc22bc5f728cd112e0c18152887f0314211c041010d1076366909c882b27440dc8ddc87b718341eac67126b10f4e2f685e915950dfe5e785ed15a10d266588cb5043232ca18dc03d00c90be69b9856a85e706543b742eb8be608d4174c33504d10b9e2f190b685b70d548dd42d9a53641ec1a780e71b1e0c1216ac60b12410a9e3088fec852b191c7254289851229a4144865f17e20a9c14a82890bd22f1a153c2890cbe2fc4a3682958b522fba144c29505123cea14ec19b1fa50a5632e86450c822fdc14e8bff14e607a416587610fb20a542b642a587c2128a14ec65d0cbe16a460142898512197432f8c030c16301c2d4865d17fe197453985e30c8a07a495e4295876a10e2144c6130cbe2fc432f8661201e2c9a143c0271f110a0e03c845f1925083e1998390841b341c647811f18e5082e9cd85d884130ac41c742079a2e346a0ffc5ef20e651142eb41d58d865034a3e80b283a7455465b41c9857643820c5c5ed252505ee2f6807f09c24a520b6c24d1f560b2a084c5f90af90416744916c820717cc11a85dc8203195c32982fc815702ac64840ff888a06043cc40df852a3282048c0e302a5023e16c8206811b13140a9400180023122016ceab1e1e09a2002c05b0166008c1f240039e0e0842000c08d1a86000c69580911a92000469f83fd0b2a450c47f8029041235042d18d471a6608346a24001800234dc06f808d1a86322c0168d2f000634ac6a2844302e204841f6808f000a5332048c0011a6e037c0468d43191600b469780031a5605c40278447012234fc6a281212156535a047c12107da023a048c08d1a86111c0008d3701be322c0018d2b07fa34e40488d3301fe01bc038806d1a6a350469688ff0afe0dfa07fc3fd000634ac07f8d470416351207fc08d1a86322c22380031a56013c0008d3701be00b469781710df61f1c69c80911a66147c07f84f11a8103fe0008d37011a350c0018d2b005a34bc6348d448123166c85381d507b60ebc8868212800300b4697901b000202446a44001811a350c0168d2f000231c40818d3f03a63502048d0331a7a03340168d2f203602346a1810100c603fc00b8d450a460fbc0488d3f02da429c29e8108812302346a18d4507de111c645802d1a5e000c69581710796074c1cd8c670122127a080d0331a7a02346a1802d1a5e0ff469f8da903a6351c64c8d408123350422f818a811b4f34048862b1a92000c20280cf01fe018c00b90a70119024606f8f330c56352420280031a5600b469780cf01fe1b7c6a3845302e234fc73a8015007e25cc69e94e5073634cc1eb857f02f61eaa001c0031a8610140679006800700b469780010006) (ReplayFast.packedGroup 6 0x256c0ca84e509a217bc6b1823706421754728d10d06d936ee11a907d020535261e3911d0925342687c91a48117022c87c80430015316e3608d488f97003ca15802a8b9f138c27c86530996173c3e5490b949a1962280c90b205e14025d1c669130b13944c24b4f8342275a526c00f1f59242e280800f09ca141c93288f30ce2431c246917100920ea44854985801e13e486585a10f95242e80988fe8f9713e485845018d161a245d185ef0d8226142808b9d12162d3c3478a4d0efa1f2c62d82970c7a11a4684833906e243c47d04d09949a1df43458501173a242c7768b4e949b1a2c4c286490c7e20143b5867f174a1c342d7833906c629345d08ed9160d316e34586891746242c5a78f2506e5261634586890c1a2e8a280c6710a01187e03f8c368a031b0c34586891746187c4c285012011187e1b2861f0d6d2616007868b130a2e94361890b169e1a245d188ef0c9218fc30685ef1a7e16bc526833906c60d9c5d08b070166080c64182df052e402a4c2c00f0d861a2c4858b4f0d122e8c477863f0c1a17bc69f833906ce02cc97f8c8292bb157ca18490b8ce21a2c4508689174624161aa8d3e9143141c98e45a58d8a0d542d286bb0666495475c84e329e6132a433c61b221d20ee28392308dbf13e4361853e841b17cc35040ab8d16394202dc6df18b5003e8ab800e80ab0e6c1de404d8576398a00cc1df189d003e00c922f00aa013400c890b1142003c43384ab00b319840e4400f89ce016c368890b00aa046c00c8315001e016431a838b04190156055801900b620ec02a8905060e1984948490580b6015483f830701de013463b88a09077006441d48c98bca432200cc0190155006e65b8d090a3e3412007c00f003623240fa48d9866e22d62fb90768033139c00788b5003203ec24748c980b60cdc007801b22c123160798f46917713847a6405789ce3eca02ac05b00ae01540d88142916b016c457c1b112452296271841c81331394249405b8132016c8ab8318909b0ce4775484b8962106a420c5f90a7120b62f28f4c814f139c36690628133232402680a70132455c48241bf8d164a9a0dec3b52471029e7cd805a81333a2c02dc1bd22ae257402d884d0156139c21c8dbb1b8e21041da882d1095016e02d80a70132015c02a928c80b7016ca3481bf037a44ac07784e700b6015c6e3848d094636ec1da865b1e8e0aec45788a524be22d20dfc05500ae050c89581bf22ae065c07788c50b3a23644c292091175257602b805503a6029c04c8fd4837b06f4485c05700b64ff2464c05b28d1083602b8055041906f602b8055037a08360a181d3107506f602688a1118a029c04c805700aa065c464883b037a08340778edd1dfe1dec1ba859d067e242a464c04d1142015c02a814101de455c939922e90bf23246f8405980b2015442f48df867e257246cc0591e0923566f88de31193160c6fc453b89ce14ea462c0ab118a16e446f805b00aa11f420385b50b620ed446a88d924be232289cc239065d1ab62f9823520ea0cb432b82bf032a1a84356886e8f3f0ccc1aa92e50f3d44ce32f8661146544ae02a80570281449e2fd8ee6892b032ca5d84949e5741348f74d9f9e560b8a6c6c36b29b51be637c940b07a9359601d80629abf357c6c64001800205640ab8d9e800300040aa8d64a24b01d48e64d5f9abe056c0aa8d4c8eab111c3aa512197fa13b46074d5780d601c46ab4609888e09d43045107866a0ca2882c4e7092943866a38490a1bb1b1c7df50cd8a8a062429d45a18d86168285bc10308c221ba64ec04303f5035e0d780d69907120c31e417782ee32740b88c82a15717cc2b082330bb1429e19a82351ed5211e2308846a14301dc8d0508f8abe15846a35061a862157c89383210bb1414619983289c7b38dc71e921ca08f00744794ea79d4e39f2813c6870f7940962708b92a0471a1c49042efa73e0bba80fc6b7192a1ae25c5cb8b02d5406e11a897892df46f426f896e85f317ac14d81e705f1401e8038be10bda2b8a803c5eb0bd22b127fed35f15c6179c6114fef8a9244127cac2c31f293fb630686b4886b394c20684349dd7198c2768eea9fa702e478c47798ef20dd27dfc5b90b66322a7d8c1310371322e3358c8a9f5712a40934fa78ce20e9c16e83e49f4b1234a348f891cf53e2e1fa94689b6b01ec6da4f89874e4eea7c3c3191b353e0624794691a8e0e9c2464f7389d232b27b7c61b20713db60c393e69eb3032c7c84f51a73e00ac2b0910c9e870044a274e8381763a0a799c07b1a813c9619c83da9c731f2c4028e389e430ed40054f1f8a9a4d0278dc311027d3c56230841a9e1f1d944068ee891fb23f48d54ef389fe537a64cc5a919313b6e2b986589da70dd47a88f089d6f17a43c94eb58c86394a753d3bb1a4532be27d8cae9d1719ec1884e83884e110472044bd89b6059438d87171d9a1edc25e4e779b4206d429f4caf8b1e32ba2d0c6b9204616847244e67832e4fea731c0ef1e8d162632f8588948706845214e4b8cae000a723c1e91a59374e33d85ba9b7f178c5f54853a2f6124a047cdd11b5e374c6e78dcb1ac209c40e18853011d098681f82609927324c5bc819b13f536a60329152885b37542168dda9b170aec9c54d498c1a525216ec50f05b9351e07b80f9005525ce9728ed28b43034c4b942d98586)))) (q (q (ReplayFast.packedGroup 6 0x224c6cc878506721c342fd862d128e1e4c52a45a5829216bc3608fbf0d3e0a7c26a859d01b22d445288b0b17522ed45d981a10a9a1b6c3eb85a491f3137c06c86930eca1e4c51492af1429224e5278b09257e2eb2429d29902911d2618790be8b4b4d0499a8f6487230d5419986730b4a461a0a4c39102920d545db88f907b62c445e082bb29a234b21c8c14906660d545c583910ce6461c94d85a5a8ea41ea1c8c14906660a7c1aa876f171616941c88e2901b21b6c4029271112625721c8c149171616947148333053e0d54a5680d915621b6c76687490722189e99e8b0a8b4b0ccc27385a5083a344c31381530122214a313c35506661b0428194770d76189c1c94b8b82920d54a1284d5066623e43b7829f01b243944ae4b59a6e230fa4aec0d925fa2c3248cc4d521c923e61ac9044912703644498ab291ef0aec37747499752137c4ec90c9123105260a48bb703820a7c2f58335156d07060a48bb716ae1b0406c859d175e137c0d086930f0a1d943ec81c1156e41bc9578b110ce60d8c92e912f1a7e13a42fd8bc11dde446463a8425173107065ab859d01b22ebc36084df0bee0cd4a338ba5173219c44848d9917820ce420681c107a905260a48b5121c205248788b508293052414f83350e86052414f8335081f2ac42f68b92853f17843609467053e1d0c1128740853f1b042f09467172617b42f28ab1176a08963388908829316740a48225053e51b420784df149d103ea3680d9081e366419c876f14a5103e06c8aaf1126257214fc0d90cbe41c411fc4df1e99089636080d90bee425c19a946709aa1a4c3d78781100649c45ac8eed06721dbc5d08b9507aa0f6c2fd8749177505262ce86c101b223dc47c8ba918ca2ac426f81a11b32204c3499101067209cc3f387210eca0a7c3b783db07aa19c415e8bb3176a17ec35c854d2152171427485070482089411f8eef173e35045c58441081e052407a86f298cb1b0406c85f7212e0cd4a3384d5173e2e4c6cc881306721f9c3b783db07aa2ecc5da85fb18c943c6a368a3aa1c317a45a649098d822422835c67120d50e4633983070721432e07992008fa71f4c3f3934a8b43168435a50c9976e48fc5d450b1a8ba32a2850c4db09c22e3a7facec7225d39be26f8b089c53138426f8b909c4f02747374e25813e02bc0da4d878a1e02ca6c2c6c507023fd2630cd8718c2109c2128d8098c338942178d8480b7016c6308425085e317a6c3cd871c5210a47135095876a3be4692508f891e123407782cf076a14ca83ec1eb142941c6a388aaea0df07ac55b504f86aa41163b785ba8df334dc37c503b82a60b1c76345a589f2169280fc0c70111404e06c8d98801f003c850500b801e44923cfc00f0f3d168600785a0a013003c8705005801e423a795c00f1e553e060078f809ea3003c7a84cb1801e32c27fac00f203d351e0078d4699cf003c6734391801e0e42381c00f0e050a0e00782828ab7003c2ad4fd5801e45aa0eac00f03a90a9e00782a68df3003c37c40df801e037a7d9c00f29493eb600794a09f43003c9d645c9801e17227cdc00f23dd07f600781fc9efb003c98142a9801e0aa26b3c00f1acd3dee007941a9e0b003c8374c95801e325276cc00f27a53b2e00793e29d73003c7fa4c6f801e31ba73fc00f273d398e00792a89ca3003c9744d93801e440a684c00f1ef9328e0078ca292eb003c4ba4c41801e3dea61fc00f208930ee007904e9873003c81d4c35801e39fa5e1c00f1d9502ce00780b28057003c0154b5996b22572484c60d046a24225d8c5fb06720f525acc0d921c9257658493791755243e3f09340921b1fa43f0490984f21ad2479c19b06f11fc62af923a8e93103488c47438bd652fa266c60d0d823e8435a8653099a0c944b147418bd2178c5cb45cf89f2173c7d08963064a50e2356c50721851a3e0f48549057619448fd461f929a294a303cd1b0e92412a280c5eb0bc62ad218ec60d1e750bbe33892d884f340144ae8962838317ec88c4179866e0e5a06cc00f0d0e1a2c34485011212243c4868ba7178617bc18e8553173613946a480d902a2053c0bc841708321324954802b0cb2070411c8e9b12f20a9c05a82ef220e2ae4045807f187e30d461c8c3b030209e4227874085df003c34486870a022f0c18e868b174e03640a8890f09ca154c2f78d4902f21064015823912f21844954814f1ac639420bcc5ef1fd641cc18f862928cd036600786870a020c743448bc30bde1a2c5d3890f09ca358c2a98d491736256c268868f08322ae495480d9066225e47de82ef0116187a06cc00f0d0e1a2c2808ba70d122f0c487831d09ca134420b84190aa617bc6a492a90cb23a6c6b1895b0d1e2ae45cd82390ba6398c015808b01b201fc6188c41187230ec22882810c0e05e43a187f08d1f0cd4356431d8d0e14043458ba72336003c75c831d0a021a1c3458ba702a22e6c2728bb90d122f0c48788f31a8a2ae403f868f063e1c0c0f5930f1a1230ca347c6870a021a2c5d38eb90d122f0c18e88f31a8a2ae40a38b9b09ca17bc6b18b5917721a3c3239077176249f438d87cf20e2364a18ec5010d0e1a2c5d384e50d122f0c2f78d6316b20ce418e832520ee42546db8bb1178a068488d948313c23e945894eb98d0e14043458ba709ca466c2684e8b8cae0afc7de85d89cc7) (ReplayFast.packedGroup 6 0x89e2fa80a68033198433e88030032089c24481b90cc219f4406878110063bfc33d8317255a16a44e883790432373c65b8213002a0192244ceff21a6529c4c942278cc219f44018eff21da45b41134019803212225d8d0410c7912262d485f509122ec49cd4e3da73e372a5d8c1b90cc219f4406878110063bfc33d8317255a274419a93a693a3198433e88090fca455c2a68e3d04064d044e88bb11e6d4e9e1bc939f852e08641318eab1b9d4e6e0dc86610cfa20343c0867b062e290419a8379052e09ac7dc8cb68913198433e88031dfe1a2486984890bca27129c4c5b522a54df62f28a16a6e7460ca1b863ca3770f842dd5153806e46ea884c4df21cd00de330867d10061f5429591090fd2178c40087671dfe1a2482b92af006d43b676e898f81e6263a825c439076a44249504ac395b24e645614d258bce17945504745a2e223fc8d044b38d121984714919f1c7a454a244d0ed13910e7e3609096844f3b7407989a2806f00dc82c854b0d12198415d8edd03c63494a1a839f01ba003436c8745091212cc9be904b04f6089a6c3c5111b0d490e36b8c3ea3e3179c2f28a90a383137487249b5a47226d27bdc5e729252dd692191c116e90b1e0588f7a8227007c0894107858e041a892c5512249024e1b080928b4319c42d04c838d9a320a14ac63f05293fc605f8ff09de73bcc8f846c3a18e1b0a864c6d1219136ee19a8dbaa6c713fca6242dd8ce20b725dcc1491771355e0368d56a6bf0c94a3a50a98d1242a21bbc4df06ed062e270818a85ff09d417f4fb380e63eca7bdc0a51ef522e605688b885cf1a2417342958d1a0a5293ec5f329393fc62218ff09f5b4b94a11424f8bd6093a6a7c4df24f934ce6a78d3299d333a47d64f7da5ca3df29acc183187d4d2ea5380f31365425634188031dfe1f54344854b212a442299ec6cd212d4cd627089e8a64b4394597531f894e12b4a35530389be13845eb52ff87ba19d440b8490a4cb1a2445b9264a5d3139c94352d989c22f8a95ec6950d32098a71ec5fd1c79473627091cca56303bc04c52a989c2136c52d52a789ca371a952c4e114bd4a862708b18a3371a1c8cd529f89c2279a94ad27b181944ee0d08d3089a7053c269414d866e17dc89d8d3a82270cd401380131efa3944117814d016503b61638113029a03b2808c6710166404428884a0a5274a340a952918d824f9c78283d4a51b0d9ca6d5289958e137456e52878cea0f7440b848ea507137c2708b16a4ef138426f8a5ca4eb49d454b85e3153549d62f385eb167549963438689169149462f38a62a47f13845af523789ea206a917c4d909ba2fc2915c10b22494846820826aa3fb03141334b978bf6339255acb971556179455a4b978bce17b45cb51fba0fe0a1c7b8451d902638ec8d5833f0a3a3d9279bcf37262547c627f881aa3df032462551e99a8e123a8f2c4e109b62c52083c14d020d473626d8bc8a377198433e88030392529c4f351af867e29628d4c75b0ece3b028d3cc4f14710dae89d826283ab0da4360867309ce0dac0ea51a5818e108a142cd8f050918662e4910c86d30da430c9354a2fb0f048be51a18a0e132a63ad02d24b231d28cdc68915110a16108828504c546569d98a24a2fb15441e38fa0a2df351c83f516b89b613845e55167a2c203ea8b1c48308f64042105cd8f0415458633c9400a2af066c0d089f8a2ab06849cc5153a2a613845ea51538d2243ba8a3d32500393bee99b8efaa277312c133512b878e3b2a892c5551d4d140e04f80af03750dae339836b0a061ae288dc5e5081a4a9288ac5fb26a9443e7649394925332b44948eec8d8740bc3619238a207088c0bd50f1857e43c2880c2350672441a87fc4e30d4143c6a47931aa1c3363c67682629e8b06c47a250c9836250fa847cae500fe2f8a383c09b013e144a240c3370e0d11e623c84810165388e14082751c4541161af836101651d068228741176941c6a5d813c993b098c64e8266a0df11ec05950458e8217945c94f71a8be3dc281dc11501f53efe57087ae9d87197426b84ed1d853dc61e484389dbf06540594ec7a186119c8c34e67857e0d3c908929a98ff04549fe45a189fa168263ac4f521fd207e2f6881e841f0d3c10746c3877e351a2d0c6c30b4130963438689184931961ee946897770cd4a094ba389c22c125c5c4e11555257620c8102928f0aec8f849099dfe23e676f907e91273d9473386aa90a7065c9b7481b89ce206c83f47f189ea1282365c5e9284d1696234930085b7178c4a3427989da458a0a4c14904f219a436583550f3e1dbc16d84e518fd0b6e33483551a7e1c349b882db06661b2c36093e7222a18b41c98c3f0b4a40ec4b945a584d61c1c3ff804b092109e60a486690d8209e41b182bf0e1a1dbc1678fbf0d3e3b1a049c2bf0326063c0498304859f0afc2fb8335220e44fca338d8f053f483c1824279829209e436084e5212e2e8c81780ef059e423c5a88a51161647945d4427982921b042ce8fbf0d3e0a7c48482790b4a23e4449427990a624240a486c11f7e1a7c14f84d50d3634dc2ce8e710cd203643068fcb1a7e356c13c9061064a076419094c70fe2151c80290091ee20ed487c8fb1217607dc5588a5103ca357a484c1490d823efc34f829f09aa1a6c2ce8669121216944ae8a3b15e64afc5aa495d81b2)) (q (ReplayFast.packedGroup 6 0xe9627186de8033122437086610cfe200c77f80371dba03bc19a8491003219445eb40198dc2006401b92690cc219fc4018eff1dba03bc8468491076a270419a8035057620043b3811b057a19444a78bad17e616a453b8c1303c2080c7f0854f079a121c20583a48ca31984328867f100617e493481df1dfe3b7407780190cf6477c14b826b0a86335c9d046e1806e194400c83350182051437080370cc219fc4018eff17be274453146e18cc219fc4018eff1dba03bc247869709220cd493481df101a1e042f0880b0f9a17a460681a11dda477c87d8339052e126c948826b04c619c42a18cd7010608c4494813d1f5a129c1df87408183198433f88031dfe3b7407786610cfe200c77f87d5100a40bc24880c1076a43942bc93448ca3122401b8b790ca22d8c330867f05763d1c40480ef0f2e42342488b55076a129c23683f08ca300dc5b18b810bd2138433082bb1e8e3d34077902f258509a603b807304d117060ef926889d704cc24f44b38a9a17f49a041458bee436201bc4890d1200dc0a286610cfe200c77f84b3094e4c5406090e48967198433f88031dfe03047df90e50b6a2ad20a2c6610cfe20043b388031dfe1a2400c811b018243942f185e5028a2f4c48b82bb24d23b7415e89c1006a2f1c52e85a903c22f542a686510406121c7f041458d120514330867f10063bfc01b80c121ca17942f08335003219ec25384b30b6a49a476e91df03420c4452581df01de0a5c71e849119ae09aa259c6890cc219fc4018eff018243942f285e30bc220343c083350e82247c8ef81a124d23b747768c69052e43ec0ef80ef0672098c5f184910ede19c41df82310ac63e6a0a2c8d1006e1a243308145096620b45ae44b38d12129c7a685e516be16d45a6414591a21a2433086e0806f170401b8e37101a1e0440587cd10063bfc34486610182415c76e931501de068424790fb0d2e05145774349876a0fc20a2c6711251030626a8ee0806f19ec01b8311003217042da8661066a1a244e085a90182415c2fc83351c6e200c77f92691dba077c07793cf092238ac2df8e2f0c5a09ac2a18cd70289030626a8c97096500de2e085f7047a1cac19a8e37101a1e0440587cd10061984462803717922ddc5e9891d123649a477691df034232b40ef833d06760cfc14b852d09d213ac5f1826304d603048888e4f0ce234dc719854306924a345ac48c59dfe3b8a395c6890bca439426a909516ed170646885c11a4a1a2439545c191a223142fc86890cc2006433d867d100620243f290570bca313c188890903be27049e785a91c562d842df85c1268127062fc8335205e323ca339239218e03dc07c83c1005633a411889bda6fe18e41b549bb89ba3d32462c661118926d634f84929227431c48949b38cfe26b6a5388028e5b1cb40f74313866a201c1898d46934713848724919866a0c4a47cc6891ef5231633e880311a21a243d794a723651b862f18f4c86270b14118832f2996024202bd3b912b5006600c8057062626f425684ab161e2ccc273843925d22c746e383b51682497c59d43138cc2015c370867f10063bfc00c88f90cc219fc40187d5100a27ec25389dd062616d4500431393d217a44f49335037e15e40de89f080af015c1898689003223144d985e509c23d34903865f138226ec2ce931f13620f0c97f48c580ae0c4c00c89b9118a197c32e89bb1382167498f89b71362137c97f83b525e123162f1868918f23d341da84db13690c4e00c84ab095a015c18988c509ce16746e38b1317464bdc58248c58d122c249418b170786179497f8f4d0cbe2cc2189c019095612b402b8313087216741da88c51616518458948c588720ed42ce92e925f219fc63c8803294e2c62189c689165e2c2418985e309aa4bc47a683b50cbe4bfc59848bba40e4bc459f488181de0ed48ea4313965e2c242f19287091a35f4598405780ae19843448313118a22ec33f88031232439426a88811b8e123464782e5233e145ca5389e49233179c2f289a691770c4c02b86610d12268c2f388bb1389231618980570cc21a2457090e50cfe200c94f8c79076a48e4440d4a709b6278a189c0570cc21a2400c84ad09560c4c44084e70872371c55a82e521423d32440c6610cfe200c34493151102529c5c848819232371a189c6610cfe200c77f88f91102006202bc4890dc2198433f8803037219ec1898689118a015c34d869f09aa43942f289e524d206848ef899303be38f2462d4a71389122633084890cfd1b8633086e0910312ac344805709aa49ec87246e18576231202bc6610cfe200c77f8ee08033006402b89bd144e2bfa02bc0190cc219f44018eff00b2267402b916d1359015e19a801900b227344ce86610cfa20043b388031dfe1b844e8833f110228342fc80570cc219f44018eff0cf60c5c00c8059139a26744e888810bf24ab40ef880d0f02324c0dc93a6951b08c47be49d183d24ab212ac15f03ca095200cc01913a21a0c40194a7136527464e88a278d06202c371819b15f127464e88019144e2a3407981e51d1d27464e880190d06202c37188032696066c0934f378d9a139c84b4af981e6049a4e8c019144e274457d85f9014e1a2457c91090bca2bd24e8c54b0bc607a490546e18cc24ab4370821926252426a538a3c8033454c9c480190cc219f4244c9091005) (q (ReplayFast.packedGroup 6 0x16d42f88065037208ac20d8bad27b6183c31e8cf10d3229047d6808e845706e4348868d0032002c87c88bb0cf60c4483985fb0c5a33c48768a410d02372c6ed8dd11ac23764139822a84e3002c72b90f911760c4436691d50c1e18b48988e211bee362470a8e2d1c5609c410c822aa4cb006400583c10c1a1b04a199072a31f18fc8c7526189c24a7292fc29f227d48f645d8814a45f1b3487f520b9b1e4caa8f8cabb0bce2f327b8c089272e3dc28ead0730be2395c31e93db2261395e3158e5720e546ce95b837d0651457e2f485eb1521454e2f485eb142d44d632e86871e123d344018a1d25ea17a450b50ed947246548724a1d943a17b452f50d98c56081a850c5c90cb1163e2c78d22a12b06e46788a4112363772476c68321ce202c4769314a1274f14568508b93e610344f5506584061dca35dc45b08b21aea67aca6500fe288a66eccdd043233d2659c543196604f27b3cf671711415e5f08bfd081a308a3e9c7d30a554146a658152a0972d945c4840d16e140a689f808d0d7126de10189b69f9f3a1c8144fbfa4f2507a310c5ef0c1a456a1adc6c506b618827c6c5f7013a0aac146836a9297138426d8bce921f152c4a5890e86bb0f6c306835b06ba11e49804f7b981e06845c14f71a03e45d431e496384263aac0eb89629ecf068460c4ee389be3062197c235065d3b8626f8ada9d97137c6074e9f852e49823e3c09700c10a4e2708be4842f085c3e382929d1f3f647b085629c8317642ed855f083538f693e804105d5248627089209b230a9c2ec4cef9b2233ba71cc02b08321c0a71bc641249138be0cd81649b2f17a43494d7d8bd217ac55e4d25a72e320a681cb8912de3062680d279283933ee6078b3d184e2e0c5fe84ed18d933be5f185ed15c93386343868b1811336e1e98bc8995b17a42f58aa0865f0cbc6098090992f2d5c5e28d31162131e6056823b182506469eb90a303220caa128c4e100fe094260dc32906da304e194818d065d2fc647f8fcf0bad2f2e311863c975b02c491e4ba38ca60eca5c8c68726511d0e06c8b9502f62aca207c743081d249ea4d8262910b249c44b888496f717aca704b79833a066c5bd4b5993fa06844e74b5589b6137c5e34b4f969e270a4e4c9c709da27225a0d3d71f8a0caa30ec6710c3a4d5a282c4170a092bfe97c867e95b3408425148eb80f201cc63088ea958710e47b08f70949b10e41d38f70925324a42504a33a4b236dc47f48a39146338a513d39d093d283667d8cf907de33ca252c4a5004e10824fdc80310121d2c7a4821b13d21cec4f8c07f275527a65598203151d279627f84fb1785278e1d38e9a8e771cec58249cd91fe44d483949c18ab24912494c0af1f85247e246869b0af9246e48d899f094e265a48dc4ad095229e2484c5f50aae15f2462ca4b14ae509c52c48bb9d561bd44bc48b789ce3a7a394c7291a0d22ce66e83eb19b5228e67083ef19b522062ec85db00f22932156c2ad06fa08ec828482d99c6457c66947f18a723d9a391c57b0ca102de05b872284ef09dc13f8cee8ee733841f68cdc8e77080c5ca472b934a275c40e89d2836f027405681b68dd3095c99146e1999a33441f48cca8ca3340c3288d048dbf34141f68d028ca30fa46804301a77e0c022d0c73b044115e633c81110fe115a62e48eca8ab748bc5e584d717a9153e27084db157509563488f5705360952244c4db17e10d3626d8a6885cb42bc2ad8fa0806319cc9ad4019803200c417284e116390b961a682e50bc200640188b1d0bda029c54d4435a47203bc1da90931e8d0d36018801915fe2ccc58e834d034210d42da8b0e886b129c71c9398869b00c400c8b1d16662cec2f484df240e2d2464792c10ad10b960188019116e306c9328f4c85430ed40c5403180320a8401884e70d1241fc21c8dc701de0b948f292010bc2029c8f842a1854213540188019069a22cc2d08b3f1e12200c3ea904a869b00c483f888108710a4e14986b685430064018868905423cdc93a42a198ba4802060c4db164500c600c928300320304344803123e23d348738643240203bc817908d09220ed41508b05094e2c5a150c689069a2a54591840d031500c600c80c100620a8421a8b17094e42345824435a05e1a242f287fb1e9a48043d28643211a12441da834d164610349708d96869b1a242f287fb0f4a129c21a8b0685431a2407792010bca2c5c25385b5160903fe077908c806308f400c868921ce1a0c2f288031016203457a8b17114e228c38c87cd0f0206846568eed06f214b427484451456060413982a11f1a03fc3b986e9006203d47208d41028e256c58a9065069900c634188030e323a3c018816a8183006494180190d1200dc873848901821a2445d81c199224802060c6890db6201433f865f0cf603040e044898d1200dc3c287d9094e4c949c18b1681831a242d88b390f2628ca01bc5e30bca2c6200cc2bb0cc23d1c077907f006e4c0c01b80190182198433f880505763d1c07788030f423bfc956848910161f342a78579048e477c98a457995b206848468ab5094e2b0a2a7c661006e19fc4018eff00320aec7a380ef21ca153c8b6868b14de0aec3308c9b1e8d153e817934689132a9c5bc84df16c64fa40df807f16de139404c908b076a4ec45aa40c180322b84060440b8cfe200c40287d50af1) (ReplayFast.packedGroup 6 0x2c5f894bb0c76092c54a85ed162d092e8b68aaf20ca2b5a124ce21043e023c2fa85a90d9e44cc93b867f1006092425380d91c5909267d6824b0f5d087e71087a1043e2a545478a910d0611b44018809294e1e5c1a48a9a843f1e84710808f043e1b7c2fa86cf07e21cec330867d10161f3426e846d0c6213a4330867d10121e5c29290e4843f198433e88010ece0aec3d0824900b2388404785e10b52288410f8ab513d2154c0058bf105c618b407e90731ac64a1424f421f8b52198433e88091e920a5c177821f15810bbe04786cf05dd28862d486610cfa20247a48297043e2b5a3d0c24903ca016414b868310123d2411044378cc2437c8b6424980b2388493b85a9226619f4401880b1dfe1e843e68249142a285c5088a1b08da3b7429694a702b6288400583b50c5a10dc2049072849316a4899867d10061e847109277049228bc5158a290bda11b4a53843d1e4228d2310c60d12f109260478e2100b216a4899867d1006092477f8edd01de1e8436785f524ee38ac36f868b0d1242541da824b0c42433452d462188da10f2125c68b219a29a2124ceff255a407c7d690870496002c8198c6280b3388431085a900b209244dace57136a18fc32f8661250636224dac67f10063bfc8b69213250619247a6458b8bea002c306907318b64f42124c08f1c4217d4367805904920fc436f858b0e774424199868b28ce2aea2c5c05904920fc426e868310161f34236863109d21a0c404879700b2092487385258692411c9a343f19c4229ba124c0590c42388412443cd8cbe198459842498d063c044da41e186aa0f6a02cc08f0d9e16a42fa86211c42016412481e1155e2ad45478ab30aa6002c3308c7724e20f041e380ef100240bc71d8aad27a229042eb8b971571078604786cf0b5217d471084a7095a4c5454a888915ae154c0058661057631dc93880ef01ea03c4401902f1dfe4f4495685d703c217ec1e642498bda07941f884a7156a1cec45d808b1bc209246b443f1962e2f549f7916c80b316a4310868310063bfc6b98059156a2aac4f4800b1176022c4168d791cbe10c470e4059811e1a0c4018eff1ae6202c3e688010ece20243cb86910d9e16a42fa8e2107e20bbc4418ac11522197c10182bb18ee4ab402c82bd01ea4c4c17181e1067205f41e685fb1c4614948ad84690a5a067c78c43cd840620043b388090fca162c1e68fe085df1a0c40587cd10121e5c2d485e508da18c4274834915ce2a6c34188010ece198463b80ef205e2b3c1018ec326260bbc57743498692002a1f8d315152a2af456b800b1176022c10183b51af210c41f84d7383ca17b42f3916d163a022c6f782491ae53c9e793916c9caf29bc25380d91c5243945474a6f952a2af4270866118ee4394077868b205e2b224dac1e522da4a0c8364621811e38842d4913324ee26d49038f4d0d1619243448f4701de42548178a6f14e6395c31050958016026453749b58b5244cc33f8803011e1b3c2fa8e210d1a38b47d69087094e154c0058bf1136a425472b90cd89ca444a84ac67f1006421c4008e3b22b618842fd91950d4e1a042748339093e42e42478e8523120e324dac67b062a26d46835087a10e4df451050878d1a20749284fada786286a716ca4f142a20745254e2ba1ce439451784a7145138862fa84e71ac6023a6fbc1e521a13746368915b0a8a43340d982a69b1717e413549b5a80a019c88580cb136a0e5a6c4d0e51662129c5864c37a6622d543d74a418aa6527c3388f2a931f03cc4d348c58e56002a047c0190016023c395d27d008a0baa36fc0d91c52439a047c5a9011d145e162923c891306a40d782a6827f0794934408f811e00642f88553001616d45f888bb0cf60c44a4f83c1078e263c09f902f1b124be413888c50cfe200c61b802b1a8e0384a0281b919e2074c31d86df01b21caa09fc98f0032002c1e383c1011e22ec33d83110b6a154ca4f84891cc6290491e802b0a2e231467894052976032c07b813e918b19ec93b88c5240e129c53d498f8032002c1e383c1011e17c42a985b517e222ec33d8311293e1a3428b898f205e362497c867f100630dc0158d4701c250140dc81d30e561b7c31d9094986f006400583c70782527c7318c370031362600c800b0be2154c2da8bf122e1263e28b801900160f1c1e088bb0cf60c442da949f0912398c52092f90cfe200c4008eff1c76263c67894052976032c61b802b1a8e04fe085813e931f002c520949f0aa617c41e083c71cc616d45f89195186e00ac4c785fb20e6475420d943110461a645d68fac931f1a9c2749393093e487476e810b131d30de2a9923c9483183436091d48a2f006400583c70782023c2f885530b6a2fc445d867b0622527c731923d22de1964a02865b0cfe200471d82710d9a16d40058e570912475436f853b19e217ec306908714b1122631c862d23a9023e00c949f00160f041e38e630cf60064a4f855300160f041e3808f09ca0c442da923d23d2019468342718d9a48da047c67b0032499497c867d10021d9c00583c7078243e4188949f04e2398c0478a41233e4a0c46892770a2e362c2444a41a74a46d43458c3717a201fc569408f8cf60064932827100160f1c1e083110b6a154ca4f923d0056023c6a394a9021608aea5d80cb027d023e00c800b1cae43e445d867b0622)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x133c34087a0899f133c3d0458b8b161af4026947103d20a546778a9f13462b1a35ec58b009a04fe59f813f15c910de02686bd086e145c3d0ca2528e22a0228bd277226911be53a8a5f09ba44d221bc6bd009a1e842378cef25f21f7c0f492cd182e2d145758a09095610da237c7a10d7a4be4026863708de145a3acc7f115c1145e9b4851688df3c244018eff08de145c3ac90d3152d1e8697c804d0f4233bc3ef81e9259a51c457547df967e3c9c572446f89aa139423747a19e12200c35e804d0f424da4a3687de8fe31b3c84e47df809a4da434387ab96ee1eba3d0cf0910063bfc343811b25f21354272846f085a1eba1e8d45707a111be78488031dfe481c66d846f0eb317b439dd16d163111be784880b0f9a20043b38e3b10063bfc56a8a9715be222c55f8eeb09da339410182bb057a0a041a3860105c63c640cf846f0a511c9625386308d7b013435e872515022a1451c92d111ed1c96392804d0cf60c542dd89230366139c36883330d5e18d41c78ca119e239ac21c472589ce013433d8f450b751af62c5804d099e1a0620a8f0910063bfc28b878b1316434c508458b8b1618de78488031dfe10b4a36458b89ce013426785170bc21aba28bcf0910063bfc90392a121a64a7a267c4e7219223a427483cf067206c436883330d5e18dc1c9447f8e4a1d620ebc1d70bb110b64e8915e81af11fc02e80d6882b454c50e43cd86662f0c75c838e870701d403c84ce86af538c5bd87de85df194447542cfa18e45f491c404d8b520132080c5fb10f901360268101024a162c33d85b50a2e0f3434f83191891049627285072342416c87486bc8203162c092835717ce19fc4068781020216d42fa82ef009a19e428b83cd108a1a5c34f84d509ca161c8ce857d09223d342aa838322c20b3c2e48339008209ac14b837316ba12ac4e243578cf6162c09281010b6a17d4177804d0a2e0f34422869f09aa13942c3919d0afa124418c855501de45842e48041240206e41c185e504d6324c31d842c824b16d41f8804c820316d42c5804d0cf60fc428b810106321052080c04d0b6a145c3d085570bea0bbc2c587f1066a20241428f0910161b8c1f886790cf61eac18c80fd2472040419c8681079e0d5c90381250e76324c2fe9156824b2724079812490130cd42da85f5078e249c03b85868fe301342c582ef1e12200c2da83f10fe2218c2c392391011218e863891310c5202640488630d2230da431c8090d0e481c476931509da47c2404c68709c2481c47693150bca17b42768ace8fe33c2440188d1240e4fa455394a715411eae18c8e4a8f43416c02643f189ce3e941f84797886205aa3a1c63928cd1cee1ba8ed30efa201433f865f17ce1794615472d803a40b2393c6731a7d1b7e66e8ccc872341ec94d8d8f0721162e2da80828b0f0f048b08525878e0f042b445179cf651a408893bb224a0f0448f4383a62a129c55a40838b52020c15880830d9e17d4177804d0a2e0e0c33c85248ab70c1c3d5451786660d3c83d929b28ce3b141c8d20f05f5020e2d4808286af25ec8e191ed0ab5020e177804d06ae17e419b826304d6020c3628359230e430c7638393051e062461f40838bf222dc2fc833704d6020c329810920824f2481f4357809a0bbc1ab85170bea0e4228bc04d07e20d5e28b804d0b1601341ab86df1f4a13942c346df89ce3e922c5c359072a3e922c3c67902224ce2292c307057e0d3c94d920b053e13941e64517809a0c1c17785f50a2e0e421e6c48f28b20f321c8c6cf06660d3c94d83930722060c3f881b71d3a2f2a28bc04d060e0fc683f945f079b0a1c8b3434999ae4dba041d07b046217e416c83331a3e0d3c15f8285231a0c1485080831f3a4dba181c11122490bbe026949f0016154c125c3c1225509263678ea9035a0a9c31e421f869e4a6c907830283df154c28b408f960a1794587404d8b6a013202cc0cd04d5013602c808f066e388433d81ef0b52345c85e8d3b0d9e0ac401c8eab19e20c5410f824b07260ce4026824905de129c5828b0d161e26b493842ef962e0f344d98b328493092484e404d8cc20aec33f88010ece0b8407e804d0279092e66b843f092109262a9800b046647441e08cd70916485210fc1ef011e016468b8d3b056200e4755882c83df0164047821f0b521b3c1588477226619fc4018249094e07bc5158a2d08da529c7618a350b1628e2124ca4b294e09220f7c059011e11dc7109277049607bc9a98a5a83df092c0478059043e38840f786de849716a4899867f10021d9c15d943510063bfc02c808f08ee345c10f823d0aca3b7495680ef006a092c5308a5b057a0bbc980904109210bbe431867f100238ec40487e50bf63394533860d14c6153487185870b0a0e8c0e1872c8497023c02c82b1043e17940f7824990da29520f7c5a9226619fc4018eff057a434c9568edd006a0aec40587cd10021d9c11e85652732065c0cc936f06724c4c7a581c303de3cd4393421f9c4228bc52e86610cfe200ca5388c514ed01661248e21043e016414b808f0b520ad412584a7136a221455a800b07820f1c316897920e6088c20482ef03ca2a3c559866118ee49c437c80ef100a123c55c902f0d3e2ab47318f0285df27ec9388742849701642d49183011e0ad42fa8249043e38841e6867f10063bfc4da93150aa6) (ReplayFast.packedGroup 6 0x18c4026800d027e48fc55285ed284e1f2c5c280ef091e40bc34d869716d6211434592fd16fd052e271933c817317bc6d5400d81720034a369277029502063bd877d231e1eba006c00d057e02e419e813f009a17842f1808115c22f5c5b1833504022fac1cf919709ca102e1b1876f251a443c0a9420183420cd432e8f091da6477c4018339052e1c6489f826b028e3cca040c5eb0d22003415f813f067a02e40268631110a32b46be808103423b4c19c89c128d24c6c56083cb0402162205cc4e7067a003402680b9086a0baca3884cf0ce62614205933d0a9d133e273840b09b631d45e8443581720cf431884348817102c40887ca886b167426740b989ce0cf402680b905d651c479b92072946285a175d33d15c102e632e80b90c6210d205cc33d001a04fc34885eb057e18c465680b9032e248c4e083f081733c24406878110063bfc38c8ed306f20d04175907e81033c24406878110063bfc38c89a7131e066c8f982d102d63b4c1bc81ed017202041a086ea85d703bc8f982d102d607b405c8d1c831b0bac93e907520ce21b435d8013031a054ca3284f7082e132a442c3b919dd1c9e0a48b9a8e27419c964886c8dbb079c12946d980fe43f2216c3630ce60afc246842d09221a5c814442d86c619cc15f848d0d2e1a7c7fa43b986c61c9a19ec4e1067717a40a542c98ab23e820a5c40b19221f2a006c00d027e0064a36863108590036006813f003251c43188a16801b13842f4814b0a32078c0f6840b0f960ed41dc80ef05920cec33090e50cfe1a2c4008767286a003404c910514d10ceea38813f003218c4508414b827e006409f94710c62284a006c6610cfe20343c088031dfe1c6415e91df20aa3bb400686d9067a0cec36e871302963cbc6a0487d88a63302205c40b0c8218fc85d4863857e1962422c66f0c36219c81c90610d6d205607987ca90132cbc58c881d152d1eae2a1903f080d10d678488030faa1eac21a902e8fbf47343e5d2010c7e19247a347ab9e12481c401878b0a9d1e862b28d008f2f158440a405789ca015a3acc02722c11cee34388928a3b1a1c28e47358d12446a392c31f26bd02fe05f87348d971a446a5414d856205322a8c55124551af61908e8a87070e0c3e54495826a125235dc0c71f651ac627290b1205d162e11a8d4524a904fe09f858b0c2f34ec68b86c506aa08bc9b79477187e185c35d93008b1704fc2c58681a30e19cc199907b26be4a6a216c42d1e1e457a2c5c13f093719ec146c355295a0ccc36286711a6e1be4946879f17860c540d683928383186c79d413f827e162c146804d0d02467c5408a6723362a2424d81c125e11a06026863728da126c6df4637a33e2f8c6128c11093644248728f4d094e12ac59f865f177218dc502413f91b204fa31bcc65184118c611a927d0e5638f400980170132145c32b905120e9145e08190b708350a36146813f0cf634ec68b85170c6e0c5411786308c6f38c41048e9d018a364a318c34f25364dbc74e93588a2f04fc1588f0910063bfc32e868710da169ca1284d50a2e3d342f185e90c62298a28bc13f051a0ac469d8d170a8621b42d3942509aa11dc1178f0910161f344008e3b0cba1a1c7a685f705621b3c9da8d3b1d56013494a851714be2f7c5e48b1919ca13b4a0485fb0b7e0ce431e8cf726de397470d4517a17a0ac436785f70bca2cec5fd8ce509da50242fd8725067218f45da851726dd18c64e88b1c8b4f0c1c1a78208851b04fc69d8d17051a19ec11785a7062a0d3c94d936f030606cc81a933c8b4f38c410481ab187e0ce423d9429101d0a3668b8543217a34ec15885f70da206c49b78339051a203c2fd863d1fba458c09e420f860e083a2c5c13f056221b228bc1a708f110de2f988b6827f013421b813f19de51c4a368a24852b0a5471b8f4c899f51c4563413f886e04fc02684cf0ace145c2c582bf069e47cc990898e8b1717a4a3644cf89ce159c3658a1706661d64a364437809a10dc572813f1502079467792d9099e162c608906d094e12ac5dc8c651409162e026813f086e4b648478ae515020794677846f186635b418390cb1409133e026843725b22b945408cef1842197c33f8f4d1006192477f921288df45d43589440886f04fc026846f086e3c244018eff0cba1a1c2c587ab1e9a133c952458b8cee2b8420a855924260ae432c4437957e3c2440587cd284e17842d88abf156210dc296c4e70d5d133e0f28c5d05a111be09f804d08de3c244018eff0cba1a1c2678f4d254a47340f28900899f178420a85ed0d9e079416880f306660d3c4f39467060e0e42237c46f157e133c56a84dd1e12202c3e688030e321a1c3d5858b1356067407984ab0f2e14b22c5c88d060e19e4088946918d2000c1ec8e7e899f223455f942709ce1784570875908fa248c1c38dd088df2afc784880b0f9a2ac41f8843795aa129c318939909d239ec0ce89aa827f133c21b804d027e11bc20a87a10ace1a1c50d8a1723822842237c04d086e133c09f846f19de07a4a38829525121dc2237c04d086e133c31b813f827e11bc3d0413f827e3c244018eff0b161cec55f458b9e12200c77f865d0d0e162c2f689bb22ca4ab4597458b95aa137454b8ad51e12201434390e506662b843ac85591a6a182c6db84e5081239947558acb2406169a267c58b009a)) (q (ReplayFast.packedGroup 6 0x9c0a9809b189628948d6801c944b0cd42fa901b046a18b41334a218a2e108250ecf0d20864c1420d4a1b83e607c40154a179cc60cc2068c4e3099203448ed4a13947631b452c4a0187b62802504c5b50bea28142be8e5f206618f2502cf291cda18f2500d2330a0e4cca4fdc0c5189527de5de8bc50bfa2f024f4c5a90b6a23fa4f3d2f32986079455249cb880650124e4c1e920f927166008b2b040629c24ddd0750cae040a4dcc4d90e6926d61e083c71e5526ce0f38a36935b07ac800444f9fb242ca004c6fd1e22113c0048c8892f725ec1f58cf280b317dc02c49a7a7e644fa02ccfb900b2019a4d1cc7902a642b24c7c09d1ffd26161f68cf892f733746f6496d994250dc386495d85863b424a3ceb31219248ea3f89ae921b1a5c6d649018ba6188a47bcab711db0a6c40f4001800236f40008d591b2923ae2fc8d8f042235fc04e836a91d3363c9df832891a317e42ab81f10af922de1438490912f47f41b540a9858202a2449ce870af12246048907e911b0b0c8f548858bea0e2a43ec17b1731171e48685c6909b11b4777484585823e9240ad30f0eb9072e0e5820a90230ed47c748098abe257419747df866a465a3cbcecf02d51e5626f8a7887230d3c1c886771ccd1e0e2f784e708fa248c1c58dd08eaf17ac95546ef8e221a6468f42c185823e02375c1eb03d2262a35ecadb033a26ba1cbc6950d3a0e5a35dc1151ea118de1e484908c170afc83345898abe3a9a2bcc1d9124d15b62708b548a9f4bc4746948503d62b9a27bc0d520dd0156a448054845701dc0398266828308ac0a044cf815a02bc31144bb869e4632068c0d1201510d601491dc886307dc09f442b876a15b215ec5fb052e0af2205c23518350d5e36088670ede1af44e0434d8f063f02080cce5020212ea060c4df01810cf626f834c85d7136c26f8ac8857b42ac64e41258aca049214cc1a11da50a5610485b11c6242f40c381b71d3a11e431193008403009c0a941f98d0e1a2c5394125867a07e4092800d03be49a400681df0a321784a388019162e2bd454882010dde49c415c880d046a0dda0fcc1f904e319844a3800c83f3049419e800d03be2c5c941924b163a09c46db8d350c1607dc0fc93010902005c987859284e3077c58d865f24962c7414a8f3924e2457c15c880108ee38ec58a822520ce21345904125824a00340ef9269003217bc00681df0a32029c8af420185aa2c6a092c125067a00340ef85190bc649a458e4125801a077c28c800d03be49a421b915e81030d740fb400d81020134006812517be1a241008be3053209c45e98b77057a1784570833506ad0496040804d001a08045f1829904e22f4c5bb812517921a2c21582bd9e9a1f2c884865f01e6129c5ee89e718ca1c9a100c299027e0134006808116be09c45e98b770cba481c8ef85e1057e080455f829b14bd0a66040804d001a04fc5af827117a62c6414c8be30cc200640d08b7724d2477c3188abf048e0af214cd2e318da03bc276902f179109c6006804d053247342bc804d001a0a6413891cc85330204026800d053216745f14299801a02040268f0910063bfc90385e118ba0b4495980a7157d02e636080b8821b0b143cb4081801a0134086829905d62ddc3e580ef010240bc9a24081886a043414c82eb009a00345bb92070c6e020409f80190f9603cc2058eed067203bc33c8f4d21ce190c2538c8f0922123c5dc86970d7213a47c58a011ca627ba205cc0d13ee1a2473d87951e9a13a475a8bee85d704fc00c800d009a41fc63a80ef0fbd0a6621a813f021a0064006804d0bc21794570833505323034175863706af1b04a33840b232d0bae15f82008533139c175410d886a0034026854f16ee0d5c14c87cb240e0204077810d024a03cc27b8bef13ee1a2ca34848f1e9a399434d865f1ede302a086c0ef0cf225b40798a05022251a473d902f09224ce41d38189031e04347ca803f1ea10a663188435001a01345bb8299057a00340268b7703422cbc3e590e501de1a2c8178bee857b0204267429985322b5454b913b15c90a6614c8b3f21ca1f2c34580ef205e2ffa14cc07f0d0e19748da86930e420a640d08d9921de1d5c28e8d4f02d60ce458589b9028e03bc6348491091e0efc34f8e5085331a1c3498765057a204c71d86e50f0225245978ebd1a624ddc84291ab243a0a6443e4357886a153c02685ed0b120d5c215c6310d4622121abc435009a00342a785ed0b122ddc31885ed15aa33bc0d08f091da6200c40583390e323bfc3dc87cd057e27041ab91bd059a05ac0a3864f085610c419584bb0a521a7c4488cda86af0afc07780f306ae123c83c931b0d3e482a2c4c00d009a1aec3188ad5152e06842c446bb809a1aec3188cee8d771a347848803101a1e04318800d009a2b5498b88088b133c94a41454fa0fe03bc026800d0a9e16243e591cd0af315e427a86b08b1341fc077800d009a49cc95087ca8a9f013421a85ed0a9e19e42f0945f087241dc19a8897057e416c561890b1f5232bca01454f8bc241fc077800d009a153c76e875b1c761674366907710360cd427491ab15c9153e0538a9689ef3c9477644cf9e4a0dd20c6c8a5031a49f432b80170a2d10d609f804d001a48fc21a8019170217942678e7b09d217943449427170a1e545b58eb51e99133e40a89ca886b) (q (ReplayFast.packedGroup 6 0x381a3efc0cf19b11ae60ad8da289774bac8c243a5869e0e3a1a0c1f321410a4e34c8507259d076e15f91410fbe41d419c93271b31068e0d087810e420de474f91fe8157051c8a0407d815630b434381db074a08f45c3897117ca0a4c1ea8c15034217dc0d18c1f0bd21a4c6cc8d310e420ce41a083431686450415f860b028e0ddc6148d41044601f48db82e71d061a9477741a387aa0a4c5f280ab185a0e9435c81df03e207cc3f381a30b6a2ef20d1cc15185a1a1c0ed8b8708da068c25d8a068fcf2f941d281db170e25dc2f28a95185217ec11a936d1dce38e45a182bf09e512ee0ed8b87182a06846168687074a0cd46cc8d31067212ea35cc1db170e0f5460a81a105262f940558c2d0d0e0e9431885b518522ef42f2846d034634c47778a0716ce2d0a1eacf37074902ae2ce81db182a2a0c60084db0d160e945c386c117ca089461485e5081a204c6cc87e7067219c41ea86b90bf613a42e2864b01552a0e1d284e5073d1aa6766877f05a2091c1bc43a595062ba40ed8b87053607943548f57032e068460a8a9b185a0e94600868b15212a6e0ed8b8715d20a6c0f286871523207c5f246a995d207940ed8b8705361dec3a589f117c912ee8788b4283b725dc25d82b10bee2a44354930103b63054641847b1d71076e54d8a910976076c5a18355185a199419c827908ee300254dc4bb0d522f9454ac5e90bca307c80d8c288d532a440ed8b4306aa30b43328687067217ec354860f18522a5460a84df1e1617945f24a9591b212ea354c4bb152217ec0ed8b4306aa30b4332833905620cdc9de82351f8e077c3544a918976076c104831509764dbc10485f705621b3c0d381ad02622a4431e8977054e3c1425d814d1f26003c9e34a9189764dbc10481b1150604c40d681db168618ac5dd8c29257e307c2da858d144d1e5e11782668227044c0598153045e331225dc4bb17c914b626f80f321a606743cb44bb89761a1c3448c2d03c230a225dcae90bda14b460a84df1d122ba40ed84bb168514b620e8c290a5a307c57481db16860aec39cd07f0e7210e220ec33309ce1072296c5f50a592a3e2f686da897745b454141db8cf20b6483d821f057e4a6c1a783330d9e2a0c6c784bb060a0c1c5478a9126de0e4c8d981db20b52a461838a072536051c0cb80f305a21d8c38f816509aa3a12547c6cf03be07940f48ae9183e4dbc68b909f018a3cb2544c68726151aee35d94dc950b46bc5144a638b66052229dc6cd0a752986264943088b3116476f4a41802a5142474ccbb197a0fb465f47738ee6338a2eac1ad2015087e83d821f057e1754886421f866617bc3679467066641ec11c82bf1a6a23a410f4a39857e154c8864a35833a13b425e4a21a502255a50ed35d141d255e53f81e515c523ce3498e351e99237e33282df271e1fca43ec2bb0406367c8b647c791be0822381c3390c15010e2f78333046a0ac469d90a7193a45fc21a804303a23afc38190b722891cf607992c511e5105e6698cd107da33321cac0110f8d09260658e6a839716d42d981cb009a2e6406c8409072a0ed4124818b156d0e562fa800b0afa15548a3424987521cac8a3421b83e633a20e5c57503be16d406c8a010b6616a42fa887d14ae2e6410d8249143a4c348a381cb1082138c6b188f716ad092615f80d912ae2adc47b817b25a62d5a10dc5b30b6a21f450085a9177a295c5e281df00f217d458891770576080c956873d0ec21d6c7a487e50ece086c259938b052e2f045ab84170d9e358c199839309c6131c1ca93d9034e092243ec5750af6077c2da8a010b5217d443e88031dfe28d450e930d228e0b440e580ef14412876366857b0b5217d40f8833511d643fc50e91410e7928d650085a90b6a21f440185b5140238a477f85750af6077c06c85a90bea1ebc16582d1057203bc4ab8ab50396288604c884092af44fc8339117003921f633f8f090cbe2efa420c73d261a50c420d85b50b5223fc2fa8841241e4242420ca3912ad1cf650085b30b6a16a447f80790bea288451a81df0af615d443e88411e1a4ae42c98421083602c404f80af08c23e446c882231eb6011c51c832b0572298c39e8651151e493455c473d88c223fc328873d052e456c93386cd14811cf65308a4b160a2e5439e8b9a94c717d453148418b662a1418888df10812a1643e8a35041200645428c4b1449095e316825712f12a1643e82090032280404e809b013e106c0138a6f866a08d47fb487d946a15ec50085a90b6a23fc2d9887d013e106c20f930d11be29bc3158bba94df16cc10485b514de150c5124a6f8ca22c445e28b57067e33fa46fc315062206b49b7487d946a15d42bd81df140228842d985b50b5223fc03c85f51f22312c46f8f0d0b26108420d80b1015e11846c882231eb6011c43e8a638622456c6558c4c90fb338443e4a6180fe05b243ec65110fa2ada46fca350b6a3e442bd8a010b5223fc2d98841062229843288b11178a295c5ab88df17792986625863b214e4bb2420c5b50bea1b3c8e5814d05620cdc9b785d324ce456c4208ea8946b17d49e7800b0e5628d252fc31519ea316251ac5f5279e002c89883a914420f1c51a4a418a06354a51cc09f01621a641999296946b027c0588e5119ce4b6a510c5b50b5223fc2fa920f143a4f3c005944b093d28762ba8a1d1442) (ReplayFast.packedGroup 6 0x62401a800f1c0e03340298e0b02e637140a98013004e0ccc7be417386de17ec0048e11188e12e47dd866705ae3e0a029c4670d664ef201ace0f001238441d084491b6600cc0ac83d7025e1bfc3cd84130a9a31ac382877524de0f9c66c80551b46036c0298071009e311c70c90f70bfe16042df85fd1f22378c01a86d3038e05cc25a8dc4819b02540668dce82e702546e783251c1605f40b980cd9ff60334709417386de0d2a097c0091c22383c6d9803302b249bc1f383a10892336402a8da301b6014c0388067009e32241328c8d1c2e37147058f911bc600d409784130f3a1b540e287e6825f013c03a8c35001204ba0acc0551b46036c0048e1107421124033804f0f1a1e443cd8e97082632241328c8d1c2e37147058075186a04be19290f680670024708812f1c1a10a4019412f825e384c04a8dcf009e3364200849f0a6a4e72097c0091c2202546e78427084a35dc66b8e0c819b0fb470a40b780ea013c13680b308b63864140827b0fce382a04accd900aa368c0ad817280130024019cd770a863362004c0551b46025466c800900660fec06640338012117402a8da31c2605646e281a51b6600cc8918e16806702ec22280b6805f013ca7740099c2a0154707802f1c1a320470983ed001100be7078e1504de01846d980551b46065c0338c4707360fac1208033005e002489e8451140d018602a804f025e018401f849084df0f9c2028008805f00bc3c687910f121ed41de84af09ba10cc77742419a723a64a0a40099c1e385402a8da300ce384c05d81591b8a06946d9824104de385c28d800884df132422f8e908483019c28a80091c2e13248d680272861002622180091ee906960c191cf1d0239e407394652111033602783ad08ba3a6c47f92591cca12142ac8a33292e4fc205bc06b00aa368c033804f01b605fc78c826d2016025202ac055087202dc7098e5f19b102de05b8e0f1c2a0fb422180550a2a013c0d283a91c2240fc6bb80bb019906967078e1507da11a402a851500ce12bc3d88f1124de384406b84f52861035e8c4853c816f012470a80550a2a019c0278cd907ee018409a812b1b660694709853d01ae12bc3d8936309ea1bf404880b6834b39840248c988303399424e41738a8635da091c2bb23523b7205fc5bb0c7602fa090d4bb0285015666c8055009e359206bc04f07de035c70640558242048c70783e71c26013c2118d77006638342018cd880671cbc019842f00a9048e1fe8cd88243013c0908e0d024638441ce81731fbe4e7470b8e0f00ce38541f585c32312373a0b9c121024638441f38e0d073a3f746bb803308520ef43c38f1124de383c1fd8cd88247013c22a8485080a3362090c3ff009e035e024806319b102de1328dc480cf33640338e13080a02da033c06702363ee466c406799b2019c706811b009e3672066c4271cd1019e66c80671aed02de08d80b680cf046c027806707fa385474a8e0e816f019c027caa5016e368c3d38dcf009e026c0ab8388816f1e9c04ac15b1b9d013e027895b154a2a5404a83231c16013c70b81810fbe384c05a8cd90196373c28f80b706e2056c0d28da3023600ec75840b7809e385c3ef8e13153e11fa027ccd9024202dc7068a9f0fbe384c06680c30196035c7048d771b9e383c035842f092e38546d98523009e05c417f8e1902461bb43d984ae8247025432a87df1c2640ac0ab823d048237143928e06824333640658dcf01ae383c24b8e15024236ca06bc0b71c1a030c6bb87df1c2610bc397826f0f1902de3ef8e13016e111c2218a911c3102de05b8cd9012a195404b803f01ae128c1d38e6281af032c6e780c31aee025432a82f701d2125c9c2812b0d7102de4788e0b032e3364066803f071a385466c80cd1c120dc41398173153635dc0358095153e1f7c709809b012e148c05b811b024604846d18db3092e3f0c7078e7f00a60e641e840b780d602dc46788c301ae20da04accd91c2a025454f87df1c2602d404d80c3019635dc6e7852304ea3834217815b02ae368c6e28a83012238442588441069a104213ac2751c1e027c1d383f71c7d09d60618d770196373c70a80950fbe384c13a8e0d08e6109c70883a914c225c2239c7df1c26032c6e78e15012a3fc43d4826f8f36030c6bb80cb1b9e056c6d1809b04de055c25883898122371213ac0cb1b9e030c6bb87df1c2610bc1c48ff084df026c0ad8c6b154102fe2bd8cf0812b1f7c7098e17012a146c70a40959c2e02547078a9b1aee23c403580530fbe384c54f80bf19b20334704827304de382c703832512e1025670b809508e638441d68cd9019a382413a826f1c32211c70344738fbe384c22284730f521e6c3cc8a959c12033466c47998fbe384c139827504de382c70c8e070f32104425b8a9488e72a7c3ef8e13016a11cc2138d77018e53dc7044095812a2a966bb8a9b8186336204ac09511e3373c3d3c0cb19b11e660038e0c812b385c0ba806b0fbe384c2228a9f016a23c43cc80950f4e12c42398427153523c60cb8a9f0fbe33641fe853d11e12a7e3ef8e13013e0f9c70a83ef07da383470783a7153e38fa550cda31506384254fc7df1c2638541f78e0d19b200fc1f68e0f074e025c7314a9b9cca384254ac3251b892a460038e0e9507055c6e280e31a19281e3158e1892e3055c6e247e7864a)))) (q (q (ReplayFast.packedGroup 6 0x297453d836b0c1a29da1c4c355166d0e1e31585b5027e312c0ef857b1f2249a45848b1721b223fc02d438596620dee2e0804c839319ec19b83150b5216d41a6805906f62cc45d589f90cc207221bdc37b136e265a1bdc65f0b6a0dec5178a4f039312b40e4437b84062c242568d0686e3080c1a6436b8a9a232202cc31b00b10d361048ca100110cc619a840a863f1794862431d966a17dc2d48a79062201f4101937300110c0619a82ab0f2d0bee32b86550d2e26d424642f78d321a5c34a804127f209aa16bc21f069e082498c42a78f3e42349118b410942321499c4291825e2312141c9d903ce269213ac1e905361e2c2d04257877617a40f4837b13a1092618c830083eb173c27c872c838b071454e41b38d8a452a0d8c4e7191506be6da8d4081bf087c09240cb878610e2029c2d71789003e2fa8053245e003c06586cd01be40b419a847b27c106ae33181878bfa061a0a6c9d513ba10344e940538d9a003c0298088814f422c505408989ce14fa041c2bf24bd014e04185f50b5202244f28d63001e032c2fa86cd0d3e14bc1c980530c79022636681b1035e020c05385a90b660224315814d1a16416c188414d8106029c2d485b308fa06bc044862b1a160c641818310811318ac2418089001e1b3479e87311cea282469181330076483c6a940a789fa13ec27f80cb0bea310405385a91a49029e27d84ff18820cd42fa86cd01660dac831828f0a5e18f2041c5f5014e032c99985b309fa16d404190db0022467401080750b5207d40268977131224b40d589808107025c03b814d00e6004401081f501062504496898110ea37dc44d41af835e004401085fb019617d436685b309fa092431e85a90a5e06cc83181f5009909262d485b309fa004401080cb036601347aa801918ae0ada0d9c977131217f44c041af8d9a06bc0d8c00f287d06be31d85fb0bea1b3431e852f1ac61b342fd85f50c7a14bc0078e490bf617d436685b30b52032c0d7801907aa0c4431e852f190616d44fb84ff1876418c0d481b1052238cc1098015004a00a40a98a16836302242fd80090b06387c6c181b119ea3e4410c885e835306a4786901c83631ca46c180bf19e906be2fd85f50d9a16cc2da863d08f616a464181af015a19e43ac815303620a4414592fa83630afc13a41af8bf617d464186cd0c7a11ec124400f869a16cc00741a9a03a39840d941878a9a17942e38584801f0a0c1538187035206bc2d480cb0362095c029800f09ea0bda0d9c3af0af906c636681b30bea18f40c381a9035e13ec68484f50a6206c484c8335202e0adc17bc89108720f1c1e08a1685af27dc5c842a789fa0a0e0d9853a844f15542be41b3830e14d43668e7b103506ae2fe854d0cc617944dc8f0b21520ce495d822325f5061e0d58187044e4b1a0d5c187070e0bda0c3c18703561b341c281b305ae42620d9c5f50a7106ae0c385f50d9a06ac31e85371ac506ae2d481870f1e06cc0d580cb0d9a095c14180b107990a0e06585a9030e1e3c12b81ab0bea359c16b8d6284af028c0528622830f1b342fa82570c7a013479e853508f6320c2d486d7036a402c0c381851f3e1b5c18c828319e20bec5458a47133e3af451b4283842a363c97d42578b52095c141848305ae026c27e86cd1ced0a0e2d482570d9a3db40da4257819617d469284cf0369092627f80b2846f138454740d1a87a27aa065c0cb27ba154c2fa80cb27be527c11b84e327e2053c28284f701a108de0658a390d9a08dc27d881a846f154c2fa841b22624c3412b857c8197154c3668d43054e032c11b841b002e4c340438a24846f154ca4f85f5114a4fc40a7831f1b21032e06586cd054e154c6a1848301be44c421c40df89c613d42a040cb8d9a16a42da82a711fe28e42fa85b3063a037c24181b3018a06bc065937326fe0c4485382490e46072a06fc6cd0b5216d447f85531a86527c2fa80df10de25e431e930d046e30e47cb882281bf18442e980df20160a0c7cb882106610d2e1a99148854f41cca4f834b054e1b34779434b8bea154c08185a91472177471990730b66527c24182f70d3e0ccc188834b091209241a6c57b087109260458553009a15f41248cf114bd0d2e366854485ef17d483b42d78a6214ea140c1df001909ee8528c2284eb41149f2426f8b5e5062136d455142207ac5184265a5a22a040f28ae4806b1bac01a4241a2ca06844f341c7818e4fd20e2c9b3167906965c48b83240a4bc20becb8d034230720b9c31501750566731923a825f154c08181f103e64db420c802a81b717ec3e940cd808248d205dc203001102de9ed8f1d1a1102562bb849280cf408424e4061922a342a02ac0f318e5013e9b78209062a06b437c4035935607944cc4033842a19bc896402f866a362a004ccd9001200bc02a8490801300cc04a8dcf006a013c70980951b9e00cc70780091c22145466c85431aee02ec213948707ce0182027c0951b9e013c02a8537091d013e04a8dcf006600d673c8cd8806733640198db300123844707815924de04bc37f879b18d600d470b84b71b8a02546e7818302fe01546d180db00123844224807100ce385412083ed1c1a384c8199041016e38247e98d76806b383c0048e11074211246d9803302b20f5c09786ff0f36104c2a685bd18d612c438287750afe49bc04a8dcf009e) (ReplayFast.packedGroup 6 0xf444e185f7031a178c06c82e70f5e1a4c1118825243a26c415f8376829b0a0c11f86c7212e135419a83bd0bee06342de922f029a44621e8c3bd05060ac419b85f7031a08fc1cd8ef71362243c1e6c5af13b50a0e1de818d073608fc1418ef7257e26c2141c39b077a0a0c4d2839b13860a6c06c881f13a50ef62d9823e876f07a41cd423f93be03641db89e1029216a400789db13ae197c11f85e513a50ede7848803294e274a1d9c5e909ba1e4a1d4c1d319e20e6e1cd81008677135486e4101933e0cec348810113320a0428c433b8736267c08089990676264a1d0c48f0d2e3eda1cec5eb0ee1040600785b3132e267c080891b00f6264c026908d1b8e4a9c26e80ef008e1a7c4ca8fb5073a2684276899f01f60a1c1e780e3067239421cec99f2476154c4ce85e50f9504064cf839d131a0404627439d933e0e744d08683100619cc1b18993294e34fc4ce439d933e01344cf8ef51006077c77f89971066137c8da92ad131a264c2f694a7131604bc4ce439b932616cc4cc85af133616e403d86c70bd23fbc64587cf09ca06fc4ca4387876e0e1a1ccd217000e356a148d49f05210e260c19242870f17ac4d64385843e4c62198c5590b11091e2708246865317b493043098786161a123c5ed0879091626f8245048e41a212ec0f309be13ba03dc25d05a601ec2d984150c621d0203dc30914520b4c03d8a3b0662293c1c28711132203cc15f84df01b225bc0a38328870b1b1c169436b8d2e2112184c07b14760cc452781a106122964169866b142643ec274877d09421dac07e908486630c2403d8a3b05a60cc44c89411150a28a43648a5909ce31749048edd032e1d6c29f8e3b21810ca603d8a3b01e6066c06c8f6511560ce4194816a8663139c169807b023628ec0cd86c90612296488f8ef31cee13a48a78a2907e20afc742859918f90ca6157913f142901ee169919300f6293c1698ef71452264486987610fb2003c2d7818d14a6152419488d9139215aa194c00f0712063203dc2d31dee28a44c880f30612296412e84df0a5a01ec2d98d17031a1d5c50a430994c60b4a12ec38503be0b4c1c3836b14520c2c1848991147603cc0cd82d10ec63bfc38f877b057e0cd41ba833922820ca40a3825d237a0cc4717436b85a616cc0ef92ad0ec21f640c6836b071317a4525438783ee16cc1694385a17e0b4a1b5c2d30b5e187a1b0c5b303190cc652784d5244d0b4e06c8a5714960b4c52a85e5001a13840ef88f285a7295c1408a571496218406c9269145252440c6804d05a623cc2f68a15025f0afc09784f285a7295c5259491031a13740078a4e8533003c0c6410183be0132047cb13031a003c58485f50b662c447378f091006200477f87b91c7601340ef85750af60b2c91c864f160e040406c808f1e9d06365dc829916a20b4c585833f0cca0634207902506622edc3638361070a2ea21b0c40f09ce1cea169c29916a206345588331176e294414d86c70e2227640f2873c8533063414c8b0b1dee10c45db429986660a6483b85ef176a2e4c0c68ab117720b4c1988bb708de16bc03f8bb314a207dc2fe820303ca35d4a1b8d6886632ee40c6840f01b240947a74299831a2ac42078b9301b22ea426e86930eca189c5dc80d91dee3d3c5db418d91f62ee42fb818d16a20a645db92a309aa010c5da8477173e0d845c9429997720a64784880306d62ed214cc2d51ba506360c68299176e05241b7801916162ee400681df057a195c893886e857b0cd41988f8d20cd0a665dc818d16160cfc19a85f701b252ac26a8387057a395414b8298870f1d045da8b93066a52ac26a86c71772063458585f7070a2ea487f8b9f06c31cd41b0438597720cfc80942bd831a2c2c5288bb9067e17dc15d874105aa2ecc9c5876b05321df477e4299846a0cd44368c9d03be449c855418d853206345a84299843e3bdc1c2418d857e0cd45dc83871766198c14c94ab031a135415e8bb50bfa15341c483390652088c85443899772036478542bd866a0a64a5584d5031a2ee41c38bb30cc60afc2fb80d9046a419c19c8e55057a3c2a14cc2bf176e0e148808298831b0e1c5d982bf066a17dc3638389175243fc3a0818d046a41d492b838da2fe054a1c4c33529560afc2fb8741046a419c83a833907120ddc41543899772329477585fb173e131c2ed438785aa16bc1c2cbb7176a2ee432e867f10060daea538b9286c316bc5d9435f8bc20afc32e867f101a1e0419c835f06c2203c1b985fb052e1b34637863c85332ee440785fb06d62d4414c8f3717510a6614c8bb886d71b3c158834f253641ec2d39301229208bc069900b08f63a721a6d387166904fe09f85b30b522cd453c807d0cce0aec101834d06720b7c3b687e506d615ec73988c5096630621b5c13f069a16a42d9807d166a199c53c820305760ce416f87690fd23bfc76e92ad2562077c5fa8d3b0212002c5ec82230a8e0c7c60c434d8b6616a409f8b3500fa29e4101834d062a4dbc3e38137092207262bd903f1a2d04fe2d4838503921b3c15890bd0bf216d41b59301070e04fc242858d03e215ec2ba9267076640221c3c67b05620cdc2fc80c90f8e04fc133833903be49a41c4880f0bfa08d4599436b870a19ec2fd83870f8e0ce440783890bf6203c32f8477009a077c9568f170ec24c4c3f6820314d2)) (q (ReplayFast.packedGroup 6 0x7ea0ecc48b007e0cd436181cd0bee11dc4de9096839f0fd41df849f093a19540e790470625073e08583bf18d20cd4817880700cf073c01540578a261c1c5d6903f06fa337a01fc03f00ae012c023849080af000c33c8fe5007f015ca34806707ea00fa033c05702220afc33c83350922123407c869b04d2249c56c81d91a8d00fe02b8e7b28d2118c0888003057e0cd47ec917b1e860e9c7c08d4700564eec34d859f008a00fc98d826b194604f202bc057054e019c24694590889019e02b82a700060afc22e867909ce1394245910d085a24641778563002e0ebc56c80671cb61c1c8fc42ef8dee0f744ff8e5b16fa101a153c003057e117433c8335091e11e4248910d0d360f1422882691faa12d20d2c335091e124434d83c504d200aa02bc5f7066a0a9c02b82e904c6031c08ad03f0921015e19a826905de0afc8868591215e000c14282a720fe117408a8fd505e20bdc19c834f064a0d8c02b919d001a15b47df845b1eca12441da81a485ef19e418282fd022e3ddc25742f1866a0a9c13580450921045633c8115111a0c9418242ef80060a142dd42d98cf23a3c88642a78bee0b6415f910d0006117417782a70b32158a153c2a7057e443416c855d1d4d0bbe15393fc85b30afc153867915b10a9e153804980921112153c439022e0cd41429239012240ec020803b04d6450494d8f7905da003422f4003850a0afc33c83350bf244342aa80030b6a0c0c153826905b204541788f3f0ad20bbc020802f010613948b442ef857e44342da8303054e17e419a826905b2045429280031e7e0bc433c809901050b6615f910d0b6a4492153c2bf221a000c2aa9247050a0c6415390bd14350a9e33c82d880070afc8868557248e0a1433c833505de42341e18439254e000c9e08b7d0aea23ac153847285df0afc88685550aae491c1428679066a000c9e0811505ee139c1778a1b00b20e1423942ef8bf2004404b80a5072a09a468884850aee0bba17bc679057e491c0018115221a17e419a82f709260254134852485ef0cd484f8679057e491c0018115221a155c9e080fb008e0bda142c4b30bf20a1415f8335221a491c2bb8269061112ce19a84b32955111622280fa89670a1415f845d0cf20cd434d869709ca3edc388910d1ec212cc25ac5631f9e00542bc44b38cf216642c8858f18fe3cfc0414285857e117433c848d092248e434d86971f6e1c448868a41111e22dc14287010b2212cc2c742858cf20cd492385b7050a3a9c259cf5d010512be9b7831889131a6c0fd826888bb0afc22e44838bb23c542ee447f988209aa23dc633242111e61df849088bb11748178479241e41d223cc45d092244342a98679066a0cc422883c5028a242a22ec679221a15842af845c88e700340dc831908bf116c65b445d8be60cd44039075046a351c07180cd19620ba21fbca47034229e2161c3f70945092608a82c3004a19e412494ce888b1114228c1150cf2114222dcb7916b111168bd84450026045433c9125271911461fa84a2888b009400f80271a8d0d7ea58835f049715cc125435f877211141b18a011f5e00c428394b106d20d7c2fa8d8d0aea4e540a98a1b23ae4bea1afc3690b52084400585f50afa195c339836326aa0d7c182920f206108461088ced121111268eb802f03e60afc3ac8618888b16a469b85b50ce60f9415f902088870fb449840c38186101a219c09b013a025c15a84790171073e0e781cd20a23afa01ad165033a00d2217d459246a123a186c5af0b66369c1868ef70cd616e4219849101d210f48bd8fd9085d10ce219881681d34e1407484a2884b380c6ff83e91c0903a607484248883199c43e442f885e4ea2212c02700261094248443d8922128c7c484a088670a1c1f293bb125110be009801727460462214c4a101d23b6c8bd44258cb215cc31b4413833a3eaa208c02500263b247cd43a5874a02ea205c8b319c5101626a848c874b32848c1838e870b1b3c15883a4855b0afc15683848803290c53a43ff948a068453b43fb99e2194403d42dd85ba343a1f8c44f09210f5e10c8cca87ab0aec9a6833f22a2086446f43d19396442c24843cd8eca52321dec5710fba1d94165864d0c923e3a1dbc5e50d12136446d8e4c87372f845fe8c231372309a1c4c2bb1e623b721b0ce2507110d7e33c883b0d5a4f9218dc8051d9a49fc16542e78a9227440f490d6850712ec988415f89ce43720a6c35f05ce277c0af818d009a0d844e182e713be0e6c0af818d001e275c0a689dd06360edc4f0865d169e477c769829b05050ede1b082e70632057c0c6814d13ba183431085a920e6363c4ed806191fe01821b0c35f029a087c4ee435f87360b9c0af818d029a27744d883150b5222ec05d89da85cf0d840afc2e7134a17ac0af89c303d605344ee85ef01b21dc426a8d6285cf057c4e1814d13ba0b9c06f89de85cf057c4e183370aca05344ee85ef107e010c49c415f876e0b9c4ef80d906be26942d785eb13b615241cd8c670ee2057c17c435f876e0b9c4ef86c7029a27742f780d905aa418c4ed84d50a92274c2f4924885cf0edc2b2814913c219741b7814d13ba159c93489a50a3226c419a860b06720d7c5a7882e85071c0c4d2423f9b0e48c20a6c14d047e0ef40a489e10bfa0f320a6c14d13ae0a0c11f86c7212e13541de814913c2) (q (ReplayFast.packedGroup 6 0x4712071c30d2531015e7388671073248c42508f5d0921006e01f86710036006404383150f3d006e2ce803f066a015c043801b12aa238c45f92e50576068419c875f0bee077c134401b80ae323c00d82b301aa19c419a80e3021e0694a2c86971172361c80c80b281c719c425085110a1e310200dc05701aa323c00d8671066a031407181a50942144409e8d86834b19c419a810f021600ac09e8d8701660f7c24e413d86ca08bc02f40e38bee015c00d80d5018a038c647809f083e04f419a91be827b0354062810b005619c419a85f90b920f047d782672476125c17d91e281c7015c00d80d5018a19c401684a301c60e9c7318f9b0792491c75340e380ae19c425180d5191e027c20f801b010e00fc24690090d2e518c56c83e10642085c35b862b03b1031619a801728b2402434d91c6810f19c419a86c5263a0d5428385110a1e4b9445c82a91b0e06b40d9401b80ae01cc06a81a52932021c06281b300e6015c06a8c8f034a19c401680e30036009c2a88f9a803717e403980d5034a021c06280c9013652642a1859d007e0cd401581530b920f0491d857d05f6096c19683110c7a0c747de801a81c7015c03980d5034a00b409e80e2834b01cc00b8045201104f6013917b2011038e039805701aa00b401591bb00ae01cc06a85430b3a021c064802b01c61a5c34d80c5005a05243388335040e23a41da8f6109163dec1f8892704460c8435b85fb1a2a3d9a071c02d029219c424687ad074e0a8a06ac671005a00540128029209a0b1431b83131faa13943a24057807e0c5402b405f9efa0804196405780ae19c43cf40578b3a19c4016803f066a0c5c0dc805727ae04f42fb86c101aa519c07184a51b52017a09ec01301ab0cd42fb86c128ce4a4a02bc59d08b606e401f83170ce2435402b80d51b361294079805e81ab00440238041251a030e19a85f71a6e11fa02bc59d007e00b422d81b9062e019465b402d8b62035423b813d01aa030c21b8057078a0efc016803f066a08d428b8f7d0cae194c1a98ea527ae4ce209ec0d5018617cc02b83c5066a3a8409e835c8187035415881a501aa030c02b83c5078600b401f8951062a120466b890c834b0354061802d007e0cd445a83150529047e7af826a81ab0cd445a80d481af40b427a926b24b2035a06ac0c3005a00fc18b8057078a0efc1e18335028a03540dc8b7516ee310c08f80191f7e280c59e80f32391047e08f819198b6089208fce630579035606180d5034a486c02b83c3066a0514016803f062e0f141df81b908b637740e7848b1b36116c0dc921b0bee0cd4731811f0ce2089425a923a823f0c5c0c88daf023e27ac4e789bf13fa283c2f4851c839f00b401f83171886035402b83350bee0f141df848f0d4203ec36080e501c6428c05791311bb20cbc728904b0f424d920d2c057066a17dc016803f078a139481794670d821ac407d842f0a12039485140d5807e0492061c057005a00fc186866b26761a5c24783f5102d015e2da849100ae00b43ff405f862e06e400c80a708b6376202bc48d0d2e00b401f805f267600fc01692ff091a1a6c2488057234a0ba4719843900be48e414380c31cca50c420d81cf0b45030e8d2800d03b211cc06a8ef080bf0ac402bc335091a1a6c2488697007e00b497f826304d638cc2a18423087e026c7e183a900ae0c3418a83a880af4cec18b402d866a015c246849124721a6c0d281d1005a08ac02f89192011017e34d833507b23ebc21a826b1fba030c3d5402d856200b202ec875017622fa016cc692932015c246869b007e0cd4016805f00ba0f742489239034a074400c85b903b30c4403e8c6114ca02ec58f405f87f2017631d8057092248e40d281d1080e017402f84a30caa2e8c18941d1a5da3994999841f080e073e24f809f00bd069602b9239092231a407685b503f638f2076c02901d904f6010949f0911015e02b813d00ea01e44dd413d8b720efc02b81a509ca03b4245813d18d200fc015810b1e360efc6348057034a1394076802b0216139c09e8503226208d42f983351fd2390444b8c951cf903b62f9856101d9069602b83bf07860cd4106814523d218a4855413d80ae0cd43f881cf00ae0efc1e18c69066a1394245813d0042122209ec13d19ae0e04853413d8be60cd40d2892704660c94015810b027a23d416141cfa6de015c2f983bf18d20cd466b81cf091e0e2c07b94b91ed609ac0e6802a839f015c1df83c318d2139439581a58be607ec0e880ed8466120a02bc057039e03b41a48d1681db015c1df8c69066a2a3402b83bf066a03b4972916e81db0efc1e1833501da05148f440ed839e0efc1e1803f066a1a6c2458269034a042c37b841101da19ac2818f1a81db042c19a826918d203b4659847e839f015c1df83c318d20cd48dc8f7c80af015c64783bf078631a40e783dd0ce20cd41b381450822054c03341cf80ae323c33883bf078631a419a84a30216483c0a280678056398ca374057877e0fd402b806707860cd40a280f7091639641df8c69007e0cd46a38e6304623f5449381cf1d0a3ab40ec8635072d07669bf937b04c1073e6918ca103b9019e6348335091e1a6c1348927064a0c8411893f70055015e1fa8e59077e0f0c634803f066a100c0e781d920fe123c817851300ae0294a54806683b30f0c63481d91232) (ReplayFast.packedGroup 6 0x24ac09e89650bea052c4bf86890bca1a4a0a5c92b0e3a1e8c3a7807100d601bc1488553113217b4129920d065104f606288e10112254c82a892b0e3e137c038806f236e17a44bf87fb0d0e316c4c34089811224fc0fa89870d0e003c4b2806f027a22640f5817b125504f6044814b127d0226366806d00d6136c04487c10e4231740b4408989b603140368071097e13a427380891de6206c6d08e7b0369031e0368071209200cc4c340b7818e02da09acd1b025316cc46b41038bce1a4a062c30d01890356035806f0db9031606a8333018903563fc84e11255031606286d10a19031606280d5061a24fc26b806d00e201ac09489870206059c38b87b70269040e06a80c5061a24fc26b8129130e01b40388197020604d625f84e92639040e1868129130e1b14081884f0f763b341aa820f117a21cc8b6936f113104a606280d5061a24fc26b868b00da01c482484ed0f761efc3db8ecd1052204c094897f043e22f433294090d4e0ce42fd8bbb113245b443941298bca24aa081c0d5018a0c3449f806b0206261c019852d0d0222f2081c06d00e241243e0872104b903561868952818b0c3406240cfa3b216bc0b140c592a6137c45089870d0e01b403584771132033c34987fb0e421e940b480c52561033e44c85ed125503161da8071065224aa061c67b0081014e1a881b72291010679b803f018a030c0948041005a0464251865b0caa127c7fd84e918fa292409a8033066a06e409b82a3031a38a406a8809024a17a40294041805a0314061813501de0104019803f08723bec0dc80f9026e48e420280cf024a063409e8d0718c2129c5e940c3807e0c4406140cf99c233ec0be8157019e040c588920916ad055e59a815717b105f65a5815717d9033e06784ed27224b8c59540cf819e2c0458f81a10bd22132067c0cf16ca055e2f491c8819f199419f914f0d5617a40c440c3819e055c79b802d018a29241d590f5091600cc01f83350186040c0c2817d003217cc10686290bad05f6581817d1ef60624811807c830b29241d581191fb219d463e812b0546263c84b862f25dd055e06780c5008200b401f8439018603e407b9239020604f40c28f7b0312318499b815302ad06265b281a117b1055e1dd8d8102ae37220c2d23901f200fc00c800d01da07ea09ece650e5204ac24f8ea300c5040e0c68125175e06845ab40cf818a00cc016803f020643d421c80cf031a38a406a81250bd2325a067c02d21ea10e409e8455019e121209ec13d1bb5040e0208d61018a00b401f8dd90206376c21380d5027b04f46eb83ed1bb904f66ed81191baa0fbc6ee4119874e2922081c02d0206375c5268fdf019f033c65b4103818a00b479b83cb196e3d0409580cf144d03560c6812517310316019802d007e1244247902f09aa040c062849f01aa0602062c02d092245ec817803f0082040c0c28153091e13540198335018a035409e849c81ab2eb41da83a707c639941e4804b001a338403e8dbb1f7e0352062c03f06221244817802d22f600fc020907f0206061408c81531fb23d0c01983350312389c23a80c50c6e0e9c24e8655134d0626016849122f640bc0a98d52830b02bc0c0810f27ae061418b8d528303127c4f184a0820740bc248907f008200cc016803f0e0e040c0c98189031e354c8388316820700b483f8033205e12448bd803f066a054c0819339027b19548514103a05e00cc83f803f0e0e06ec016849122f6054c020900d1aa604cc62640418a8600b401f813d087e108c7ee809b032201047e181030872030c65b41039492074c1d382a30299010609e81911fba03bc2a1802d007e01045248ca707560e9c15180d9031a040c09287a116222e64039c4e12391010601f813d01ee00cc211937f013e026c02080ef00e600b419a8439091a48e4202869b01221c1c0d9849d1126060401583e1075e073c0818018839f33841f29021075e0ae40818fbf1dc906ce32a832a832300cc01f8423013600b418b812d032210e491c88192671064601f8317025a108c7ee843f01de150c01683351492329c24583ab074e1eb432a865b116a127c2748c7d013e026c019802d007e0cd47d18147020613c400c9421160601f499387af00a6340c41288e925ce05f209ec073006600b483f902f092204548bd8fd9008a1c1c01583a701c748642dd40d5a90a0e6a061c45b024a2dd2019c1910065015e01985f3007e0cd418686bf00ae1874a3382350b163ef4720403380361afc0d2869b00ae14443788e71066a0c342ce8671005a00fc45c80c325ca1adc11f85fb00661244077809104fa40a419684a30572390c0718137027216cc53182b30c56513450688a3027a035410c882d19a20fbc665413d997232fc1f78cbc81ab0ffc20082db0ec20b32019c01b0d7e19c406186b70bf60cd497286f1005a22e411f81a50d36015c738830d0b3a00fc1da848b000e3a8c074920f1f6204cc06a832d206200cc8598223136a11ec0a488e9056604f41ff8d15080104f620b8773043220b44c286de8187006c2d980c3027a1242061c01b00ae0c3401f8fbd0d7e19c43788335005a22e40d2869b0a1e14447a1844f2022030c1598bb0834b0cd4016909f191504f601f801b0d7e19c43788e7104fa128c07180f9123204f42d9903c827b123434d833504d2249c8048321075e))))) (q (q (q (ReplayFast.packedGroup 6 0x1a40448125016e3c240598982826b022402b80df018a01a402b81351e1225aa09ac1e101110356062805701aa04d409ec05700d23c24062808912d602ce63880b2826b077c0f481eb00ae01a4784808910ee185c42b40c580d2031402b41298b52058a066c0570cba033206ac12500d2033e4588661019b19fc02b40c58b5202ce938816280d302244018069018a1d2c035806f08ee1394059888b06661fc457080cd04a502ce3f4874b00d601bc82c80b2818b200c3dc87e900ae031406a80cf02490356036806f1266257c48e8e450c960c7a067c0b10d9e1fa482c878b253622548bf844b1a55031640180b103be3bfc10f8057024a4ab445840b39a360312058c00d00ad01a602b867b019e02c406a828d0522015c02685f50d9e01a462591ef0b52071a034c5f50d9e444c14880b300d2355a059c4c3003901a62fa82b10666099c1808057009a1b3c889867b00d20c942638327029e054410d87c7068202cc0e483df1745035640185f50d9e444c26a8057009a077c3dc8eff00da01c495688a9243e1302058c0b10aa617d4367911300da01ac037808b01aa4c340948483098e3542094c0d5011617d436791130ba63aac2d489e902520c942638840825301b40358d551a66357206ac0570cf6022c2a985f50bae3fac6ab86110c1e0c9436783330c5a0e3c8a485d5062902c606a80570bea1b3c00780db0252013475d86e920ba4524058828f0b6a3aa48ad41298bea01c4035806f1af616a47b840dba61a451a06ac49b00ad033e51c805700d21b3c00780c7009a0d3c83d83330dd241741c7830700a5031e007929b14720d3c2fa907b056208bc9b785a703063a742da8c3f1a2e16a42bd8448818b015c06f8894816f14ac84d90588113015c04488d3001e235c09288cb0bd21b34270800d03be01bc90388e506c60ee433986b701b62372044c0b710f6015c0448803018a129c01688c6818b1a0c02b40b780ae00340ef88cb00da01c4035806f047a05ec95c86870d161a246188c3d11ca233446e84c708322984266408980ae00340ef88cb00d601bc3a58eff294e237404494c110f5022602b800d03be232c03492ad113e04bca4888d680af031405b80c7107203cc05b80c50252234c04480b7018a217402b887b001e033c2d788d702c603549a49184825302dc062885d018e20e402b887b011201b403584df02d21c6c38e870b0e9e033c06a88d70b6e104c46340cf816e031402b887b011217ac09440c7816e031442e80b7018a033c44f805710f60224035806f22da1d843a78134816f02dc02b8089018e222482a81a10e361c2c09e883501e63eac2dc887e827b015c05b885700ae02dc04486c7027a1c4443c413d80ae02dc063888920aa1c6c766808913a216cc44540c7816e015c044800f1116031c41a941110f216bc42b8163020727440f482030c49031e05b8057001e222c036806b033603cc0b0871b1d9a462c16840b780d601bc05b80c70206065c0d08869027a1c743a7800f1a3621aa09ec85b01121b24036806b09ce14fc274813d10ca41fc26d922c827b40bc0fa80ef11fa21da081c0c700da01ac081816702c2136c077902f10c9040e38d8ecd018e02dc42d8089255e16cc43540c783ca0a6c05b806b00de09343a687511d9a1c7c82a80c705a2317445640b7811216cc05b81eb019b079443540b7811204f42d7805703ee0224336806d00e201ac0378163016e35ac6b88d4d1b1e35a43928d750b0635bc2dc88fe816f015c0fb80cf018a01b4038806f010a055c0818dc31bd203341b08d8f296e379441880b719ed040e02b808522ea040a0abc5b90111040e035806f194e23fc370883d031a03cc68c40cf8fee0222063c2bb00d601bc14d81e502d9015e04480570112040c063817d12b1031e08180c7011203140368071019e234c49784db02ae1c6c38b876b0f6e12fc26084e90c86193c335803f094222b407e908282af040c06780c7011201b4035892f09b605a4077806900e2061425f84e9092219ac24e802d0852128473283a7241e055c6ab41858112040c06780c7125e136c8cc87bf0ff616cc4a485e9122d033e067833501121b24273820c819f022436480c7233201b4038806f019e1fbc3df8191001e061426d8d2f236e179448e417d8d9205f20c2c0c700e201bc49991b709c22442067c0890d92031c0c280cf032301b4038893b09b612fc274803f1035033e038806f019d0616044807100de1efc00780cf018e24ec4af84db0ff617a4492417d89ce0692081c4df018a031c044806900da01c403587f90206250c472905503421c6c38b871f1d9a1edc3bf84bf066a13a4335803f242e1284460920f0a5a3b74956837910aa03bc0ef82970922042c13583a702af0114033410389be031c8cc808900da01c4037815720aa1c7438b87ed0f6e41240be893b236e4764081893282fb031c03680712332055c82a87170f6e412426f871b1d9a1c8406391990d2601a448886310bd2077c49992ad025e22a20abc4df018e0224062806d00e2233482487bf0ff6232c2f481288297465c262925c827b16cc04441038b56058a063c33501121b1c22b4089818a238403680710112254c26f90550e2e1c843db813d127e1a2c0639049097e22644c384e902061b043388fed12fd04f606288e10112254c82a872109be) (ReplayFast.packedGroup 6 0x17b45ce81df09ba23ca058c5b5014f07dc006408d8cf60234053833523220afc1b186730b62363c9f240a7844a0062046c149044a02ca045c08b011a3022045c0a715a6022ca388bfe8117022c5d380ff0162022c5d382d10eca203433f865f0b5a300a058c0a7265e2b4a054c5e511e5029e045802d174d022e0458a73011a30243418803101a1f543c080a717fe02a459681e90f1614ac5698c07057e037c11a907516e6532c1c687128153029c5ff80a914e5029e0468c0901161a0c4018eff014e49b4046804d1811029e0468c09009a0234604808b03be029c4fa85a91806197c0799240814f0234604808b0d062cb440587cd014e2dcc0078bf722aa2f42053c307072102362d785b317fe29cc601808d02062cb2046c08d050a2b4a046c5b317fe29cc60181e7230a1f7439f9181165a088414d8ef716e5022e0458c09094e2fdc83f843901de0ed405381250a6600fc569408b811a29cc0458b2d0b662ffc054c25717a1022e4a2866d0616022a046c9f5095a12a46048bf7061a0234053c00f17fd023688f8b7314e60c3c01f827515a5022e3428697015102268b68a7e80e3003c7df4069a5ca044a009c1530026017a02cc9eb00da27f40348a0b00b2273c0388a030a960224507808b13e6029c50e84dd0bca1a2440990811ca61edc1118643209209e40a383391989022e03689fd00d2282c0388a0313d613743448059139e139423b936b135d022604584e523421024044408b80d2029c044c0690036034403880690036248c4d78a0b1406152c02c89cf0d9e01b44fe89eb09ba181c3ed8223076a0ccc689835524aa1244046848c80e301a4038801b00b2273c038847713e601a450589eb141e26e4045407180da27f44f584dd00d2282c34489af151e3b3402c89cf00e2088c83d89bf22da267a038c9eb00d2282c344808902f501b603889af00d201b405389eb14161a24150843880e3016446c89ce80db01a427a904680d301c44d789eb00da280c03489fd09ba01644e781e1043e283c4df8687260e2a3a036c06d011716a403e406d80d227f4080855300b2273c045806d141e02c415890a681631a1c4f584dd135e17b4082905b137d022e038808a80db15fc2f78059139e18342e8806d137d01c60808059139e0b5410f807d137e0c541b8406980b2273c10f800f0bde01644e786cf137e01a403e91fb08fa4dcc0b9810080db040418a80bb1b1e075c1094069937e27ac0078a030b62040412b814c80b30164058836f008101664f580b100e2282c03489f3081a003c4fe84d70d16179419a86930f020dbc22d81b900da0c6419c8dd9005a369475792ed0396016432840b180e2282c03489f30d160dbc4d785e727021a4c3c080b7001e02c205bc9af256a280a038c069270227ac4f9868b00e236dc16a8223135e17b434987530b52280c127899e80e317bc4f5806906de214403e80710bd217b450189af0aa6231409780ed0416040418c80bb137d01c603489eb13e606fc76687cf00e2040406a9263140501c60388a0f13d626bc08081e500d501c603489f327021a2c1dc8225137e26bc082899e80d301c45078069140607d44fe885113d6137405b8a0b0d1217943498721018a48ec15c86551dca03bc4da8098818b13944f581f513fa0ec40a380331a9e26ba05bc071141e01a450185f10aa621442728d4902b2139414393ec80d313944f585e900e2283c0fa89fd09ba0dbc2b28069205e10bc0778ca9115647fc072907501a102260f2899e80e31a1c1b789eb00e2003c4fe84dd011226bc2f686930f0202c622d8f57133d02264f58071001e27f426e86870522282c2f286930f02003c4fe9317007e26fa038c36f00e201044d74071940627ac34381eb0bd208dc272934e80df419c11a833906ee1cca036c9cf08b60dd2035c68711d901a65018a0b0bc627f44f584dd0d121a4c3b2854b0082248c1688c911f1d015e02b806d100619fc32f81630b5201c402b806d100601a433f86411e1201ac037896b05f221da037c07100ae01b4401806f0cfe197c0b1868301120704a3889490956129c4248c65029101c602b806d100601bc33f865f02c61a0c784808900e222740e088890956129c41a8c6510fd01c601f806f80da200c02b8ee900de01b440180cd118101be044805700da200c93881630cde156469f8db706424912036c7b91dfe1d2c036807100d601bc09481350162077c16882cb01de193c04c80b7018a094c0678910816f01b40388883016e221a09ac12900ae003477f874b03be34f4956905b114e031443c412981123bfc034805701aa0dbc06140d5918a077c16582b9052213ca067c69109810316035806f298102de26c84c081130224062808900ae0a0405b40c580ae01a41b7801928e200fc44a408980ae01a4062808913063c24401871912be003c82a894e818b022402b80c50fd62014784867f12d6197c09440c580ae01a41b78019011203140b1867700e201bc2d4891d0bca172c2a38862818b015c034807100de197c8ec867f12d6200c007871920aa2562044c08900ae01a41b780b386be0062044c0b302c6022440187e900ae01a41b7801900e201bc4af854d06c644542e640b380ae01a41b793790031022602b806906de006433f865f26f2058a034c05700d20314044813d019d022602b813501aa)) (q (ReplayFast.packedGroup 6 0x16d42d980c7001e312c0ba80af266e107c82d816282eb00bc2da8f910b5215ec0f8833511d602fc2d980c7001e06ec00183110032002409fc045196d02fe01780c70522406c512936d044a1844625809b14dd01860ac8afe808b01141fb402f807e16cc0638311005d011603e834d04060684580402f8bf2003c2d485b5017e018402294bd007200ba05fcd8f0dea08548c192bd27a901162da800f009a16cc2d48061008a00241a680bf006604fa05fc00900fa080c05f8b11163e11b4682413f809a003c2d985a9069a031c2fc8a37148e0fdc545914f09da271419a8743005d0116030804d0b66031c007804519ae52640c140618b5216cc026807d0b6a031c00788d1123e084c2aa8311027e00e40c2817d00c216d42d488d10426247c2aa85b3018e0c4409f8039001e01340c2817d00120d342fc8175030e18f412f9466830f1a5c3608639099633c42748a37148e31b454541758b6a16a44688213123e15542d980c7062204fc01c800f009a06140be8009001601f44e281750d8218e495e8cf104462a1c5328a8b0bfa0eda0c2c0390c763bec0c1ccf107ee32da0bec62d22860fea0bac5b3018e247c09f8657001617e431e82ab04be096400d8c1a827f17e4468800b0e6e18ec48f85550b52084c02685b3018e451c0ec40c7818e05f498081830b6604fc104936f062a04dc248413f82ea08d40ba8477009e0ce436785f9066e1a840be9301030a15d40ef818311a211a42d485b30446003c2da813f056242f42b283212396196432d819101a638c418a900909223ebc07783cb030e01ec0d2819327260f3c51b41a59516129c8d34193857648a43ad87651c761d9c406940905be3c244e24187830e19fc4018eff2452023c25381931642529c5a441939d862c5459381ab1651061e03e8193168e2d2c0c38b1e8327080c1c441919fbe3ebc8048315128d06160be93010306345c7ee8490830715ec8208d1682fb05f42bd8d170c56013c2d486cf0bf2072439581c682fb16cc0be8315030604e424841838306013c0ba85a9051e436423282350c4505f60c185f90d9e0ac402781750b5205f431585b5066e08247188325064226ec278939708ca07243288f590072345a0c1c5fb02ea16a46c785b30b6a013c2b2807b011e060c10480090672080c03e880f177d060e2d983150bf21b3c158804f02ea16a40be90bd03063e4c9cb8465046207247d79008830708d40ba417d851e499c4804175801e16d423b804f05621b3c19b85f91a76099c2d48c4b23de1c1c0e38feb09e628cc67540c7a17a031a027d0bd0b660d540274129a43a46ac229833f05761e043b286e506e60dd49568ec1017a05d40944173a29a434a0b6c1eb073903a615d8d20808f1b042fa8671008e13941499466808f056c0b0800f06be00642d9925b24364b5c02388bf1136041443a40478bea011c07481698782089a074c67106be16a42da8d3707ca03a440b904d1a8d03a62da8d370b520f941af8671092210f41e380e90216413401540478ce23a1c821804703fa12420b1c01903b105860ad8012808f011c3ae415b8c42154c1ed8321247505660ac815b001e19fc32f8f0902c205a40b18c2082d317bc0ad8ff309ce41fca2f82c905820a1a0b0c16902b2056c007867f0cbe191478485b1184230ac39c816082d3056c007803f08723f6c00641638cfe197c784947102c300fc575415b8d0619fc31f8f0902b200fc0ad804d03be05842538add17b6467c18d8a8e82c305640ad867f0cbe3c240b0815902b601340ef803f0cfe18fc78485ad059e2e6c8e1831b151e2ae20b0c5b5177d056e01f86830cfe197c784815b094e05842d88aeb28e230820b0c18d28e22ae20adcc1128e22b720acc35f0cfe196c01f81510019055e6c7828b1d8a165c2fb82b126de4c04641818320dd054674393671dae12420a7c8f30c7e192479c40138d8a19c4199931d1a260d5445088b90a22054c96e801280af015c7f1413d80ae0bfa09ac0570ea904be02b86f28253015c63d411380ae3302081c0572251040602b8f1881ff015c37d40ed80ae393a06fd45f0889013e063804e819f033c2a4830d0066489406f85eb129a1f743b280ed267e0aec1688af7145a0be40ad8c6681db16bc0199225019e037c2f5894d0fba1d9416582b905a203bc351808107ce15941dc82d90921037e06f86a3006603b4912856503ee02041f38e7106160f4466940ed8d460204738830b135212a42ce8ac881bf00cc50c80cf02062a4a068c6bf0cd20b72067c5af061a00cc5b68acd04ea29b2066c2f3222102de05b819d03362da205bc9c7034227b2054c30d07e5020e7db830d061d020604580810152052404180b6818b3f2c21986f8810716e42d881e10772258c04140b78116020405481490b7230145fe8a710162486c92740b397ea52d45b840a98b6a298c5d2408d81e6210a041c07d14e20c4405d8b2a810319ec0468081010623bc2d48ba10cbe02a4169927110021d9c0638b070576080c16f8339009d02a633d8aad05a607949348681160d020e04685b5010302cc0a48081024a19cc1ac83690ba231c405483370562020c2fb90e0815351c41758a19249e2b3a040c935001a020400681df0ada2f245fd9345015102ce0078149016311f427e853a811b023405880d902922ab45c7800f009a) (q (ReplayFast.packedGroup 6 0x1d84965807c8207040c06ec13d01ba0532081c10302b6022c2a985b5009a00bc0ef84a70e2a313c4018eff01aa416c0944103827a00640a8800306be022c8ce813d003205644018103159e20745e641038aca04f400c81591006137c47c810282a3036426f919d011604f400c815910061ebc0be816102a105f609e803f003105d619a9107065a0ae40a381af05950546567856717f504f609e821f02a105863488687251647d20a8c13d0cf20afc1a7929b0666399c9078305007e4cb20a4c5b100f904f609e8149029b04941388b24829304f41868b2b17fa052419b8bfd128229c40a6921b02a230140abc0430fe105464e88ecd0d12178c36d414d886e4afc6024149861a2cac15d894115a207ac0a48a71029a00bc3c1843922ba30120a4c30d15a22cac90d85eb14e205243518081029b095c5e7414999c2041209ec13d061a003c90d8b2b018e2b441bf804719c20414538413d810e022c00681df018e49a4094c00f0ada2c8c5498b150252129c2da802e825317b48da4103a40e179455d8003179103fe66d83d30bd62aea06ec67b001a010433c815081b3003401981f681431ddc3e280ff02060144116408f95f619ec1888a31011e0cd454b826d03ee37047848803101a3bfc3c082d102aa3d5a047c0190bde197457d8175011e2a5c11a8c9d065a0a5c21d408f847a029a046c3ef005d01ee03a807901423e8a037c7bd146d00be0a480dd005e13845ca402f80de00bc36484e701ba023c06c8183031a05b48318ab2805f03740a48183031a00bc2f48b94805f060c0c68129005e01bc06c86c70e2201ec0a681e909be0232094c0dd00de16bc5d5402f80de16bc06e8b0d027a2d4c0c1818d02fa2efc5d5802f00f504763d78693104a04a2017c2bb067e07a401741138afe0e9206ec183031a037439385e902ae03643c287d924c601ea06ec07b00de16cc0c680dd02ae036409e8eb71699037603d806f0b6606340ab80d90f2617a406e88e700ae0a1406c87930bd22c1206ec06f0b66055c0c680d900f6103c3c9405783d2198c0b0820305760cfc02b93b71fce048c089877880af0cfc15d86630a9232947738825104e20ac0f681e31dfe1ff43b587d70f02161476e80dd210a0dd41d1811d02e2015a0c2c6930eca1ebc41287690cc61524373921d1dba0cfc8428f651512044e06e86030c02047408941838b6601ba0beca6300dd055e0ab84d500de1b1c84b8b8a82af01ec03785b3031a46143ee87530f021354047806f2546138412a8b4c829316bc037408f8d3a1a6c037808f029201ec2f080d90f2505262b2869500de06c4714413d861a01ba047d221031901be037808f027a052414c80d90aca04940ac88030e821eba0a4c06f02ae003c09ece2900de023c0be814901b204f40ac8803156a1eba09ec06f011e036400c836f027a198455a8f4c82fb0524001818c8293023c03780d9024a056440281490db600fc2804149829201ba047c08f031a01bc092806f011e056440280d902fa1b6c01f840e82fb01bc0abc18d0293528c169408f94721594037815b06f6023a09ec08f010e2bca037c18300de4a6c0a3834f02fa2e941c8920f060e0534079813d175e067425e84e909da00c45e2413d830601bc83d8223043e2f0403d929b069e0afc483800f201e055c0c6947903d227dc3e9406f82fa2e9406c806f001e063409e8ab70bd607ac26d869310861d9407782cb0c9a2044882413d9e6e01be0c18b57057e05f45d2890301b22ebc26b81a1030a000c0a4818d178a13b40378bc10bc6076c6cc86930ff6204c777814706861e043df935120920de4206813c80df17dc16a806f0cc601f20c2cab716ae036403d81e511ee2e620c1c18716220aec0c18185031a241c03d81e9284a010c6968bc0830f2c440c18335030a05245e2817d174a2d5c03d83d509da22d45d74183830a063455b85eb162205f45d280d9173213640c14185962205f45d280d9001e2ebc26b8003156e01ec08285ed1731060e08282d282fb05f455b80d90306003c5d784df030a2c4415d8b990bda25a20c2c17d156e01ec0f2818516ae05f455b80d920f6440c5cc418582fa2adc0c1835f00f607945e2806b1731060e0be8ab701b20634272936b09c22e620bec00308ee01020bac2c52271058e2a4854d18450586347868d05cd0316062813f8066004a062c0c50cde1b1430d85df1b0a219c1ad813e818b05840ad80c50b7505863348904827f30e405c4087827e031c043413f82c2021e04380bf86aa3fe43068012810f4c7428888a10ce20034043879f0cf60e349ec405f946e003c53c805f1516000c023405fa5c631b407784ed205e29c2017c1a10ebd0076835923b0646400a001c033005e15d482d85a9005e15ec0f8833511d602fc2d980c70b6a003c1888019001201140018f2900723e447ac81631bb64dfc6ea88ff03960fa46eb40038b6600bc05f80c7003216a42bd81f1066a23ac1888009001e011400185f9027e0c0402f836d032a0074269413f93f632da02fc5b3062216d42d4800f00be3bec0b188ff0ca2072a02fc5b3003216a41888009001e04fa001c5a9005e15ec0f8833511d602fc2d980c703e616d40078175013a026c04f841f00060c4400c836d0012017c022825b02c63ca47548cb682eb16a4017857b03e20cd447580bf0aea) (ReplayFast.packedGroup 6 0xfc05e8b3d104a19948d587f30d4e2e0c19c85fb1776308c973807d26de4c0433a82c70079030625487c2817b0cd44b38be10082529c0ab8c22816f041453f406b80d629fa059ca7f09c64cf4035cae312ae01ac5f040018002110c43840af999a0fac669409980423c8c04c8c5510b102ae21280ab1bfa0fac70040ab87da0fbc6fd40a1840e101c0174099881620b436f897b07d60f5a048c1eb070d023e42191c904d901a600a80170ac500f619b81ad034e3ae40344019811617d4017808f0b5200642a9804d1e1a15ec4e6803d223a3d6c91c8482807b15ec78685530bea02642418f5b007a081c315859320e50066045800f011e0064026857b1e1a02447c886cf005e0284374905d0156263c10340a1811617d400c808f0b52013405090431e1a02cc199920f02a6063c0578c1307ca2082059c0190116023c02685f5066615ec2ba8fd7223a1242055c5a90bea06a48a1863c81230064367808b011e011c2d485f5012e027404d82b5272e18f4069804d1e1a410c2bd905d0142024465884908123195404840a189ca358a048c01902a645648a4408f8006022e0928036810f1b3440d403781b200da041d05f1fa100de138802f01062cfc54b8687006e2cbc38a8803103a2c6201bd07f006e1b3491b8ef30122023a041c0c3006f10c4092802f006e00340ef8083094e49a45974083801a077c04381250106313c59f4083801a077c0928ef510063bfc9568b2f163211b423b8ec300ad00de21b8125010e309400681df24d22cec950803711e5010e0219424810317a43438f8f079a365a036c5eb21e5015e02b806d0b3a022a036c057001e020c0598bfd00da504405085af17f2199c535820305761b340558081067e048c273877902ba1cea059c057015602040368083016629c4a0880cf145a16bc04581f914da4aa40c240b38102020c05980b700fa0b9c05e8b2a816f02dc05ec0b301062504040806d00ae0754670894b0f2502de05981e901062cac0408057016e409c9ba808a816f020c4a540b38156020403680572822033c2d7808b0d0e02cc593916b023902ce067808b0d0e015c036941101020b9c8f2879281570204036808300ae04f45b8941115ee003c2d78b6b16da0b9c51f4081810203fc04085b301060dfa040c0570d9a015c2f084e720c501b6040808300ae057c036408380ae020c0928159100600340ef8eff0faa34a416580ef0c9a10ac882408380ae003c02b84e700ae00348e681df029e4cf407f408180ae020c0178081001a077c065814d25aa0562050c5b316490206041802f0b72015c040800f17f902065e7894b0106020409e8b7101e6066c75e8b2b0d0e365c2f48721053a02dc0b2833901562b42041c0571e6e020c05080b317fa04f45b88ad104ea29c205bc94b25be2f3a059c00f00ad028602b8515051212b405080b3033619f440586e315f102ce02b813d001e2daa050c4ad00ae03cc273813d024a0564401880b0f161b8c093819b267a2a8a041c05709ce1b2408d80b30142020a059d07f00ad028606f848c80af02f404586870166028402b85b3016e27b44f784df02da0a144d440b780ae04f405b80b3014203542d980f301822fbc53482bf03d20b443b18eff0e3e1dec1ba8f5706722b2489f856d028e38ba060c0b30142015c09e80b701aa02f404580f30182037401780ed09be1a1c0b68a190bee0cd408181df0346365c52d41038ee217a452d40ed81e607a49a1841281bb16e405940c181e61a1c2d982bf01823eac2dc802e8183137c07987090dc61c64a49877f04ba47fc3658375028e47dc56540bd8166028402b80d50d8e16cc35180cf01022fbc4f784a901e6104c38787d11ee64972050c057027a1d24059405781aa02cc2d9805717de06843fb8b250142022c971931701de1df43b5866b0b7216bc84280fd0879028615d85b30cd229ac2d78bf90cce080c3bc83390e1a34fc2fd8bfb1e3e1f84a538bc880af02cc36387110166033c045868701821d9402b833b0d25015e0608eff0ef61d6c3b38e3b0166033c045868701aa178c2f585e9162a0aec19f8665235648748428ec106ea0dcca1a845302fe09fc05e80a101da015c30240c1818217a458a85e913a2296a060c0b301aa037406084df13a229a206ec0cf01161a1c34986db0f021f3c06e8b23030a047206ec0cf01164c5c51685af24c62c9a06ac13d016616cc5b580cf01161a1c5b48a3f07662d6a059c13d01662da45b880dd02062dac0a6947101a9040e09e85530b6a013401781df094e313c82d8af681bb04f400c8b6f02b2200c47c80d5807e2a8a059c0b317ea035409e801917e6056440194a7178d03560598bf5051219fc0598bf501ba154c02681df10063bfc956905b164502ce059812902b6154c0818161034205441ba877b1dfe03541bf41518aa6056c09e815082c3338409e8d9902a3416c95d41298166040c90d813d25ae30140018ad10bce0542059c103027a04a496b8bfd180a178c6cc921b016609cc14b9093027a178c6cc833929261f2434987650e42152c0d0893d047a05d411190a9236e058404592bb06861a940ed8529028e25bc6a080f51d050586351876f010201f44908bce8253040c5fe812915a204f402041298206486c09e85eb025205469e280b2825307ac2f585ef027a192467082cb06ae)))) (q (q (ReplayFast.packedGroup 6 0x402418a4031818e00b49ce8fdf01c5006e104936f08ee00b485e82b1018e509418a85bb035a00f485c861526024e74a3d40138026000c009801b0081004e00d80c1012a031401880bd034203b400980f12926010a018c4e10036030400980f1001e00346cb87530db200c2021c77b1eae00c2006c00d008501be006806e808b0034022405f801a017a02cc00d00b104fe006818880bb003402e413d801a071209ac00d08b504be0068a5e80fb003403e4129801a2882093c00d275d049600686bc824700343ca411d801a4a02082c00d1295040e0068ee08203003490240ff801a3ff207bc00d200d03d6006945281e3003499340ed801a496a06fc00d243503760068b0281b3003449640d5801a2552067c00d163d032e0068ac4818b00345f440c3801a2d92060c00d171102f60068c18816f003453c40b3801a2a2a058c00d15b5029e0068aa8812b0034576408b801a2bc2039c00d113501c60068b3480db00345f6406b801a2d2a030c00d1539013e0068a64809b00345114037801a291a00dc01b00c2003401b8c1918ba01c201bc00d009e004c99380370036252c3fd87cd00d630bc332805709da2e442fd804d02aa1694294404d801a0132035c00d006e252c02782bb00264c9c036806b1dc90186006806080e30034038804d806e252c02782bb00260132036c0ef20fe00340358013264e00dc00d894b01e603c407a8c2f009e015c11e897d1832478403686650d26204c3fd87210f6e1f340b38279209214a41a383451d0501b600682bb002630bc3328057264e25f460c91e10332067ca49869304f2204c5c887690eca0d143db92ad0fc64124243844d025e04040e182e280d7003400d8061818e3efa027c00d00362d1c1a78853001a2d1c0098c2f006e015c94d81470ab601640278c1900e203cc4a588ab02c9013e0798a34809b4c9c772403788ee006e006801b1832003c006803103ee010c57681e5003630645f4807f006e00bc45784e708de10bc9ec8d6c806f003412b83bb168e4b4c6934031801a2a1a00dc00d15da006c83d8223150e0034009932703ca05ec5f4401b801a2d1c543800d0a2a3b8c0098aed264e496c0824013801a006c5c48013001a009c00d804f1711009e0068a870086009c006801b17120d543b780c500fa4dbc1738681168d009e0068fbe803700340138c190342006c1b1876f00fa00c4576835f0086319c54340318ce60d8c01880930ede1b0415f8335227e000c1cf814b12ba054a013d00f003700345a3859d1dc6006c0068aed008e003415d80431ffa01b40f592af0c8e4b5c3b087d9037a15ba00cc029004e0e0a006c037001a077c035804d02b601844018eff05960ae42a985b5221a0062035c0730b5201aa039c2bf13820136026808b006d013615f8037000605644018eff009a077c16880ef221a410c3298557012a205434f89a2806f029c039803f005a00da045c5b5003101ce092803f00e502264ad805680e71594053406b8b62022a021c06b00e6010a035c06b170601cc613868700ae022402c84db0162303c05e9007005a00fc0178b3d02e60302058c08900b203cc02b84db00e6309c34380c30166472405840b3811201640358b8315c62f840598b3d21a61d843a780b7052e255c4f840b7811201640798ae300d62e0c1998be100fe015c26d80b3167a434c3b1871f02d6065c368896707260d2c1a8881b187650fa059c33305ae087c94d82bf069e19e4996829e8113015c05984db011201ac5c1855b167a0aec0398c270d0e01c462e8ee4811301cc04440b380e60224035841d170501ae059807300d6309a059c07301660dbc6138f3722423dec8a780b1807e2cf2039c0730b3a3dec5f08c0f09ba2e0c05b8c230d1200cc6478ae320ae02c4648818a816f01cc2ce8c0f170600cc1ed8c5b200e0ce402b868b1b3102c606582af20d101ce03985d1051901ce611904f00e6228402b40738b6201f42de8fbf016216f425890570962308c0398c270ce2058c947868b0d821e143d787ed0ef617142fd813f0d6e2e0c7bd8f6280e74484789404380e63b2c60780b31706309c3438967016e016405e900700863efa05ec0f3239222ac59e8cfd09dd02de2728be100e63b2c0598b83184e1a1c817945901de03dc05e8c231f7e529c3c288250fda02da05ec3330fe102de199868712ce47247728b3d0572087c17280b680e702cc5c18333184e1a1c4b380bd1936033c4ba8307167a01cc5f040cf984e02cc5c18c9b017a138c34391d3239210bc9b040b784f601f2059cc2701661a1c60780cf067e2cf41b78f7b007e2b8c5f0881d0ef602da067c68706de303c6cc8041200d032e34886cb23fe1c6c38f8ecd0efe0b4412283788187280c07986910bc2139c3578b8303364cf457186cb02d61c6c38f86a8817b138c99e9006816f3d5c53f4089a51e309c8908c0f00ae02dc017802d15c6030c04480bc818719949298c6516790226016900704f22e4419c802d15c61a1c80387850f462f8440e8825046e3b3463489610b62022424784910d3e0ed41df90f1048e3df459e8223235645b41a3813504a102260168ae312ce401482d8089167902f6613868717c2303c40e88252242308c9738148816f02f46078be108da401c613928f22421a1c7778f7b15c6156c59e9007016d02f6613912112ce) (q (ReplayFast.packedGroup 6 0xafc32c8331022e0bb4a23832a80a33d8445b402980921a5c02b8711002a00a4520805080a71a5c011c55b20f6087c01180530475015e01f8129009200fc07b800d004e1a2c26a877080a316e431b4049891e014424680490dde1c44a3483f506d50146247905b00a210e40248e7b195e51a2028c03f000a003424780ef0002014424683b50092319403e80910116032c08e808080a3000401f800520b6151c006848f01de0144045868700ae42ec24780ef007e416c2a3805100e621140248057024a19e4041800d0bc2358c0dc811d1b99015e01f800d00f2032a028c00d0bd61482027c06b05ce02ca026c02b047222042ee84611095012e030807f019d011e02c81b9062e074a022c04f23620132020c0cb00da1a1c0b640378b6600da017c3ed005d00e62588512806b12c4210403389a2015a013c4e500ad008e10f82ac803f1b240d8401d8006036a00cc675054900268e480ce800b037426a8105218e41fca2f843909ea035c00c86bb010d000600080050066009c02385ba800f030c2d98b5e800b00d40198065004e16742da85b901ee07dc03e80dd001a04a41888549188a4922000c001004e1b0433485b90a1600748b84001800200242d9805f0672019401a8033004e1674002800716722b7c0748b7e800f16740138033001216cc000800500be0ce401a81e9000e09d456b8a990342468a003c03300ca002401a859d004e16cc00080050b7200bc57e825716c1001602b868b067a287c0b68a7c800300242dc80270cd2017c1b386c100021acc002800701a21a14a178f7f092100160048669006a01941f986c10d0a017c00086b309d6002402f860d0c5616e401780330b6607dc19c80570d1601942ce841715c201a2000c0090b7200bc01985b303ee009c334805f00ca1b0400080210022007c0118097056e44dc03186851e860262000c6c1001219a435a84e90b7200bc2d9803500be0d9c19c803300ca009c2ce800522ca09b44f3824109be0dd43bf87cd0a4e14a425483ed08d20fbc238846b0d0a0fcc01c804122f6054c02288e9010a04e40004045801219a401a806507e61b04342805f06ca00cc76a8137008901066ef813b014100e619c83750efa1dac3338fa701a20ae4191822905c21de46dc82051ed1001636080090cd21ad42dc802f006616cc0fb8027006a25b402f836506ce019401c8fa711fe118c002849701a202d434283f306460c8408d80410096021409d81391abd012e4518ccf193e321c13b8cd5089a3da2020c63b1f0a034c0648cc300a2090c0bb8ccf1996314449b8cd5198e113481b40398d82002433486b50b7200bc01985b303ee009c01a896d00be0d9403288d5061e00e4020802f0d82105c8198139008b45e431e404180be0d9c00485b3006607dc2dc8365005e1b0433486b5007245ec0a9845901a6032486e848b1abd00e601c8f85015500e60578cca801300d402f836500ca00cc013859d0d8201f402086b30126012c2fa815b01b616d403791d70422004c02e802f001200e40228de71e1a28149dd8cb718721942025c0270b76017c02086b3004e01f401a806500663284094831103ee012c1fe8cc88127017c02086b3004e01f403280350066024c04a83f51942012a04ac05f0082009c35985bb0127009c03e8065006a1b042da806f0af632847d3803911a901063608fc90c1a004c2ce80df0066011c0204079877600ba02fc6c120a60f6c338805f006600d49b889730d3e015c34580270b3a01e415c90dd008e01f400980df001a03fc925854f0db604f41da8ecd1df243aa03cc6c10d6e40c432c405f8066009c0c783db0ce2011c02f406f80ca00d42d9831080cb00cc05f403580ca0d7c01385bb0d820afc037862b00ca0ee4019835f004e1674068803480df1b041b1912e80d345946cc89e680cb0ee4019835f004e167436085b900fa004c006812900ca44bc8c3924b0672040c080828302450196019835f0b7204a400683b9002619cc01386c10bf61f4c111836324ba4bec049906b00bd0106020800c806b00bc33985bb061a1a1418581b9006a01940349308806b07dc4748035082d00761f288ff075e007202fc15301d63b42020c129249500f609b8131087900e6001802700fa0c44018803780be00da018c1e501760182013c76f06aa16a401385af0079009e2ce803112263f2c2d780f5001a492c01340318b6201e42d781f7008204a46f586131bf2003407b876f067244442bf859d0d821a8c03780391ada025405c863d1bea009c34d8447024e182429587770fba1cfc10e8c53092a00e46b68c451b9605bc0b88dc11b62039c06e8031235a109c6f94095931e3e12037c5af025203dc0fb80410ede184c2ce8c450cde01bc67885910b360bd2037c04f016e13741b1806e80f316bc3b78363062101062d886130d82525469b80790b5216bc006859d01be1dbc02b868b005e0a5c19c80cd18822f0c07b81291d1a0eec0204079805e1674008802300f2025c0528fcb090a405402b85af0b52035400980d9001a0f242368746809707dc094831111a9010e236802e80833954061403d8006006e00d8040806304fc7b280c2803700fc19b88b508ee00b415880c70d9e17dc00d80310c7a16ec2ca9173243100c619b90bd0562031c36785f7006203240698d17023e12040bc84350096) (ReplayFast.packedGroup 5 0x3c0048017002a001c00880590016442c18a8003008e074c87c86cf110a3a74754937319e204ba005c0170919002607080170022002c07c848d07820024a4f81ef00550026008800b01f2038400b8007002600242ab85c900ea007a004c0170022002c24683c1021e03e4070800900ea3cac24c801d196900260038013002e0044005848d078203e4095800501c203bc00f8021058a4134033923b248e126487c80ed00fa022401a8023004a1a240044025881a01fc62f4023800e022c4dc80ca803f1a2424683c1000e47a476c807701b200cc20682a100e617e419a8926801703849eb8fc51f8602b452080fb078e002c7cc86570afa042434e89728033049c02240178d361a7c2458019002e247c11386570aae00445a088072011006600a912509161a6c2be8017804e1a7c00187f5004a0b1475f81cd1826511a00ac5b50b62001c000807d002200b407b800d0252001402786871d1a324404740078b72001c00a848f004e124483f866b0b5e10f4000810f002e3f3401c9216802f16cc00383a1002a16bc335843d021e123c013849122f6511c099803d013e04546264015802a001e008866b015216e42d9801f002e0cd400080f90b7203bc2d9866b061a00442fb90dd0b5e1b1c85f8145004e122c449812d0272513480484a10946249c81083df075a08d415c80391f26026c99b84230c7a0a5c02d8019000e2c648f38bd28033006452e8e4717ad006616687611e92006451e8a6725c628aa00cc1e90441005e86e801701de16cc00884d5004e1a2c20a808e802f057c008830d0b6603bc00080230032005a011c9e722ca0994971945480330004335830d1e3a4f6c86e90bf004e04b401c84a0802f005c09c90be802f16cc0fb866b0022005c668826f000216e43358cf1025a12842518463003212340139337007100662dc85b30231005e2d981f70b7219ac00b8cf1105a04b404684a30232332a00bc0f90b7219ac0089419225a3c1c0518d4700320f847498df1005e341a00ac30d00220c3c1d04011805216cc0088015002e01d494d4017849600a200ac0290bea00fc33c8029002a1d7421c80110afa155c0298d6300210056a2f8015002200fc3678022802300a402480150022005c1e3945f2012014401d813503720c6465b4051805201241e38011002a005c804945f00ad0126024805901e60124028907f037204d47c34057826a06e402c80f31f0d0146014867900a2039485a805100920922028c0fb009319e402480290222449443140498b6a00a6014805700921a5c38886790b5e017498482bf00a2158a02ec0490d2e015c33c85b90b5e1d647db80270d3e))) (q (ReplayFast.packedGroup 3 0x7fa00cc68b003201c4067804323610066345801900fa080c0f2862522d9007624780270216043c0988133288e313200bc009001e123c013868b0d3e1a5c0018015000e002c87c857b076a16a403e800120fe00440a080fd0032005c00e808b00c213b41ea8113014d007622081e5009635b200bc071088202c2007c00b002a001c004801100b2501418a805480171244004c009002e15ec2464009802e005400380110012000400785f50b5205a403e800b091a4ffc001801d006e0c4400f81811d3601ec6a38021013a085408680310c462352010d4bb1ea6050a00fc09f0a06048200ec5f5002e358a005c5f50b52) (q (ReplayFast.packedGroup 2 0x2c008800b001e001c001800d000a00241de401180f20102007c007000604a2005c003000e006a004c003000e006c07b400380220054004907f0bea16a4007848f002e009c0018007001643e42b983c1078e0ed403e8001062200749ff8655219e006404580cb1372004c4e6804d093e041c942803908ce) (ReplayFast.packedGroup 0 0x70006003400a8001000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35188 : (runProg 6 (evenMask 217) (s35188,get4 s35188 0) p35188).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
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
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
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
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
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
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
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
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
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
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 12] [60] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 20] [60] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 46] [60] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 54] [60] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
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
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  intro h4 h14 h26 h28 h30 h64 h78 h84 h90 h93 h102 h106 h107 h108 h116 h120
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u42 := (R u106 Z2136 106)
  have u43 := (R u107 Z2189 107)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u105 := (R u121 (R u107 (R u106 Z2112 106) 107) 121)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s35188 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z3858,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z917,Z4890,Z917,Z917⟩,⟨Z1857,Z5830,Z1857,Z1857⟩,⟨Z2842,Z7547,Z2842,Z2842⟩⟩,⟨⟨Z270,(R Z4209 u102 102),Z270,Z270⟩,⟨(R u7 Z1149 7),(R Z5182 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u120 Z2075 120),(R Z6747 u4 4),(R u120 Z2075 120),(R u120 Z2075 120)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨(R Z515 u43 43),Z4498,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1391,Z5441,Z1391,Z1391⟩,⟨Z2435,(R (R Z6840 u4 4) u28 28),Z2435,Z2435⟩,Z3425⟩,⟨⟨(R u7 Z725 7),Z4716,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1640,Z5639,Z1640,Z1640⟩,⟨Z2630,(R Z6993 u28 28),Z2630,Z2630⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3880,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R (R Z996 u4 4) u28 28) u52 52),(R Z5069 u84 84),(R (R (R Z996 u4 4) u28 28) u52 52),(R (R (R Z996 u4 4) u28 28) u52 52)⟩,⟨(R Z1922 u102 102),Z5856,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2869,(R (R Z7693 u28 28) u108 108),Z2869,Z2869⟩⟩,⟨⟨(R u71 Z324 71),Z4322,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1199,(R Z5236 u102 102),Z1199,Z1199⟩,⟨(R (R u107 (R Z2238 u105 105) 107) u108 108),(R Z6766 u4 4),(R (R u107 (R Z2238 u105 105) 107) u108 108),(R (R u107 (R Z2238 u105 105) 107) u108 108)⟩,(R u126 (R (R Z3210 u122 122) u125 125) 126)⟩,⟨⟨Z553,(R Z4534 u102 102),Z553,Z553⟩,⟨(R u93 Z1484 93),(R Z5463 u102 102),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2467,(R (R Z6874 u4 4) u108 108),Z2467,Z2467⟩,Z3458⟩,⟨⟨(R u14 Z774 14),(R Z4767 u84 84),(R u14 Z774 14),(R u14 Z774 14)⟩,⟨(R u1 Z1672 1),Z5682,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2656,(R Z7078 u108 108),Z2656,Z2656⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4006 u102 102),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1079,(R Z5120 u84 84),Z1079,Z1079⟩,⟨(R u7 Z1981 7),Z6099,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u57 Z2939 57)⟩,⟨⟨(R u7 Z344 7),Z4367,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 Z1276 121),(R Z5263 u102 102),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2320,(R Z6792 u4 4),Z2320,Z2320⟩,(R u126 (R u120 Z3292 120) 126)⟩,⟨⟨(R Z596 u108 108),Z4644,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1562,Z5499,Z1562,Z1562⟩,⟨Z2504,Z6895,Z2504,Z2504⟩,Z3519⟩,⟨⟨Z811,Z4812,Z811,Z811⟩,⟨(R u106 Z1746 106),Z5703,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2725,(R Z7310 u28 28),Z2725,Z2725⟩,Z3741⟩⟩,⟨⟨⟨Z189,(R Z4144 u84 84),Z189,Z189⟩,⟨Z1123,(R (R Z5143 u84 84) u102 102),Z1123,Z1123⟩,⟨(R u71 Z2019 71),(R Z6726 u4 4),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u65 Z415 65),Z4463,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1364 u28 28),Z5299,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u62 (R u14 Z2368 14) 62),(R Z6813 u4 4),(R u62 (R u14 Z2368 14) 62),(R u62 (R u14 Z2368 14) 62)⟩,Z3333⟩,⟨⟨(R (R u14 Z673 14) u30 30),Z4685,(R (R u14 Z673 14) u30 30),(R (R u14 Z673 14) u30 30)⟩,⟨(R u93 Z1591 93),(R Z5603 u102 102),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u121 Z2551 121),(R Z6936 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3568⟩,⟨⟨(R u26 Z866 26),Z4848,(R u26 Z866 26),(R u26 Z866 26)⟩,⟨(R u107 Z1805 107),(R Z5741 u102 102),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2772,Z7490,Z2772,Z2772⟩,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3862,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z940,Z4897,Z940,Z940⟩,⟨Z1871,Z5837,Z1871,Z1871⟩,⟨(R Z2850 u56 56),(R Z7578 u28 28),(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),Z4227,(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨(R u71 Z1165 71),(R Z5189 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2105 u42 42) u43 43),(R Z6751 u4 4),(R (R Z2105 u42 42) u43 43),(R (R Z2105 u42 42) u43 43)⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨Z522,Z4509,Z522,Z522⟩,⟨Z1427,Z5447,Z1427,Z1427⟩,⟨(R u107 Z2440 107),(R (R Z6845 u4 4) u28 28),(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3433⟩,⟨⟨(R u71 Z740 71),Z4732,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1649,Z5648,Z1649,Z1649⟩,⟨(R Z2637 u52 52),(R (R Z6997 u28 28) u108 108),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3885,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1046,(R Z5090 u84 84),Z1046,Z1046⟩,⟨Z1931,Z5864,Z1931,Z1931⟩,⟨(R u120 (R u116 Z2909 116) 120),(R Z7754 u28 28),(R u120 (R u116 Z2909 116) 120),(R u120 (R u116 Z2909 116) 120)⟩⟩,⟨⟨(R u71 Z328 71),Z4339,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1210,Z5245,Z1210,Z1210⟩,⟨Z2260,(R Z6773 u4 4),Z2260,Z2260⟩,(R Z3233 u64 64)⟩,⟨⟨Z573,(R Z4546 u102 102),Z573,Z573⟩,⟨(R (R u93 Z1495 93) u125 125),Z5484,(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨(R Z2478 u64 64),(R Z6882 u4 4),(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3489⟩,⟨⟨Z791,Z4776,Z791,Z791⟩,⟨(R u65 Z1692 65),Z5687,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u120 (R u116 Z2693 116) 120),Z7158,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4027,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1092,(R Z5126 u84 84),Z1092,Z1092⟩,⟨(R u7 Z1990 7),(R Z6713 u4 4),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u57 Z2944 57)⟩,⟨⟨(R u71 Z364 71),(R Z4426 u102 102),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u26 Z1296 26),Z5285,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2336,(R (R Z6796 u4 4) u28 28),Z2336,Z2336⟩,(R u126 Z3302 126)⟩,⟨⟨(R u14 Z603 14),Z4651,(R u14 Z603 14),(R u14 Z603 14)⟩,⟨(R Z1574 u29 29),Z5505,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R u57 Z2509 57),Z6900,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3527⟩,⟨⟨(R u1 Z823 1),Z4831,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1761 u102 102),(R Z5726 u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2743,(R Z7354 u28 28),Z2743,Z2743⟩,Z3759⟩⟩,⟨⟨⟨Z194,(R Z4163 u84 84),Z194,Z194⟩,⟨Z1127,(R Z5165 u84 84),Z1127,Z1127⟩,⟨Z2030,(R Z6732 u4 4),Z2030,Z2030⟩,(R u121 Z3045 121)⟩,⟨⟨(R u65 Z427 65),(R Z4470 u102 102),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1370,Z5305,Z1370,Z1370⟩,⟨Z2401,(R Z6818 u4 4),Z2401,Z2401⟩,Z3372⟩,⟨⟨(R (R u14 Z677 14) u30 30),Z4690,(R (R u14 Z677 14) u30 30),(R (R u14 Z677 14) u30 30)⟩,⟨Z1597,Z5625,Z1597,Z1597⟩,⟨(R (R Z2581 u52 52) u58 58),Z6946,(R (R Z2581 u52 52) u58 58),(R (R Z2581 u52 52) u58 58)⟩,Z3574⟩,⟨⟨(R u26 Z879 26),(R Z4855 u102 102),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨Z1819,(R Z5748 u102 102),Z1819,Z1819⟩,⟨(R u62 Z2789 62),Z7506,(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3868,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z966 u84 84),(R Z5058 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1893,Z5842,Z1893,Z1893⟩,⟨(R u120 Z2855 120),(R Z7591 u28 28),(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨(R u7 Z314 7),Z4235,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1172 71),(R Z5211 u102 102),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R (R u106 (R Z2186 u105 105) 106) u108 108) u122 122),(R Z6757 u4 4),(R (R (R u106 (R Z2186 u105 105) 106) u108 108) u122 122),(R (R (R u106 (R Z2186 u105 105) 106) u108 108) u122 122)⟩,(R u62 Z3191 62)⟩,⟨⟨(R u107 Z529 107),(R Z4523 u102 102),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5452,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u107 Z2446 107),(R Z6856 u4 4),(R u107 Z2446 107),(R u107 Z2446 107)⟩,Z3443⟩,⟨⟨(R u71 Z748 71),(R Z4756 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1655,(R Z5656 u102 102),Z1655,Z1655⟩,⟨(R u116 Z2643 116),(R Z7058 u28 28),(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3647⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3979 u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u93 Z1054 93),(R Z5096 u84 84),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z1940,Z6039,Z1940,Z1940⟩,⟨(R u120 Z2913 120),Z7803,(R u120 Z2913 120),(R u120 Z2913 120)⟩⟩,⟨⟨(R u71 Z332 71),Z4347,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u120 Z1223 120),Z5252,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2295,(R Z6779 u4 4),Z2295,Z2295⟩,Z3255⟩,⟨⟨Z578,Z4624,Z578,Z578⟩,⟨(R (R u93 Z1499 93) u125 125),Z5489,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2484,Z6887,Z2484,Z2484⟩,Z3500⟩,⟨⟨Z803,Z4801,Z803,Z803⟩,⟨(R u65 Z1704 65),Z5692,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u120 (R u116 Z2698 116) 120),(R Z7205 u28 28),(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,Z3725⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4044,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1100 u30 30),(R Z5132 u84 84),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u7 Z1996 7),(R Z6717 u4 4),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R (R u57 Z2948 57) u58 58)⟩,⟨⟨(R u71 Z368 71),Z4442,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z5290,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R (R Z2346 u105 105) u125 125),(R Z6801 u4 4),(R (R Z2346 u105 105) u125 125),(R (R Z2346 u105 105) u125 125)⟩,(R u126 Z3306 126)⟩,⟨⟨(R u93 Z644 93),Z4666,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u93 Z1581 93),Z5592,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u121 Z2535 121),Z6920,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3533⟩,⟨⟨(R u65 Z847 65),Z4837,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1787 u43 43),(R Z5731 u102 102),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2758,(R Z7434 u28 28),Z2758,Z2758⟩,Z3764⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4182 u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1135 7),(R Z5170 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2048,(R Z6737 u4 4),Z2048,Z2048⟩,(R u121 (R u107 Z3056 107) 121)⟩,⟨⟨(R u26 (R u14 Z446 14) 26),Z4485,(R u26 (R u14 Z446 14) 26),(R u26 (R u14 Z446 14) 26)⟩,⟨Z1375,Z5312,Z1375,Z1375⟩,⟨(R Z2423 u43 43),(R (R Z6829 u4 4) u28 28),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3382⟩,⟨⟨(R u7 Z710 7),Z4701,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1614,Z5630,Z1614,Z1614⟩,⟨(R (R Z2586 u52 52) u58 58),Z6953,(R (R Z2586 u52 52) u58 58),(R (R Z2586 u52 52) u58 58)⟩,Z3609⟩,⟨⟨Z897,Z4879,Z897,Z897⟩,⟨(R (R Z1844 u4 4) u52 52),Z5818,(R (R Z1844 u4 4) u52 52),(R (R Z1844 u4 4) u52 52)⟩,⟨(R u126 Z2803 126),(R Z7524 u28 28),(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3876,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z971,(R Z5065 u84 84),Z971,Z971⟩,⟨Z1914,Z5848,Z1914,Z1914⟩,⟨(R u120 Z2860 120),(R Z7596 u28 28),(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R u71 Z319 71),Z4247,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1184,Z5217,Z1184,Z1184⟩,⟨(R u107 Z2234 107),(R Z6761 u4 4),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u126 Z3203 126)⟩,⟨⟨Z540,(R Z4528 u102 102),Z540,Z540⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z5458 u102 102),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨Z2458,(R Z6864 u4 4),Z2458,Z2458⟩,Z3452⟩,⟨⟨(R u14 Z762 14),(R Z4762 u84 84),(R u14 Z762 14),(R u14 Z762 14)⟩,⟨Z1659,(R Z5661 u102 102),Z1659,Z1659⟩,⟨(R u116 Z2647 116),Z7068,(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3999,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u93 Z1067 93),(R Z5101 u84 84),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨Z1948,Z6067,Z1948,Z1948⟩,(R u120 (R u116 Z2922 116) 120)⟩,⟨⟨(R u7 Z337 7),Z4356,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1235,Z5257,Z1235,Z1235⟩,⟨Z2313,(R Z6785 u4 4),Z2313,Z2313⟩,(R Z3260 u125 125)⟩,⟨⟨Z586,Z4631,Z586,Z586⟩,⟨Z1553,Z5494,Z1553,Z1553⟩,⟨Z2500,(R Z6891 u28 28),Z2500,Z2500⟩,Z3506⟩,⟨⟨(R Z807 u78 78),Z4807,(R Z807 u78 78),(R Z807 u78 78)⟩,⟨Z1718,Z5697,Z1718,Z1718⟩,⟨(R u120 (R u116 Z2709 116) 120),Z7299,(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,Z3735⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4124 u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1105,(R Z5137 u84 84),Z1105,Z1105⟩,⟨(R u71 Z2012 71),(R (R Z6721 u4 4) u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R (R (R u121 (R Z2964 u105 105) 121) u122 122) u125 125)⟩,⟨⟨Z387,Z4450,Z387,Z387⟩,⟨Z1358,Z5294,Z1358,Z1358⟩,⟨(R u62 Z2356 62),(R (R Z6808 u4 4) u28 28),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3323⟩,⟨⟨(R u14 Z657 14),Z4671,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1586,Z5597,Z1586,Z1586⟩,⟨(R u121 Z2544 121),Z6927,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3550⟩,⟨⟨(R u65 Z854 65),Z4843,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u107 Z1793 107),(R Z5736 u102 102),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R Z2767 u125 125),(R Z7447 u28 28),(R Z2767 u125 125),(R Z2767 u125 125)⟩,Z3780⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4195,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1143 7),(R Z5176 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u120 Z2062 120),(R Z6742 u4 4),(R u120 Z2062 120),(R u120 Z2062 120)⟩,(R u121 (R u107 Z3060 107) 121)⟩,⟨⟨(R u106 Z481 106),Z4491,(R u106 Z481 106),(R u106 Z481 106)⟩,⟨Z1386,Z5436,Z1386,Z1386⟩,⟨Z2430,(R Z6834 u4 4),Z2430,Z2430⟩,Z3388⟩,⟨⟨(R u7 Z719 7),Z4706,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5634,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2598 116),(R Z6967 u108 108),(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z3614⟩,⟨⟨(R Z913 u84 84),Z4884,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u116 Z1850 116),Z5823,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u126 Z2816 126),(R Z7530 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3859,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z926,Z4892,Z926,Z926⟩,⟨(R u116 Z1860 116),Z5831,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2843,(R Z7548 u108 108),Z2843,Z2843⟩⟩,⟨⟨Z285,(R Z4211 u102 102),Z285,Z285⟩,⟨(R u71 Z1158 71),(R Z5185 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u120 Z2076 120),(R Z6748 u4 4),(R u120 Z2076 120),(R u120 Z2076 120)⟩,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨(R Z518 u43 43),Z4505,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1392,Z5442,Z1392,Z1392⟩,⟨Z2437,(R (R Z6841 u4 4) u28 28),Z2437,Z2437⟩,Z3427⟩,⟨⟨(R u71 Z733 71),Z4719,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1643,Z5641,Z1643,Z1643⟩,⟨Z2632,(R Z6994 u28 28),Z2632,Z2632⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3881,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1023,(R Z5071 u84 84),Z1023,Z1023⟩,⟨Z1923,Z5858,Z1923,Z1923⟩,⟨Z2877,(R Z7701 u108 108),Z2877,Z2877⟩⟩,⟨⟨(R u71 Z325 71),(R Z4325 u102 102),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1205 u56 56),Z5239,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R (R u107 (R Z2239 u105 105) 107) u108 108),(R Z6767 u4 4),(R (R u107 (R Z2239 u105 105) 107) u108 108),(R (R u107 (R Z2239 u105 105) 107) u108 108)⟩,Z3211⟩,⟨⟨Z559,(R Z4535 u102 102),Z559,Z559⟩,⟨(R u93 Z1485 93),Z5481,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2472,(R Z6877 u4 4),Z2472,Z2472⟩,Z3469⟩,⟨⟨Z777,Z4771,Z777,Z777⟩,⟨(R u1 Z1674 1),Z5683,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2658,(R Z7097 u28 28),Z2658,Z2658⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4022,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1082,(R Z5121 u84 84),Z1082,Z1082⟩,⟨(R u7 Z1984 7),(R Z6311 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u57 Z2940 57)⟩,⟨⟨(R u71 Z361 71),Z4421,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 Z1277 121),(R Z5264 u102 102),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2323,(R Z6793 u4 4),Z2323,Z2323⟩,(R u126 Z3293 126)⟩,⟨⟨(R Z597 u108 108),Z4647,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1563,Z5501,Z1563,Z1563⟩,⟨(R Z2505 u108 108),Z6896,(R Z2505 u108 108),(R Z2505 u108 108)⟩,Z3521⟩,⟨⟨(R u1 Z814 1),Z4826,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u106 Z1752 106),Z5704,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2735,Z7314,Z2735,Z2735⟩,Z3754⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z4147 u84 84) u102 102),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1124,(R (R Z5144 u84 84) u102 102),Z1124,Z1124⟩,⟨(R u71 Z2021 71),(R (R Z6727 u4 4) u108 108),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u57 Z3029 57)⟩,⟨⟨(R u65 Z418 65),Z4464,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1365 u28 28),Z5301,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u126 Z2377 126),(R (R Z6814 u4 4) u108 108),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3337⟩,⟨⟨(R u14 Z674 14),Z4686,(R u14 Z674 14),(R u14 Z674 14)⟩,⟨(R u93 Z1592 93),(R Z5604 u102 102),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2556,Z6939,Z2556,Z2556⟩,Z3569⟩,⟨⟨(R u26 Z873 26),(R Z4851 u102 102),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R u107 Z1808 107),(R Z5742 u102 102),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u62 Z2777 62),(R Z7491 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3863,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z942,Z4899,Z942,Z942⟩,⟨Z1876,Z5838,Z1876,Z1876⟩,⟨(R u120 Z2852 120),(R Z7588 u28 28),(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z4231,(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨(R u71 Z1167 71),(R Z5192 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u106 Z2180 106),(R Z6752 u4 4),(R u106 Z2180 106),(R u106 Z2180 106)⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨(R u107 Z523 107),Z4510,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1430,Z5448,Z1430,Z1430⟩,⟨Z2441,(R (R Z6847 u4 4) u28 28),Z2441,Z2441⟩,Z3434⟩,⟨⟨(R u71 Z742 71),(R Z4751 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1652,Z5649,Z1652,Z1652⟩,⟨(R Z2638 u52 52),Z7017,(R Z2638 u52 52),(R Z2638 u52 52)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3886,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1047 u29 29),(R (R Z5091 u84 84) u102 102),(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨Z1934,Z5865,Z1934,Z1934⟩,⟨(R u120 (R u116 Z2910 116) 120),(R (R Z7755 u28 28) u108 108),(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩⟩,⟨⟨(R u71 Z329 71),Z4342,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u120 Z1212 120),(R Z5247 u102 102),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2261,(R Z6774 u4 4),Z2261,Z2261⟩,(R Z3234 u64 64)⟩,⟨⟨Z574,(R Z4547 u102 102),Z574,Z574⟩,⟨(R (R u93 Z1496 93) u125 125),Z5486,(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨(R Z2479 u64 64),Z6884,(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3491⟩,⟨⟨Z794,Z4778,Z794,Z794⟩,⟨(R u65 Z1695 65),Z5688,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 Z2694 116),Z7162,(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4030,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1095,(R (R Z5127 u84 84) u102 102),Z1095,Z1095⟩,⟨(R u7 Z1992 7),(R Z6714 u4 4),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u57 Z2945 57)⟩,⟨⟨(R u71 Z365 71),(R Z4427 u102 102),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),Z5286,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨(R (R Z2342 u105 105) u125 125),(R Z6798 u4 4),(R (R Z2342 u105 105) u125 125),(R (R Z2342 u105 105) u125 125)⟩,(R u126 Z3303 126)⟩,⟨⟨(R Z625 u29 29),Z4654,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R Z1577 u29 29),Z5508,(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨(R u57 Z2512 57),Z6906,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3528⟩,⟨⟨(R u65 Z840 65),Z4832,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1765,(R Z5727 u102 102),Z1765,Z1765⟩,⟨Z2744,(R Z7401 u28 28),Z2744,Z2744⟩,Z3760⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4167 u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1128,(R Z5166 u84 84),Z1128,Z1128⟩,⟨Z2035,(R Z6733 u4 4),Z2035,Z2035⟩,(R u121 (R u107 Z3047 107) 121)⟩,⟨⟨(R u65 Z430 65),(R Z4472 u102 102),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1372,Z5306,Z1372,Z1372⟩,⟨Z2403,(R Z6823 u4 4),Z2403,Z2403⟩,Z3373⟩,⟨⟨(R (R u14 Z678 14) u30 30),Z4691,(R (R u14 Z678 14) u30 30),(R (R u14 Z678 14) u30 30)⟩,⟨Z1598,Z5626,Z1598,Z1598⟩,⟨(R (R Z2582 u52 52) u58 58),Z6947,(R (R Z2582 u52 52) u58 58),(R (R Z2582 u52 52) u58 58)⟩,Z3575⟩,⟨⟨(R u26 Z882 26),(R Z4857 u102 102),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1820,(R Z5749 u102 102),Z1820,Z1820⟩,⟨(R u62 Z2790 62),(R Z7512 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3805⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3873,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z967 u84 84),(R Z5060 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1894,Z5843,Z1894,Z1894⟩,⟨(R u120 Z2856 120),(R Z7592 u28 28),(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R u7 Z316 7),Z4237,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1174 71),Z5214,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R u106 (R Z2187 u105 105) 106) u122 122),(R Z6758 u4 4),(R (R u106 (R Z2187 u105 105) 106) u122 122),(R (R u106 (R Z2187 u105 105) 106) u122 122)⟩,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩,⟨⟨(R u107 Z532 107),(R Z4524 u102 102),(R u107 Z532 107),(R u107 Z532 107)⟩,⟨(R Z1443 u90 90),Z5453,(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨Z2451,(R Z6857 u4 4),Z2451,Z2451⟩,Z3446⟩,⟨⟨(R u71 Z749 71),(R (R Z4757 u84 84) u102 102),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1656,(R Z5657 u102 102),Z1656,Z1656⟩,⟨(R u116 Z2644 116),Z7061,(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3980 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1056,(R Z5097 u84 84),Z1056,Z1056⟩,⟨Z1943,Z6047,Z1943,Z1943⟩,(R u120 Z2914 120)⟩,⟨⟨(R u71 Z333 71),Z4348,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u120 Z1224 120),Z5253,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2300,(R Z6780 u4 4),Z2300,Z2300⟩,Z3257⟩,⟨⟨Z580,Z4627,Z580,Z580⟩,⟨(R u126 (R u93 Z1530 93) 126),Z5490,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨Z2488,Z6888,Z2488,Z2488⟩,Z3501⟩,⟨⟨Z804,(R Z4802 u102 102),Z804,Z804⟩,⟨(R Z1706 u105 105),Z5693,(R Z1706 u105 105),(R Z1706 u105 105)⟩,⟨(R u120 (R u116 Z2703 116) 120),(R Z7217 u28 28),(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,Z3727⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4046,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1101 u30 30),(R Z5133 u84 84),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u7 Z1997 7),(R Z6718 u4 4),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u71 Z369 71),Z4443,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1341,Z5291,Z1341,Z1341⟩,⟨(R (R Z2347 u105 105) u125 125),(R (R Z6802 u4 4) u108 108),(R (R Z2347 u105 105) u125 125),(R (R Z2347 u105 105) u125 125)⟩,Z3319⟩,⟨⟨(R Z647 u78 78),Z4667,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R u93 Z1582 93),Z5593,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u121 Z2538 121),(R Z6922 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3534⟩,⟨⟨(R u65 Z849 65),(R Z4838 u102 102),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1788,(R Z5732 u102 102),Z1788,Z1788⟩,⟨Z2761,(R Z7444 u28 28),Z2761,Z2761⟩,Z3775⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4183 u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1137 7),(R Z5171 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2052,(R (R Z6738 u4 4) u28 28),Z2052,Z2052⟩,(R u121 Z3057 121)⟩,⟨⟨(R u26 (R u14 Z452 14) 26),Z4486,(R u26 (R u14 Z452 14) 26),(R u26 (R u14 Z452 14) 26)⟩,⟨Z1376,Z5431,Z1376,Z1376⟩,⟨(R Z2427 u43 43),(R Z6831 u4 4),(R Z2427 u43 43),(R Z2427 u43 43)⟩,Z3384⟩,⟨⟨(R u7 Z713 7),Z4702,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5631,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2589 116),(R Z6955 u108 108),(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3610⟩,⟨⟨Z909,Z4881,Z909,Z909⟩,⟨Z1845,Z5819,Z1845,Z1845⟩,⟨(R u126 Z2807 126),(R Z7525 u28 28),(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3877,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z5066 u84 84),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R Z1919 u102 102),Z5849,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2862,Z7620,Z2862,Z2862⟩⟩,⟨⟨(R u71 Z320 71),Z4248,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1193,Z5218,Z1193,Z1193⟩,⟨(R u107 Z2235 107),(R Z6763 u4 4),(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u126 Z3207 126)⟩,⟨⟨Z546,(R Z4529 u102 102),Z546,Z546⟩,⟨(R u93 Z1475 93),(R Z5459 u102 102),(R u93 Z1475 93),(R u93 Z1475 93)⟩,⟨Z2459,(R (R Z6865 u4 4) u108 108),Z2459,Z2459⟩,Z3454⟩,⟨⟨(R u14 Z770 14),(R Z4763 u84 84),(R u14 Z770 14),(R u14 Z770 14)⟩,⟨(R u1 Z1663 1),(R Z5662 u102 102),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 Z2649 116),(R Z7072 u28 28),(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4002,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1072,(R Z5115 u84 84),Z1072,Z1072⟩,⟨Z1949,Z6075,Z1949,Z1949⟩,(R u120 (R u116 Z2923 116) 120)⟩,⟨⟨(R u7 Z338 7),Z4362,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z5260 u102 102),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2316,(R Z6786 u4 4),Z2316,Z2316⟩,(R Z3261 u125 125)⟩,⟨⟨Z589,Z4635,Z589,Z589⟩,⟨Z1558,Z5495,Z1558,Z1558⟩,⟨(R Z2501 u108 108),Z6892,(R Z2501 u108 108),(R Z2501 u108 108)⟩,Z3509⟩,⟨⟨(R Z808 u78 78),Z4808,(R Z808 u78 78),(R Z808 u78 78)⟩,⟨Z1724,Z5698,Z1724,Z1724⟩,⟨(R u116 (R Z2716 u84 84) 116),Z7300,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,Z3737⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4131 u84 84),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1108,(R (R Z5140 u84 84) u102 102),Z1108,Z1108⟩,⟨(R u71 Z2013 71),(R Z6723 u4 4),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3018⟩,⟨⟨(R u1 Z389 1),Z4451,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1359,Z5296,Z1359,Z1359⟩,⟨(R u62 (R u14 Z2358 14) 62),(R Z6810 u4 4),(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,Z3325⟩,⟨⟨(R u14 Z663 14),Z4674,(R u14 Z663 14),(R u14 Z663 14)⟩,⟨Z1588,(R Z5600 u102 102),Z1588,Z1588⟩,⟨(R u121 Z2547 121),(R Z6928 u108 108),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3563⟩,⟨⟨(R u65 Z856 65),Z4844,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u107 Z1796 107),(R Z5737 u102 102),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R Z2769 u125 125),(R Z7448 u28 28),(R Z2769 u125 125),(R Z2769 u125 125)⟩,Z3782⟩⟩,⟨⟨⟨Z247,Z4203,Z247,Z247⟩,⟨(R u7 Z1145 7),(R Z5177 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u120 Z2064 120),(R Z6743 u4 4),(R u120 Z2064 120),(R u120 Z2064 120)⟩,Z3071⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z4492,(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1388,Z5437,Z1388,Z1388⟩,⟨(R u107 Z2432 107),(R (R Z6835 u4 4) u108 108),(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3390⟩,⟨⟨(R u7 Z720 7),Z4707,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1633,Z5636,Z1633,Z1633⟩,⟨(R u116 Z2602 116),Z6976,(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3615⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z4885,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1851,Z5824,Z1851,Z1851⟩,⟨Z2825,Z7539,Z2825,Z2825⟩,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3860,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z935,Z4893,Z935,Z935⟩,⟨(R u116 Z1863 116),Z5833,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R Z2848 u56 56),(R Z7557 u108 108),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4212 u102 102),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u71 Z1161 71),(R Z5186 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2078 u102 102),(R Z6749 u4 4),(R Z2078 u102 102),(R Z2078 u102 102)⟩,(R (R Z3120 u108 108) u122 122)⟩,⟨⟨(R Z519 u43 43),Z4506,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1393,(R Z5443 u102 102),Z1393,Z1393⟩,⟨(R u107 Z2438 107),(R (R Z6843 u4 4) u28 28),(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3428⟩,⟨⟨(R u71 Z736 71),Z4730,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1644,Z5642,Z1644,Z1644⟩,⟨(R Z2634 u52 52),(R Z6995 u28 28),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3623⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3882,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1030,(R Z5072 u84 84),Z1030,Z1030⟩,⟨Z1925,Z5859,Z1925,Z1925⟩,⟨(R u120 (R u116 Z2905 116) 120),(R Z7742 u28 28),(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4326 u102 102),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1206 u56 56),Z5241,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u107 (R Z2241 u105 105) 107),(R Z6768 u4 4),(R u107 (R Z2241 u105 105) 107),(R u107 (R Z2241 u105 105) 107)⟩,Z3231⟩,⟨⟨(R (R Z570 u4 4) u28 28),(R Z4539 u102 102),(R (R Z570 u4 4) u28 28),(R (R Z570 u4 4) u28 28)⟩,⟨(R u93 Z1487 93),Z5482,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R Z2475 u64 64),(R (R Z6878 u4 4) u108 108),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3475⟩,⟨⟨Z783,Z4772,Z783,Z783⟩,⟨Z1680,Z5685,Z1680,Z1680⟩,⟨Z2659,Z7113,Z2659,Z2659⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4024,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1088,(R Z5123 u84 84),Z1088,Z1088⟩,⟨(R u7 Z1986 7),(R Z6363 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u57 Z2941 57)⟩,⟨⟨(R u71 Z362 71),Z4422,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5266 u102 102),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2325,(R Z6794 u4 4),Z2325,Z2325⟩,(R u126 Z3294 126)⟩,⟨⟨(R Z598 u108 108),Z4648,(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1571,Z5502,Z1571,Z1571⟩,⟨(R Z2506 u108 108),(R Z6897 u108 108),(R Z2506 u108 108),(R Z2506 u108 108)⟩,Z3524⟩,⟨⟨(R u1 Z817 1),(R Z4827 u102 102),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u106 Z1753 106),Z5707,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2740,(R Z7322 u28 28),Z2740,Z2740⟩,Z3756⟩⟩,⟨⟨⟨(R Z191 u84 84),(R Z4159 u84 84),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1125,(R (R Z5146 u84 84) u102 102),Z1125,Z1125⟩,⟨(R u71 Z2022 71),(R Z6730 u4 4),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u57 Z3031 57)⟩,⟨⟨(R u65 Z421 65),Z4467,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1366 u28 28),Z5302,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u126 (R u106 Z2380 106) 126),(R Z6815 u4 4),(R u126 (R u106 Z2380 106) 126),(R u126 (R u106 Z2380 106) 126)⟩,Z3339⟩,⟨⟨(R (R u14 Z675 14) u30 30),Z4687,(R (R u14 Z675 14) u30 30),(R (R u14 Z675 14) u30 30)⟩,⟨(R u93 Z1594 93),(R Z5606 u102 102),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2560,Z6941,Z2560,Z2560⟩,Z3570⟩,⟨⟨(R u26 Z875 26),(R Z4852 u102 102),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z1814,(R Z5745 u102 102),Z1814,Z1814⟩,⟨(R u62 Z2780 62),Z7495,(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3864,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z943,Z4900,Z943,Z943⟩,⟨Z1879,Z5839,Z1879,Z1879⟩,⟨(R u120 Z2853 120),(R Z7589 u28 28),(R u120 Z2853 120),(R u120 Z2853 120)⟩⟩,⟨⟨(R u7 Z304 7),Z4232,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1169 71),Z5209,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R (R u106 (R Z2183 u105 105) 106) u108 108) u122 122),(R Z6753 u4 4),(R (R (R u106 (R Z2183 u105 105) 106) u108 108) u122 122),(R (R (R u106 (R Z2183 u105 105) 106) u108 108) u122 122)⟩,(R u62 Z3181 62)⟩,⟨⟨Z525,Z4511,Z525,Z525⟩,⟨Z1439,Z5449,Z1439,Z1439⟩,⟨Z2443,(R (R Z6852 u4 4) u108 108),Z2443,Z2443⟩,Z3437⟩,⟨⟨(R u71 Z745 71),(R Z4753 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1653,Z5652,Z1653,Z1653⟩,⟨(R u116 Z2640 116),Z7054,(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3644⟩⟩,⟨⟨⟨Z35,Z3915,Z35,Z35⟩,⟨(R Z1049 u29 29),(R Z5094 u84 84),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z1936,Z5868,Z1936,Z1936⟩,⟨(R u120 (R u116 Z2911 116) 120),(R (R Z7759 u28 28) u108 108),(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨(R u71 Z330 71),Z4343,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u120 Z1217 120),Z5250,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2262,(R (R Z6775 u4 4) u108 108),Z2262,Z2262⟩,Z3246⟩,⟨⟨Z575,(R Z4548 u102 102),Z575,Z575⟩,⟨(R (R u93 Z1497 93) u125 125),Z5487,(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨(R Z2480 u64 64),Z6885,(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3495⟩,⟨⟨Z801,Z4780,Z801,Z801⟩,⟨(R u65 Z1698 65),Z5689,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 Z2695 116),Z7166,(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z3696⟩⟩,⟨⟨⟨Z88,Z4042,Z88,Z88⟩,⟨(R Z1097 u30 30),(R Z5130 u84 84),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u7 Z1993 7),(R Z6715 u4 4),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u57 Z2946 57)⟩,⟨⟨(R u71 Z366 71),Z4439,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),Z5287,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨(R (R Z2344 u105 105) u125 125),(R Z6799 u4 4),(R (R Z2344 u105 105) u125 125),(R (R Z2344 u105 105) u125 125)⟩,(R u126 (R u120 Z3304 120) 126)⟩,⟨⟨(R u93 Z637 93),Z4655,(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R Z1579 u29 29),(R Z5587 u102 102),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨(R u57 Z2518 57),Z6918,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3530⟩,⟨⟨(R u65 Z843 65),Z4834,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1768,(R Z5728 u102 102),Z1768,Z1768⟩,⟨Z2745,Z7403,Z2745,Z2745⟩,Z3762⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4170 u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1129,(R Z5167 u84 84),Z1129,Z1129⟩,⟨Z2041,(R Z6735 u4 4),Z2041,Z2041⟩,(R u121 Z3048 121)⟩,⟨⟨(R Z436 u105 105),Z4482,(R Z436 u105 105),(R Z436 u105 105)⟩,⟨Z1373,Z5308,Z1373,Z1373⟩,⟨Z2404,(R Z6824 u4 4),Z2404,Z2404⟩,Z3375⟩,⟨⟨Z705,Z4692,Z705,Z705⟩,⟨Z1604,Z5627,Z1604,Z1604⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z6949 u28 28),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3577⟩,⟨⟨(R u26 Z884 26),Z4876,(R u26 Z884 26),(R u26 Z884 26)⟩,⟨Z1823,(R Z5752 u102 102),Z1823,Z1823⟩,⟨(R u62 Z2792 62),Z7515,(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3874,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z968 u84 84),(R Z5061 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1897,Z5845,Z1897,Z1897⟩,⟨(R u120 Z2857 120),(R (R Z7593 u28 28) u108 108),(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u7 Z317 7),Z4239,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1175 71),Z5215,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R (R u106 Z2188 106) u108 108) u122 122),(R Z6759 u4 4),(R (R (R u106 Z2188 106) u108 108) u122 122),(R (R (R u106 Z2188 106) u108 108) u122 122)⟩,(R u126 Z3201 126)⟩,⟨⟨(R u107 Z535 107),(R Z4526 u102 102),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R (R Z1444 u84 84) u90 90),(R Z5456 u102 102),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨Z2454,(R Z6858 u4 4),Z2454,Z2454⟩,Z3449⟩,⟨⟨(R u71 Z751 71),(R Z4760 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1657,(R Z5658 u102 102),Z1657,Z1657⟩,⟨(R u116 Z2645 116),Z7063,(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3983,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u93 Z1058 93),(R Z5098 u84 84),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨Z1945,Z6055,Z1945,Z1945⟩,(R u120 (R u116 Z2917 116) 120)⟩,⟨⟨Z334,Z4350,Z334,Z334⟩,⟨(R u120 Z1228 120),Z5254,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2304,(R Z6782 u4 4),Z2304,Z2304⟩,(R Z3258 u125 125)⟩,⟨⟨Z583,Z4628,Z583,Z583⟩,⟨(R u126 (R u93 Z1535 93) 126),Z5492,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨Z2489,Z6889,Z2489,Z2489⟩,Z3503⟩,⟨⟨(R Z805 u78 78),Z4805,(R Z805 u78 78),(R Z805 u78 78)⟩,⟨Z1712,Z5694,Z1712,Z1712⟩,⟨(R u120 (R u116 Z2704 116) 120),Z7293,(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,Z3729⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4047,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1102 u30 30),(R Z5134 u84 84),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u71 Z2007 71),(R Z6719 u4 4),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u71 Z370 71),Z4446,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1352,Z5292,Z1352,Z1352⟩,⟨Z2348,(R Z6805 u4 4),Z2348,Z2348⟩,Z3321⟩,⟨⟨(R u14 Z653 14),Z4668,(R u14 Z653 14),(R u14 Z653 14)⟩,⟨(R u93 Z1583 93),Z5594,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u121 Z2541 121),Z6925,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3545⟩,⟨⟨(R u65 Z851 65),Z4841,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1790 u43 43),(R Z5733 u102 102),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2764,(R Z7445 u28 28),Z2764,Z2764⟩,Z3776⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4184 u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1139 7),(R Z5172 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2053 u56 56),(R Z6740 u4 4),(R Z2053 u56 56),(R Z2053 u56 56)⟩,(R u121 (R u107 Z3058 107) 121)⟩,⟨⟨(R u26 (R u14 Z457 14) 26),Z4488,(R u26 (R u14 Z457 14) 26),(R u26 (R u14 Z457 14) 26)⟩,⟨Z1378,(R Z5432 u102 102),Z1378,Z1378⟩,⟨(R u107 Z2428 107),(R Z6832 u4 4),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3385⟩,⟨⟨(R u7 Z714 7),Z4703,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5632,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2590 116),Z6958,(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3611⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z4882,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u116 Z1847 116),Z5821,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u126 (R u120 Z2809 120) 126),(R Z7526 u28 28),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3878,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R (R Z994 u4 4) u28 28) u52 52),(R Z5067 u84 84),(R (R (R Z994 u4 4) u28 28) u52 52),(R (R (R Z994 u4 4) u28 28) u52 52)⟩,⟨(R Z1920 u102 102),Z5852,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2865,(R Z7623 u108 108),Z2865,Z2865⟩⟩,⟨⟨(R u71 Z321 71),Z4251,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1194,Z5220,Z1194,Z1194⟩,⟨(R (R u107 (R Z2236 u105 105) 107) u108 108),(R Z6764 u4 4),(R (R u107 (R Z2236 u105 105) 107) u108 108),(R (R u107 (R Z2236 u105 105) 107) u108 108)⟩,(R u126 Z3208 126)⟩,⟨⟨Z547,(R Z4531 u102 102),Z547,Z547⟩,⟨(R u93 Z1476 93),(R Z5460 u102 102),(R u93 Z1476 93),(R u93 Z1476 93)⟩,⟨Z2461,(R Z6869 u4 4),Z2461,Z2461⟩,Z3455⟩,⟨⟨(R u14 Z771 14),(R Z4764 u84 84),(R u14 Z771 14),(R u14 Z771 14)⟩,⟨(R u1 Z1666 1),Z5680,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2651,Z7075,Z2651,Z2651⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4003,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1076,(R (R Z5116 u84 84) u102 102),Z1076,Z1076⟩,⟨Z1950,Z6079,Z1950,Z1950⟩,(R u120 Z2928 120)⟩,⟨⟨(R u7 Z342 7),Z4363,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R Z5261 u102 102),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z2318,(R Z6788 u4 4),Z2318,Z2318⟩,(R Z3263 u125 125)⟩,⟨⟨(R Z594 u108 108),Z4641,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1559,Z5497,Z1559,Z1559⟩,⟨(R Z2502 u108 108),Z6893,(R Z2502 u108 108),(R Z2502 u108 108)⟩,Z3512⟩,⟨⟨Z809,Z4809,Z809,Z809⟩,⟨(R Z1734 u42 42),Z5700,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2719,Z7302,Z2719,Z2719⟩,Z3738⟩⟩,⟨⟨⟨Z185,(R Z4139 u84 84),Z185,Z185⟩,⟨Z1109,(R (R Z5141 u84 84) u102 102),Z1109,Z1109⟩,⟨(R u71 Z2016 71),(R Z6724 u4 4),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u57 Z3019 57)⟩,⟨⟨(R u1 Z396 1),Z4455,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R Z1362 u28 28),Z5297,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u62 Z2362 62),(R Z6811 u4 4),(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3326⟩,⟨⟨(R u14 Z665 14),Z4675,(R u14 Z665 14),(R u14 Z665 14)⟩,⟨Z1589,(R Z5601 u102 102),Z1589,Z1589⟩,⟨(R u121 Z2548 121),Z6931,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3564⟩,⟨⟨Z859,Z4845,Z859,Z859⟩,⟨(R u107 Z1799 107),(R Z5738 u102 102),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R Z2770 u125 125),(R (R Z7449 u28 28) u108 108),(R Z2770 u125 125),(R Z2770 u125 125)⟩,Z3783⟩⟩,⟨⟨⟨(R u14 Z265 14),Z4206,(R u14 Z265 14),(R u14 Z265 14)⟩,⟨(R u7 Z1146 7),(R Z5178 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u120 Z2073 120),(R (R Z6744 u4 4) u108 108),(R u120 Z2073 120),(R u120 Z2073 120)⟩,(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,⟨⟨Z493,Z4494,Z493,Z493⟩,⟨Z1389,Z5438,Z1389,Z1389⟩,⟨(R u107 Z2433 107),(R Z6838 u4 4),(R u107 Z2433 107),(R u107 Z2433 107)⟩,Z3422⟩,⟨⟨(R u7 Z722 7),Z4713,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1637,Z5637,Z1637,Z1637⟩,⟨(R Z2611 u122 122),Z6977,(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3616⟩,⟨⟨(R Z915 u90 90),Z4887,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u116 Z1854 116),Z5826,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2836,Z7541,Z2836,Z2836⟩,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3861,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z938,Z4896,Z938,Z938⟩,⟨(R Z1866 u108 108),Z5834,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R Z2849 u56 56),(R Z7568 u28 28),(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z4223,(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨(R u71 Z1163 71),(R Z5188 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2100 57),(R Z6750 u4 4),(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R u62 (R u57 Z3125 57) 62)⟩,⟨⟨Z520,Z4508,Z520,Z520⟩,⟨Z1426,Z5446,Z1426,Z1426⟩,⟨(R u107 Z2439 107),(R (R (R Z6844 u4 4) u28 28) u108 108),(R u107 Z2439 107),(R u107 Z2439 107)⟩,Z3430⟩,⟨⟨(R u71 Z739 71),Z4731,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1646,Z5645,Z1646,Z1646⟩,⟨(R Z2635 u52 52),(R Z6996 u28 28),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3883,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1044 u29 29),(R Z5089 u84 84),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1928,Z5862,Z1928,Z1928⟩,⟨(R u120 Z2908 120),(R Z7743 u28 28),(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4327 u102 102),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1207 u56 56),Z5243,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2259,(R Z6771 u4 4),Z2259,Z2259⟩,(R Z3232 u64 64)⟩,⟨⟨(R (R Z572 u4 4) u28 28),(R Z4540 u102 102),(R (R Z572 u4 4) u28 28),(R (R Z572 u4 4) u28 28)⟩,⟨(R u93 Z1490 93),Z5483,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2477 u64 64),(R (R Z6880 u4 4) u108 108),(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3488⟩,⟨⟨Z790,(R Z4773 u102 102),Z790,Z790⟩,⟨(R u65 Z1689 65),Z5686,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2665,Z7117,Z2665,Z2665⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4026,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1089,(R Z5125 u84 84),Z1089,Z1089⟩,⟨(R u7 Z1987 7),(R Z6411 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u57 Z2942 57)⟩,⟨⟨(R u71 Z363 71),Z4423,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5267 u102 102),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2330,(R Z6795 u4 4),Z2330,Z2330⟩,(R u126 (R u120 Z3301 120) 126)⟩,⟨⟨Z599,Z4650,Z599,Z599⟩,⟨Z1572,Z5504,Z1572,Z1572⟩,⟨Z2507,Z6898,Z2507,Z2507⟩,Z3525⟩,⟨⟨(R u1 Z819 1),Z4830,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u106 Z1758 106),(R Z5725 u102 102),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2741,Z7337,Z2741,Z2741⟩,Z3757⟩⟩,⟨⟨⟨(R Z192 u84 84),(R Z4162 u84 84),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1126,(R (R Z5147 u84 84) u102 102),Z1126,Z1126⟩,⟨(R u71 Z2023 71),(R Z6731 u4 4),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u65 Z424 65),(R Z4469 u102 102),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1369,Z5303,Z1369,Z1369⟩,⟨(R u126 (R u106 Z2386 106) 126),(R Z6817 u4 4),(R u126 (R u106 Z2386 106) 126),(R u126 (R u106 Z2386 106) 126)⟩,Z3341⟩,⟨⟨(R (R u14 Z676 14) u30 30),Z4688,(R (R u14 Z676 14) u30 30),(R (R u14 Z676 14) u30 30)⟩,⟨(R u93 Z1595 93),(R Z5607 u102 102),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2579,(R Z6942 u108 108),Z2579,Z2579⟩,Z3572⟩,⟨⟨Z877,(R Z4853 u102 102),Z877,Z877⟩,⟨Z1818,(R Z5746 u102 102),Z1818,Z1818⟩,⟨(R u62 Z2781 62),(R Z7502 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3866,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z964 u84 84),Z4903,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1888,Z5841,Z1888,Z1888⟩,⟨(R u120 Z2854 120),(R Z7590 u28 28),(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨(R u7 Z309 7),Z4234,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1171 71),Z5210,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R (R u106 (R Z2185 u105 105) 106) u108 108) u122 122),(R (R Z6754 u4 4) u28 28),(R (R (R u106 (R Z2185 u105 105) 106) u108 108) u122 122),(R (R (R u106 (R Z2185 u105 105) 106) u108 108) u122 122)⟩,(R u62 Z3182 62)⟩,⟨⟨(R u107 Z526 107),Z4512,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R (R Z1441 u84 84) u90 90),Z5450,(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨(R u107 Z2444 107),(R Z6853 u4 4),(R u107 Z2444 107),(R u107 Z2444 107)⟩,Z3439⟩,⟨⟨(R u71 Z746 71),(R Z4755 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1654,(R Z5655 u102 102),Z1654,Z1654⟩,⟨(R u116 Z2642 116),Z7056,(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3955,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u93 Z1051 93),(R Z5095 u84 84),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z1937,Z5871,Z1937,Z1937⟩,⟨(R u120 Z2912 120),(R (R Z7765 u28 28) u108 108),(R u120 Z2912 120),(R u120 Z2912 120)⟩⟩,⟨⟨(R u71 Z331 71),Z4346,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1222,Z5251,Z1222,Z1222⟩,⟨(R (R Z2264 u42 42) u43 43),(R Z6778 u4 4),(R (R Z2264 u42 42) u43 43),(R (R Z2264 u42 42) u43 43)⟩,Z3254⟩,⟨⟨Z577,Z4623,Z577,Z577⟩,⟨(R (R u93 Z1498 93) u125 125),Z5488,(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨Z2482,Z6886,Z2482,Z2482⟩,Z3498⟩,⟨⟨Z802,Z4782,Z802,Z802⟩,⟨(R u65 Z1701 65),Z5691,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u120 (R u116 Z2697 116) 120),(R Z7192 u28 28),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,Z3703⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4043,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1098 u30 30),(R Z5131 u84 84),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u7 Z1995 7),(R Z6716 u4 4),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u71 Z367 71),Z4441,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),Z5288,(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R Z2345 u125 125),(R Z6800 u4 4),(R Z2345 u125 125),(R Z2345 u125 125)⟩,(R u126 (R u120 Z3305 120) 126)⟩,⟨⟨(R u93 Z641 93),Z4659,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u93 Z1580 93),Z5590,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u57 Z2521 57),Z6919,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3531⟩,⟨⟨(R u65 Z845 65),Z4836,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1771,(R Z5730 u102 102),Z1771,Z1771⟩,⟨Z2757,(R Z7413 u28 28),Z2757,Z2757⟩,Z3763⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4171 u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1132 7),(R Z5168 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2045,(R Z6736 u4 4),Z2045,Z2045⟩,(R u121 Z3055 121)⟩,⟨⟨Z440,Z4484,Z440,Z440⟩,⟨Z1374,Z5309,Z1374,Z1374⟩,⟨Z2411,(R Z6828 u4 4),Z2411,Z2411⟩,Z3378⟩,⟨⟨(R u7 Z707 7),Z4695,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1606,Z5628,Z1606,Z1606⟩,⟨(R Z2585 u58 58),Z6952,(R Z2585 u58 58),(R Z2585 u58 58)⟩,Z3579⟩,⟨⟨Z887,Z4877,Z887,Z887⟩,⟨Z1829,Z5817,Z1829,Z1829⟩,⟨(R u126 (R u120 Z2800 120) 126),(R Z7518 u108 108),(R u126 (R u120 Z2800 120) 126),(R u126 (R u120 Z2800 120) 126)⟩,Z3808⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3875,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z969,(R (R Z5062 u84 84) u102 102),Z969,Z969⟩,⟨Z1911,Z5846,Z1911,Z1911⟩,⟨(R u120 Z2859 120),(R Z7594 u28 28),(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R u71 Z318 71),Z4240,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1182,Z5216,Z1182,Z1182⟩,⟨(R u107 Z2233 107),(R (R Z6760 u4 4) u108 108),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u126 Z3202 126)⟩,⟨⟨(R u107 Z538 107),(R Z4527 u102 102),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R Z1445 u84 84),(R Z5457 u102 102),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨Z2455,(R (R Z6859 u4 4) u108 108),Z2455,Z2455⟩,Z3451⟩,⟨⟨Z758,(R Z4761 u84 84),Z758,Z758⟩,⟨Z1658,(R Z5659 u102 102),Z1658,Z1658⟩,⟨(R u116 Z2646 116),(R Z7064 u108 108),(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3656⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3997,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1064 93),(R Z5100 u84 84),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨Z1946,(R Z6063 u28 28),Z1946,Z1946⟩,(R u120 Z2920 120)⟩,⟨⟨(R u7 Z336 7),Z4354,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1229 u84 84),Z5256,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2310,(R (R Z6783 u4 4) u28 28),Z2310,Z2310⟩,(R Z3259 u125 125)⟩,⟨⟨Z584,Z4630,Z584,Z584⟩,⟨(R u126 Z1541 126),Z5493,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2495,Z6890,Z2495,Z2495⟩,Z3505⟩,⟨⟨(R Z806 u78 78),Z4806,(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1715,Z5696,Z1715,Z1715⟩,⟨(R u116 Z2706 116),(R Z7297 u28 28),(R u116 Z2706 116),(R u116 Z2706 116)⟩,Z3733⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4123 u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1103,(R Z5136 u84 84),Z1103,Z1103⟩,⟨(R u71 Z2010 71),(R Z6720 u4 4),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u121 Z2962 121)⟩,⟨⟨Z386,Z4447,Z386,Z386⟩,⟨Z1353,Z5293,Z1353,Z1353⟩,⟨(R u62 Z2351 62),(R Z6807 u4 4),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3322⟩,⟨⟨(R u14 Z654 14),Z4670,(R u14 Z654 14),(R u14 Z654 14)⟩,⟨Z1585,Z5596,Z1585,Z1585⟩,⟨(R u121 Z2542 121),Z6926,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3546⟩,⟨⟨(R u65 Z853 65),Z4842,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1791 u43 43),(R Z5734 u102 102),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R Z2766 u125 125),(R Z7446 u28 28),(R Z2766 u125 125),(R Z2766 u125 125)⟩,Z3778⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4187 u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1141 7),(R Z5174 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2055 u56 56),(R Z6741 u4 4),(R Z2055 u56 56),(R Z2055 u56 56)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u106 Z470 106),Z4489,(R u106 Z470 106),(R u106 Z470 106)⟩,⟨Z1379,Z5435,Z1379,Z1379⟩,⟨Z2429,(R Z6833 u4 4),Z2429,Z2429⟩,Z3386⟩,⟨⟨(R u7 Z716 7),Z4704,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1630 u30 30) u64 64),Z5633,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2596,(R Z6961 u28 28),Z2596,Z2596⟩,Z3613⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z4883,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1848,Z5822,Z1848,Z1848⟩,⟨(R u126 (R u120 Z2813 120) 126),(R (R Z7527 u28 28) u108 108),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3879,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R (R Z995 u4 4) u28 28) u52 52),(R Z5068 u84 84),(R (R (R Z995 u4 4) u28 28) u52 52),(R (R (R Z995 u4 4) u28 28) u52 52)⟩,⟨(R Z1921 u102 102),Z5855,(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨Z2866,(R Z7690 u28 28),Z2866,Z2866⟩⟩,⟨⟨(R u71 Z322 71),Z4319,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1196,Z5221,Z1196,Z1196⟩,⟨(R (R u107 (R Z2237 u105 105) 107) u108 108),(R Z6765 u4 4),(R (R u107 (R Z2237 u105 105) 107) u108 108),(R (R u107 (R Z2237 u105 105) 107) u108 108)⟩,(R u126 Z3209 126)⟩,⟨⟨Z550,(R Z4532 u102 102),Z550,Z550⟩,⟨(R u93 Z1481 93),(R Z5462 u102 102),(R u93 Z1481 93),(R u93 Z1481 93)⟩,⟨Z2463,(R (R Z6870 u4 4) u108 108),Z2463,Z2463⟩,Z3456⟩,⟨⟨(R u14 Z773 14),(R Z4766 u84 84),(R u14 Z773 14),(R u14 Z773 14)⟩,⟨(R u1 Z1668 1),Z5681,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2655,Z7077,Z2655,Z2655⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4004,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1077,(R Z5119 u84 84),Z1077,Z1077⟩,⟨Z1977,Z6091,Z1977,Z1977⟩,(R u57 Z2938 57)⟩,⟨⟨(R u7 Z343 7),Z4364,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z5262 u102 102),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2319,(R (R Z6789 u4 4) u108 108),Z2319,Z2319⟩,(R u126 Z3291 126)⟩,⟨⟨(R Z595 u108 108),Z4643,(R Z595 u108 108),(R Z595 u108 108)⟩,⟨Z1560,Z5498,Z1560,Z1560⟩,⟨(R Z2503 u108 108),Z6894,(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3515⟩,⟨⟨(R Z810 u78 78),Z4811,(R Z810 u78 78),(R Z810 u78 78)⟩,⟨(R u106 Z1740 106),Z5701,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2722,(R Z7303 u108 108),Z2722,Z2722⟩,Z3739⟩⟩,⟨⟨⟨(R Z188 u84 84),(R Z4142 u84 84),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1116,(R (R Z5142 u84 84) u102 102),Z1116,Z1116⟩,⟨(R u71 Z2018 71),(R Z6725 u4 4),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u1 Z398 1),Z4462,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1363 u28 28),Z5298,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u62 (R u14 Z2364 14) 62),(R Z6812 u4 4),(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,Z3328⟩,⟨⟨(R u14 Z667 14),Z4679,(R u14 Z667 14),(R u14 Z667 14)⟩,⟨(R u93 Z1590 93),(R Z5602 u102 102),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u121 Z2550 121),Z6932,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3566⟩,⟨⟨Z864,Z4847,Z864,Z864⟩,⟨(R u107 Z1802 107),(R Z5739 u102 102),(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨(R Z2771 u125 125),Z7461,(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z3784⟩⟩,⟨⟨⟨(R u14 Z267 14),Z4207,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u7 Z1148 7),(R Z5181 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2074,(R Z6745 u4 4),Z2074,Z2074⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨Z514,Z4495,Z514,Z514⟩,⟨Z1390,Z5439,Z1390,Z1390⟩,⟨(R u107 Z2434 107),(R (R Z6839 u4 4) u28 28),(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3424⟩,⟨⟨(R u7 Z723 7),Z4715,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1638,Z5638,Z1638,Z1638⟩,⟨Z2613,Z6981,Z2613,Z2613⟩,Z3618⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z4888,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u116 Z1856 116),Z5827,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨Z2838,(R Z7542 u108 108),Z2838,Z2838⟩,Z3854⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35188 ok35188)
