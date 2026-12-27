import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H4_R1_H1_R1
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
private def s21260 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 963886875335639124) (lf 155653) (lf 155653)) (node (lf 3691421747) (lf 15570157672) (lf 3691421747) (lf 3691421747)) (lf 108203214782563847118798918) (lf 954846690329395224)) (node (node (lf 954848893111279762) (lf 5682263782215928414216) (lf 954848893111279762) (lf 954848893111279762)) (lf 4094074909) (lf 16577650871) (lf 774711501327269928)) (node (node (lf 87971467526284) (lf 118756651761676) (lf 87971467526284) (lf 87971467526284)) (lf 129207314768067) (lf 3440987) (lf 7527109346167288709164)) (node (node (lf 26940786663433) (lf 104464611000356) (lf 26940786663433) (lf 26940786663433)) (lf 5973401685) (lf 125351037239307) (lf 8412697181293080428596))) (node (node (node (lf 1245321) (lf 1026938369496318038) (lf 1245321) (lf 1245321)) (lf 4094074917) (lf 61030076801067) (lf 8634103130781108699160)) (node (node (lf 2214797335) (lf 87970057289736) (lf 2214797335) (lf 2214797335)) (lf 13356277955) (lf 3482023) (lf 7896026211044618059816)) (node (node (lf 10625756950164750401552) (lf 6125039690877872898070) (lf 10625756950164750401552) (lf 10625756950164750401552)) (lf 13758922892) (lf 3424615) (lf 8043744281021662281772)) (node (node (lf 792726454291169416) (lf 7969786166841337839658) (lf 792726454291169416) (lf 792726454291169416)) (lf 1558297154224209946) (lf 6346436649659320827928) (lf 8043699250522946633782))) (node (node (node (lf 2214731789) (lf 693631316280950796) (lf 2214731789) (lf 2214731789)) (lf 855784546461073558) (lf 24696963120) (lf 6862999529118679597084)) (node (node (lf 119307280490633) (lf 7231979435594699227144) (lf 119307280490633) (lf 119307280490633)) (lf 55531042086981) (lf 3375405) (lf 954855486825070632)) (node (node (lf 29140078370853) (lf 108861718052886) (lf 29140078370853) (lf 29140078370853)) (lf 46734814781461) (lf 3359091) (lf 7527091336166825705524)) (node (node (lf 1417261) (lf 107764890763326) (lf 1417261) (lf 1417261)) (lf 53332690018337) (lf 7822194189957278826520) (lf 8412697182392592056374))) (node (node (node (lf 46732801122323) (lf 12751642686) (lf 46732801122323) (lf 46732801122323)) (lf 11584834534455803985946) (lf 1859795) (lf 8634031075386093895708)) (node (node (lf 981886983818403986) (lf 6272586616372495335436) (lf 981886983818403986) (lf 981886983818403986)) (lf 5973270597) (lf 3522881) (lf 7527082324569524437036)) (node (node (lf 1026919682631049378) (lf 7231979448788838760480) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 103367511405016791359471638) (lf 3408255) (lf 8043699249423435006004)) (node (node (lf 792728653582860428) (lf 127556503011396) (lf 792728653582860428) (lf 792728653582860428)) (lf 13134604255219359170628) (lf 6863008534118911098904) (lf 7896161338824648720460)))) (node (node (node (node (lf 1335443) (lf 981901273845153876) (lf 1335443) (lf 1335443)) (lf 12550840499) (lf 7047274597) (lf 8043744270026546003992)) (node (node (lf 10256632912558071889926) (lf 7969660047360073564168) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 516155) (lf 1908953) (lf 6862999535715749363752)) (node (node (lf 1826977) (lf 82473304375316) (lf 1826977) (lf 1826977)) (lf 128657491845314) (lf 3375457) (lf 8633913990591875072044)) (node (node (lf 2751766537) (lf 1044925280886259748) (lf 2751766537) (lf 2751766537)) (lf 6510288981) (lf 128649974824971) (lf 98962892390452))) (node (node (node (lf 221195) (lf 8634103164865969160278) (lf 221195) (lf 221195)) (lf 12148162724) (lf 1630363545428901930) (lf 6715371533333206204444)) (node (node (lf 1677893641) (lf 90169080578056) (lf 1677893641) (lf 1677893641)) (lf 13624729795) (lf 3178765) (lf 819747498003709992)) (node (node (lf 6644129827) (lf 87970996813846) (lf 6644129827) (lf 6644129827)) (lf 6107619411) (lf 3441003) (lf 8634040091381441675308)) (node (node (lf 1044931881915957384) (lf 8560145027595900534826) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 122060489244874) (lf 7527028270378879615000) (lf 7896161326730020814902))) (node (node (node (lf 1812127763) (lf 891800695001890848) (lf 1812127763) (lf 1812127763)) (lf 1107989974220062870) (lf 958563) (lf 8412526031313100505116)) (node (node (lf 972861642219094152) (lf 8191210127429340741640) (lf 972861642219094152) (lf 972861642219094152)) (lf 125908377247941) (lf 3506477) (lf 8412679160297501147176)) (node (node (lf 95119098552483) (lf 127553416003606) (lf 95119098552483) (lf 95119098552483)) (lf 12544308434414017740820) (lf 3449251) (lf 819754094670823476)) (node (node (lf 33538124898341) (lf 7969885257028256448574) (lf 33538124898341) (lf 33538124898341)) (lf 193520556769312) (lf 8412490000317058220056) (lf 100062404018230))) (node (node (node (lf 46732801187861) (lf 14496473176) (lf 46732801187861) (lf 46732801187861)) (lf 104466155454634) (lf 958565) (lf 8634058096983858167836)) (node (node (lf 15944730714125) (lf 8559982881516640485388) (lf 15944730714125) (lf 15944730714125)) (lf 5973270537) (lf 3457357) (lf 810742497369554988)) (node (node (lf 88858040197222780681601030) (lf 108862389141536) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 122610110881943) (lf 3539327) (lf 7896161325630509187124)) (node (node (lf 3288719399) (lf 127556637229126) (lf 3288719399) (lf 3288719399)) (lf 128108474425541) (lf 8043600154838469885976) (lf 8634031101774372962380)))) (node (node (node (node (lf 2483101701) (lf 1053958868151566420) (lf 2483101701) (lf 2483101701)) (lf 12282388643) (lf 860261) (lf 8634040080386325397528)) (node (node (lf 118209782161559) (lf 7305586267904576503816) (lf 118209782161559) (lf 118209782161559)) (lf 12819316918) (lf 7986864223) (lf 8043591156435308150824)) (node (node (lf 1564823) (lf 7305604288900155785236) (lf 1564823) (lf 1564823)) (lf 1495237412451287052) (lf 3514795) (lf 8412634126500250615852)) (node (node (lf 92919941079177) (lf 7305766428382346068006) (lf 92919941079177) (lf 92919941079177)) (lf 14564384981) (lf 6715317487938654404632) (lf 1053941275965571124))) (node (node (node (lf 42334217805837) (lf 1053962166686449754) (lf 42334217805837) (lf 42334217805837)) (lf 1499191) (lf 15772237994) (lf 756690505747988508)) (node (node (lf 5972893705) (lf 7305658325498614562824) (lf 5972893705) (lf 5972893705)) (lf 15235375299) (lf 3293463) (lf 837761896110571560)) (node (node (lf 15235063971) (lf 7010510428015306260502) (lf 15235063971) (lf 15235063971)) (lf 14295916691) (lf 3285391) (lf 8634058105779951190060)) (node (node (lf 90068884478223274941366282) (lf 104465416306736) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 999919527894007962) (lf 756688306724732952) (lf 954863183406465078))) (node (node (node (lf 14161191059) (lf 1044923082332766240) (lf 14161191059) (lf 14161191059)) (lf 450585) (lf 974931) (lf 7822239228152575868956)) (node (node (lf 10537361555) (lf 111059801817096) (lf 10537361555) (lf 10537361555)) (lf 125358554316997) (lf 3178809) (lf 981877084589342760)) (node (node (lf 125905692565667) (lf 7010483408616565243930) (lf 125905692565667) (lf 125905692565667)) (lf 119311307415701) (lf 3391869) (lf 7822257255745224917044)) (node (node (lf 11068316686594672508964) (lf 127556100358206) (lf 11068316686594672508964) (lf 11068316686594672508964)) (lf 7181492323) (lf 7527082313574408159256) (lf 1053942375477198902))) (node (node (node (lf 99516339626131) (lf 1044957167193227358) (lf 99516339626131) (lf 99516339626131)) (lf 499771) (lf 974951) (lf 1026906483793362972)) (node (node (lf 10478020865789331144716) (lf 7305631306099873546252) (lf 10478020865789331144716) (lf 10478020865789331144716)) (lf 7046995977) (lf 3391829) (lf 6863008545114027376684)) (node (node (lf 11275657378) (lf 1044923081863004192) (lf 11275657378) (lf 11275657378)) (lf 9076798002144061571270) (lf 94564845453323) (lf 954862083894837300)) (node (node (lf 3288703017) (lf 1044943972583931974) (lf 3288703017) (lf 3288703017)) (lf 127558718603428) (lf 8633895965198249279512) (lf 8634040108973627719756)))) (node (node (node (node (lf 188423) (lf 981902372954128470) (lf 188423) (lf 188423)) (lf 6863008549520194945170) (lf 15638241449) (lf 1026904284635856920)) (node (node (lf 1253401) (lf 8559964864919107715080) (lf 1253401) (lf 1253401)) (lf 499761) (lf 210014640521278) (lf 8633886966795087544360)) (node (node (lf 2214830105) (lf 7305631310497920057364) (lf 2214830105) (lf 2214830105)) (lf 112713566560397) (lf 3457381) (lf 954857685445673004)) (node (node (lf 97318121808009) (lf 108862791794726) (lf 97318121808009) (lf 97318121808009)) (lf 119311374647448) (lf 8043483061248158040088) (lf 8412553067204515938358))) (node (node (node (lf 13691486349) (lf 125351171489888) (lf 13691486349) (lf 13691486349)) (lf 4228309015) (lf 909415) (lf 7822194192156302082076)) (node (node (lf 119307817394327) (lf 747672312316477448) (lf 119307817394327) (lf 119307817394327)) (lf 5704884293) (lf 3211559) (lf 7896161319033439420456)) (node (node (lf 12013887651) (lf 7969849206241004863510) (lf 12013887651) (lf 12013887651)) (lf 14698569923) (lf 3457393) (lf 1026915279886385196)) (node (node (lf 102266125508770) (lf 118759067680816) (lf 102266125508770) (lf 102266125508770)) (lf 6510338135) (lf 6641602569237720039448) (lf 8412679167994082541622))) (node (node (node (lf 12013756563) (lf 11812118576) (lf 12013756563) (lf 12013756563)) (lf 335897) (lf 13651122103079349665842) (lf 7822257242551085383708)) (node (node (lf 120407060603027) (lf 7010429357724455305228) (lf 120407060603027) (lf 120407060603027)) (lf 1630402) (lf 3473723) (lf 1053934678895755304)) (node (node (lf 125906229469349) (lf 7969732118148251156512) (lf 125906229469349) (lf 125906229469349)) (lf 117112082825364) (lf 3506557) (lf 837768493582991412)) (node (node (lf 11068316686594672459788) (lf 1044939574537420862) (lf 11068316686594672459788) (lf 11068316686594672459788)) (lf 15772442819) (lf 810731502253277208) (lf 954865382429720634))) (node (node (node (lf 117108525703317) (lf 5682227753418909384712) (lf 117108525703317) (lf 117108525703317)) (lf 499765) (lf 7986798647) (lf 6715389554328785485864)) (node (node (lf 88521223348365) (lf 104463000387596) (lf 88521223348365) (lf 88521223348365)) (lf 58829979623499) (lf 3424599) (lf 8043600165833586163756)) (node (node (lf 1384489) (lf 96768029491236) (lf 1384489) (lf 1384489)) (lf 9076798002144061472918) (lf 116555078336523) (lf 8412679166894570913844)) (node (node (lf 1450156) (lf 127557845188696) (lf 1450156) (lf 1450156)) (lf 61029942616135) (lf 918817893713018904) (lf 8634103159368411021388))))) (node (node (node (node (node (lf 286725) (lf 8634040113371674230868) (lf 286725) (lf 286725)) (node (lf 3959857203) (lf 999917871914795096) (lf 3959857203) (lf 3959857203)) (lf 108203214782563847118798886) (lf 8412670144302153367576)) (node (node (lf 954862087250813074) (lf 5903624711100845686792) (lf 954862087250813074) (lf 954862087250813074)) (lf 4094009373) (lf 2023657) (lf 774711501729923112)) (node (node (lf 1319067) (lf 127552744914956) (lf 1319067) (lf 1319067)) (lf 128656552321218) (lf 3473755) (lf 7822257251347178405932)) (node (node (lf 2751782921) (lf 7969849213937586257956) (lf 2751782921) (lf 2751782921)) (lf 6510288983) (lf 6845890567) (lf 981883681659109428))) (node (node (node (lf 1376393) (lf 117654590062678) (lf 1376393) (lf 1376393)) (lf 3557072917) (lf 61030076604459) (lf 1053925882802782232)) (node (node (lf 1677910025) (lf 7969714090555602108424) (lf 1677910025) (lf 1677910025)) (lf 13624713411) (lf 3178761) (lf 8043600163634562908200)) (node (node (lf 10805813401) (lf 7010483406417541988374) (lf 10805813401) (lf 10805813401)) (lf 1728595) (lf 3457383) (lf 963864884700430380)) (node (node (lf 1044931881915957412) (lf 7231979454286396899370) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 1558295504352788506) (lf 6641584554839210524696) (lf 918834385984782390))) (node (node (node (lf 2214731785) (lf 855766400424722454) (lf 2214731785) (lf 2214731785)) (lf 1107989974220161190) (lf 202317522337840) (lf 7822230220953321111580)) (node (node (lf 119307817394313) (lf 7305766411889671651336) (lf 119307817394313) (lf 119307817394313)) (lf 117111747289283) (lf 3391789) (lf 8634031081983163662376)) (node (node (lf 55528357437477) (lf 111060741341206) (lf 55528357437477) (lf 55528357437477)) (lf 12544308436063486623812) (lf 3391859) (lf 7822239241346715402292)) (node (node (lf 26941055131685) (lf 7969876249829001691198) (lf 26941055131685) (lf 26941055131685)) (lf 193520556818520) (lf 7895981166252251250712) (lf 981884781170737206))) (node (node (node (lf 29139004497941) (lf 999903578733396030) (lf 29139004497941) (lf 29139004497941)) (lf 11584825526706189451290) (lf 1859763) (lf 963856088607408156)) (node (node (lf 1286173) (lf 7010456379322219577356) (lf 1286173) (lf 1286173)) (lf 7047012421) (lf 3547567) (lf 7822230229749414133804)) (node (node (lf 1026919682631073957) (lf 104464342564896) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 103367511432038939215052822) (lf 3441023) (lf 918833286473154612)) (node (node (lf 96768634470564) (lf 1044942873072304196) (lf 96768634470564) (lf 96768634470564)) (lf 13134604255219359170596) (lf 7527091320773662916632) (lf 954875277631717452)))) (node (node (node (node (lf 1597587) (lf 8634058127770183745620) (lf 1597587) (lf 1597587)) (lf 12148170915) (lf 7047274597) (lf 963853889584152600)) (node (node (lf 100615582834835) (lf 5903633718300100444168) (lf 100615582834835) (lf 100615582834835)) (lf 516151) (lf 16510681304) (lf 7527082322370501181480)) (node (node (lf 1269911) (lf 7969669061156398088212) (lf 1269911) (lf 1269911)) (lf 1679437) (lf 3408225) (lf 7822338316140471222316)) (node (node (lf 3288670217) (lf 7969786164642314584102) (lf 3288670217) (lf 3288670217)) (lf 53332287332377) (lf 6198808653873847435288) (lf 1053941275965521972))) (node (node (node (lf 352267) (lf 1053959967663243350) (lf 352267) (lf 352267)) (lf 12148162708) (lf 1630361895557480490) (lf 7822176177757792567324)) (node (node (lf 5972893717) (lf 8560027915313891016712) (lf 5972893717) (lf 5972893717)) (lf 14161600707) (lf 3162391) (lf 7822257249148155150376)) (node (node (lf 11208532131) (lf 7969714098252183502870) (lf 11208532131) (lf 11208532131)) (lf 14430150867) (lf 3457387) (lf 981879283209945132)) (node (node (lf 1044931881915941000) (lf 855777395071238186) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 122060489244826) (lf 7822176175558769311768) (lf 8043735279319965663286))) (node (node (node (lf 10134659219) (lf 10738376736) (lf 10134659219) (lf 10134659219)) (lf 9076653868811560468630) (lf 958547) (lf 810733701679185948)) (node (node (lf 972865490711134344) (lf 107761266884616) (lf 972865490711134344) (lf 972865490711134344)) (lf 116561924366530) (lf 3522861) (lf 963862686079828008)) (node (node (lf 99517145063587) (lf 972859990266806294) (lf 99517145063587) (lf 99517145063587)) (lf 12544308436063486509076) (lf 3187075) (lf 8412535051706494795828)) (node (node (lf 24741897609229) (lf 8560199081786545356862) (lf 24741897609229) (lf 24741897609229)) (lf 1859683) (lf 8633850929201975492632) (lf 1053942375477149750))) (node (node (node (lf 86321931657363) (lf 14899126366) (lf 86321931657363) (lf 86321931657363)) (lf 104466155454618) (lf 958549) (lf 1026906483659112476)) (node (node (lf 18143888187405) (lf 6493974566855176880140) (lf 18143888187405) (lf 18143888187405)) (lf 7047012361) (lf 3490125) (lf 8412526040109193527340)) (node (node (lf 88859811084653856798556166) (lf 118757993938976) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 119311441649815) (lf 83569729011723) (lf 8043735278220454035508)) (node (node (lf 3154468903) (lf 13288456262) (lf 3154468903) (lf 3154468903)) (lf 125909316706469) (lf 819738701508034584) (lf 8043744298613848326220)))) (node (node (node (node (lf 1409392645) (lf 1026937270118940756) (lf 1409392645) (lf 1409392645)) (lf 12282388627) (lf 7047258153) (lf 981868288093667352)) (node (node (lf 118209782145171) (lf 82472499068936) (lf 118209782145171) (lf 118209782145171)) (lf 516157) (lf 7449862207) (lf 810740298346299432)) (node (node (lf 1826967) (lf 6493974571253223391252) (lf 1826967) (lf 1826967)) (lf 182524098199564) (lf 3375461) (lf 8633995055385167888428)) (node (node (lf 128104447402149) (lf 7969849215037097885734) (lf 128104447402149) (lf 128104447402149)) (lf 119311441764505) (lf 6862891440528599253016) (lf 7822257256844736544822))) (node (node (node (lf 81000833945388945089052676) (lf 1026940568653824090) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 3691405351) (lf 129207784521898) (lf 8633832917002489233436)) (node (node (lf 84122774184073) (lf 91268592222216) (lf 84122774184073) (lf 84122774184073)) (lf 8338874188302428700867) (lf 3490077) (lf 7822338313941447966760)) (node (node (lf 11476983971) (lf 7969741119849947774998) (lf 11476983971) (lf 11476983971)) (lf 14698602707) (lf 3375473) (lf 1026915279752134700)) (node (node (lf 102815948431523) (lf 7969849220534656024624) (lf 102815948431523) (lf 102815948431523)) (lf 1826911) (lf 8412471985918548705304) (lf 8634031089679745056822))) (node (node (node (lf 10403111059) (lf 87968782860320) (lf 10403111059) (lf 10403111059)) (lf 3691323417) (lf 811091) (lf 8043600157037493141532)) (node (node (lf 12550643867) (lf 118756383326216) (lf 12550643867) (lf 12550643867)) (lf 1630279) (lf 3359035) (lf 8634058103580927934504)) (node (node (lf 125906229436579) (lf 7231844337501482516506) (lf 125906229436579) (lf 125906229436579)) (lf 118761551708356) (lf 3416479) (lf 8043618184630142189620)) (node (node (lf 11068262641749675245580) (lf 12751585342) (lf 11068262641749675245580) (lf 11068262641749675245580)) (lf 15772459235) (lf 7822230218754297856024) (lf 7822338323837052616762))) (node (node (node (lf 117108525670547) (lf 122053643321438) (lf 117108525670547) (lf 117108525670547)) (lf 4094124085) (lf 974935) (lf 8634103132980131954716)) (node (node (lf 10478020867438799912972) (lf 7969732107153134878732) (lf 10478020867438799912972) (lf 10478020867438799912972)) (lf 7047159817) (lf 3424597) (lf 7527091331768779194412)) (node (node (lf 100066833784994) (lf 91270471270436) (lf 100066833784994) (lf 100066833784994)) (lf 8191327264458147414166) (lf 98962892029963) (lf 8634031088580233429044)) (node (node (lf 401453) (lf 118760812511306) (lf 401453) (lf 401453)) (lf 1044961022799544484) (lf 7822338305145354944536) (lf 1026932871938179148)))) (node (node (node (node (lf 319495) (lf 8412697199984778100822) (lf 319495) (lf 319495)) (lf 1482805) (lf 15638233256) (lf 83569729601560)) (node (node (lf 18143619768341) (lf 5903651732698609958920) (lf 18143619768341) (lf 18143619768341)) (lf 499745) (lf 210014103650366) (lf 6863008542915004121128)) (node (node (lf 53328528777241) (lf 7969714097152671875092) (lf 53328528777241) (lf 53328528777241)) (lf 13758972100) (lf 3506533) (lf 8412670155297269645356)) (node (node (lf 128104984289445) (lf 118758396592166) (lf 128104984289445) (lf 128104984289445)) (lf 1794139) (lf 8412417942723020161048) (lf 837769593094619190))) (node (node (node (lf 13691617421) (lf 1053967664244621408) (lf 13691617421) (lf 13691617421)) (lf 3691307031) (lf 7449960551) (lf 774704904660156444)) (node (node (lf 119307280507017) (lf 96766150443016) (lf 119307280507017) (lf 119307280507017)) (lf 6778626117) (lf 3260711) (lf 8043735271623384268840)) (node (node (lf 15235113123) (lf 8191210135125922136086) (lf 15235113123) (lf 15235113123)) (lf 14698569875) (lf 3482023) (lf 8634103141776224976940)) (node (node (lf 128654404575394) (lf 122057602613296) (lf 128654404575394) (lf 128654404575394)) (lf 6376087639) (lf 6715389545532692463640) (lf 963870382661222454))) (node (node (node (lf 14161240211) (lf 972874284387729456) (lf 14161240211) (lf 14161240211)) (lf 1405152774043533336) (lf 2023651) (lf 7896044218846057807900)) (node (node (lf 120409073885339) (lf 7305577262904345001996) (lf 120409073885339) (lf 120409073885339)) (lf 14362927298) (lf 3506491) (lf 1026913080863129640)) (node (node (lf 125906229502117) (lf 7010510433512864399392) (lf 125906229502117) (lf 125906229502117)) (lf 118761551593620) (lf 3539325) (lf 8633913994989921583156)) (node (node (lf 97318390292645) (lf 108864805060676) (lf 97318390292645) (lf 97318390292645)) (lf 15772442787) (lf 8412526029114077249560) (lf 8634031091878768312378))) (node (node (node (lf 117110136316053) (lf 5903588682303826657288) (lf 117110136316053) (lf 117110136316053)) (lf 499757) (lf 7986667575) (lf 7822194198753371848744)) (node (node (lf 87971467575444) (lf 7969849200743446724620) (lf 87971467575444) (lf 87971467575444)) (lf 120410282221763) (lf 3490135) (lf 819749696624312364)) (node (node (lf 2751782949) (lf 7969786163542802956324) (lf 2751782949) (lf 2751782949)) (lf 9076798001593970114710) (lf 117654589980683) (lf 963869283149594676)) (node (node (lf 1450152) (lf 14496415832) (lf 1450152) (lf 1450152)) (lf 61029942616103) (lf 8633995044390051610648) (lf 1053954470105104460))))) (node (node (node (node (node (lf 286739) (lf 981901273442500692) (lf 286739) (lf 286739)) (lf 3959873587) (lf 108203214782563847118569510) (lf 954846690732048408)) (node (node (lf 954862087519248530) (lf 7010429355525432049672) (lf 954862087519248530) (lf 954862087519248530)) (lf 1564735) (lf 2023641) (lf 8633850937998068514856)) (node (node (lf 1319063) (lf 5903633724897170210836) (lf 1319063) (lf 1319063)) (lf 128657491853515) (lf 3490139) (lf 8412553061706957799468)) (node (node (lf 7046766631) (lf 8191210142822503530532) (lf 7046766631) (lf 7046766631)) (lf 53332287348761) (lf 6845890571) (lf 8634058110177997701172))) (node (node (node (lf 11275534473) (lf 1053959967663194198) (lf 11275534473) (lf 11275534473)) (lf 93091568025196665124454420) (lf 1630363545429098570) (lf 6346436651858344083484)) (node (node (lf 5972893719) (lf 8191075019440519381000) (lf 5972893719) (lf 5972893719)) (lf 14161584323) (lf 3227913) (lf 819747497601056808)) (node (node (lf 10805805208) (lf 7231844335302459260950) (lf 10805805208) (lf 10805805208)) (lf 5839167571) (lf 3359083) (lf 8412679162496524402732)) (node (node (lf 8560081976655523119240) (lf 104465013653546) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 12765570287405265141786) (lf 6715371531134182948888) (lf 8412634131997808754742))) (node (node (node (lf 3288473609) (lf 10335723546) (lf 3288473609) (lf 3288473609)) (lf 1107989974220161174) (lf 24696913968) (lf 8043591149838238384156)) (node (node (lf 720660063086346376) (lf 104462731952136) (lf 720660063086346376) (lf 720660063086346376)) (lf 125907840311491) (lf 3440941) (lf 8043744278822639026216)) (node (node (lf 55528894308389) (lf 118757322850326) (lf 55528894308389) (lf 55528894308389)) (lf 12544308436063486623764) (lf 3424627) (lf 7896026217641687826484)) (node (node (lf 33538393350187) (lf 8560172060188781084734) (lf 33538393350187) (lf 33538393350187)) (lf 1585320401457315872) (lf 8043555118842196099096) (lf 8634058111277509328950))) (node (node (node (lf 46731190542357) (lf 999907976779907142) (lf 46731190542357) (lf 46731190542357)) (lf 105015911276715) (lf 1728691) (lf 963856089010061340)) (node (node (lf 18143888236565) (lf 7231817308207136849932) (lf 18143888236565) (lf 18143888236565)) (lf 4765294601) (lf 3408201) (lf 7896017206044386557996)) (node (node (lf 1368103) (lf 7969849211738563002400) (lf 1368103) (lf 1368103)) (lf 119311441748119) (lf 3473791) (lf 8412634130898297126964)) (node (node (lf 95119165653132) (lf 118760544075846) (lf 95119165653132) (lf 95119165653132)) (lf 13134604253569890156580) (lf 7822239225953552613400) (lf 8412670172889455689804)))) (node (node (node (node (lf 1597603) (lf 1026937269984690260) (lf 1597603) (lf 1597603)) (lf 12148170899) (lf 860263) (lf 8412679151501408124952)) (node (node (lf 12282175639) (lf 7010438362724686807048) (lf 12282175639) (lf 12282175639)) (lf 4228341815) (lf 958525) (lf 7822230227550390878248)) (node (node (lf 1564827) (lf 7010456383720266088468) (lf 1564827) (lf 1564827)) (lf 42336231399437) (lf 3473761) (lf 7896125292435443646508)) (node (node (lf 7046832169) (lf 8560081975002093977638) (lf 7046832169) (lf 7046832169)) (lf 5973385241) (lf 6346382606463792283672) (lf 1026919677932896308))) (node (node (node (lf 614411) (lf 1026940568519573594) (lf 614411) (lf 614411)) (lf 99517749035156) (lf 15772434634) (lf 7895963154052764991516)) (node (node (lf 2214797321) (lf 6494001586253917896712) (lf 2214797321) (lf 2214797321)) (lf 15235342531) (lf 3211543) (lf 7896044225443127574568)) (node (node (lf 11476967587) (lf 8191075027137100775446) (lf 11476967587) (lf 11476967587)) (lf 14698586323) (lf 3506539) (lf 8412697176895033917484)) (node (node (lf 1400875) (lf 118758665027626) (lf 1400875) (lf 1400875)) (lf 122060489179290) (lf 7895963151853741735960) (lf 954863183003811894))) (node (node (node (lf 10403094675) (lf 972865488294707232) (lf 10403094675) (lf 10403094675)) (lf 450613) (lf 958515) (lf 8633886960198017777692)) (node (node (lf 1269787) (lf 108860778528776) (lf 1269787) (lf 1269787)) (lf 125358017388738) (lf 3424565) (lf 981877084186689576)) (node (node (lf 125905424130211) (lf 1044917584304865302) (lf 125905424130211) (lf 125905424130211)) (lf 119311307530437) (lf 3219847) (lf 819754095073476660)) (node (node (lf 33538393350181) (lf 118760007204926) (lf 33538393350181) (lf 33538393350181)) (lf 6913040483) (lf 6715425574329711493144) (lf 1026920777444524086))) (node (node (node (lf 99516071190675) (lf 958574) (lf 99516071190675) (lf 99516071190675)) (lf 104466155389082) (lf 958517) (lf 85768752857116)) (node (node (lf 10478020867438799962132) (lf 7010483400919983849484) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 7047159877) (lf 3539277) (lf 810742497772208172)) (node (node (lf 100616656707747) (lf 127554087092256) (lf 100616656707747) (lf 100616656707747)) (lf 135804250415255) (lf 85768752300043) (lf 954862083492184116)) (node (node (lf 1450033) (lf 972886378545872966) (lf 1450033) (lf 1450033)) (lf 128108474179749) (lf 8412535036313332006936) (lf 963882476886474828)))) (node (node (node (node (lf 2483134469) (lf 8634103163766457532500) (lf 2483134469) (lf 2483134469)) (lf 12550824099) (lf 7047258153) (lf 8412697165899917639704)) (node (node (lf 14429905047) (lf 7969669054559328321544) (lf 14429905047) (lf 14429905047)) (lf 516145) (lf 210014640652382) (lf 8412526037910170271784)) (node (node (lf 1827007) (lf 7010483405318030360596) (lf 1827007) (lf 1827007)) (lf 1495237412451287052) (lf 3391845) (lf 7896161321232462676012)) (node (node (lf 128104984289447) (lf 8191210143922015158310) (lf 128104984289447) (lf 128104984289447)) (lf 14564384921) (lf 7822122132363240767512) (lf 8043618185729653817398))) (node (node (node (lf 112711552966797) (lf 8634103167064992415834) (lf 112711552966797) (lf 112711552966797)) (lf 3691405335) (lf 7449960551) (lf 6641602571436743295004)) (node (node (lf 119307280507029) (lf 7969741112153366380552) (lf 119307280507029) (lf 119307280507029)) (lf 1613893) (lf 3522845) (lf 8043699242826365239336)) (node (node (lf 12013854883) (lf 747680008897871894) (lf 12013854883) (lf 12013854883)) (lf 14430134467) (lf 3408241) (lf 94564845879340)) (node (node (lf 129204227498147) (lf 107763951239216) (lf 129204227498147) (lf 129204227498147)) (lf 53332690034775) (lf 756688307127386136) (lf 8043744286519220420662))) (node (node (node (lf 12013723795) (lf 855775196517744678) (lf 12013723795) (lf 12013723795)) (lf 434217) (lf 811059) (lf 819740900531290140)) (node (node (lf 14698127515) (lf 122054918258696) (lf 14698127515) (lf 14698127515)) (lf 6912925767) (lf 3391803) (lf 1026913080728879144)) (node (node (lf 99517413531813) (lf 7305631313796454940698) (lf 99517413531813) (lf 99517413531813)) (lf 118761551708308) (lf 3441021) (lf 837768493180338228)) (node (node (lf 11068316686594672508940) (lf 8191327250706466537534) (lf 11068316686594672508940) (lf 11068316686594672508940)) (lf 15369789635) (lf 7896017195049270280216) (lf 8412634134196832010298))) (node (node (node (lf 117110136283283) (lf 127551201460328) (lf 117110136283283) (lf 117110136283283)) (lf 4094124077) (lf 974903) (lf 1053928081826037788)) (node (node (lf 88521223397525) (lf 7969759128750899150860) (lf 88521223397525) (lf 88521223397525)) (lf 1477237858288304136) (lf 3473749) (lf 7822239236948668891180)) (node (node (lf 12215189671) (lf 7969759141945038684196) (lf 12215189671) (lf 12215189671)) (lf 9076798002144061571222) (lf 102261426962443) (lf 8043744285419708792884)) (node (node (lf 401449) (lf 122059347443786) (lf 401449) (lf 401449)) (lf 125909249589412) (lf 7896125281440327368728) (lf 112157031923788)))) (node (node (node (node (lf 79790579942186610048679940) (lf 981902373356781654) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 3557187621) (lf 1925227) (lf 1053925882802733080)) (node (node (lf 1677910037) (lf 7010483398720960593928) (lf 1677910037) (lf 1677910037)) (lf 401441) (lf 3162371) (lf 7527091329569755938856)) (node (node (lf 6509830173) (lf 118757188632596) (lf 6509830173) (lf 6509830173)) (lf 13758972044) (lf 3539301) (lf 954857685848326188)) (node (node (lf 128104447385737) (lf 127554489745446) (lf 128104447385737) (lf 128104447385737)) (lf 1558297154224275530) (lf 702645111598841880) (lf 7822338321638029361206))) (node (node (node (lf 112161730035853) (lf 128649974825056) (lf 112161730035853) (lf 112161730035853)) (lf 7986405415) (lf 24696963176) (lf 8633850931400998748188)) (node (node (lf 88520954912905) (lf 7969786148149640167432) (lf 88520954912905) (lf 88520954912905)) (lf 6778691653) (lf 3309863) (lf 954855486422417448)) (node (node (lf 8338730055520019054755) (lf 855766399954960406) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 8043744303020015894674) (lf 3506545) (lf 1053936877919060012)) (node (node (lf 1053944578930204834) (lf 972874283917967408) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 14967070935) (lf 6862963498122637312024) (lf 8634040096878999814198))) (node (node (node (lf 7748434236364146507923) (lf 999895882152001584) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11584834534455804051498) (lf 2023635) (lf 954848889352650780)) (node (node (lf 14698373275) (lf 81373255860236) (lf 14698373275) (lf 14698373275)) (lf 1753287) (lf 3522875) (lf 6715425585324827770924)) (node (node (lf 810742502202319010) (lf 91270202834976) (lf 810742502202319010) (lf 810742502202319010)) (lf 52232775720983) (lf 3359103) (lf 7822338320538517733428)) (node (node (lf 97318390292621) (lf 118760409858116) (lf 97318390292621) (lf 97318390292621)) (lf 1053967672365564066) (lf 810731502655930392) (lf 1026922976333529146))) (node (node (node (lf 117110136348821) (lf 76974940848136) (lf 117110136348821) (lf 117110136348821)) (lf 499741) (lf 2023639) (lf 7895981175048344272936)) (node (node (lf 87971467575436) (lf 8191210129628363997196) (lf 87971467575436) (lf 87971467575436)) (lf 129206375243971) (lf 3359067) (lf 819749697026965548)) (node (node (lf 22542605918217) (lf 8560081973902582349860) (lf 22542605918217) (lf 22542605918217)) (lf 1777753) (lf 119853613269003) (lf 8634040095779488186420)) (node (node (lf 11879678120) (lf 127558247841886) (lf 11879678120) (lf 11879678120)) (lf 57731273252903) (lf 7896161310237346398232) (lf 963886874932985940))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 8412697198885266473044) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 12282405043) (lf 1908841) (lf 8634031073187070640152)) (node (node (lf 954862087519273109) (lf 81372987424776) (lf 954862087519273109) (lf 954862087519273109)) (lf 4228341815) (lf 16577798361) (lf 6715425583125804515368)) (node (node (lf 1564833) (lf 7010438369321756573716) (lf 1564833) (lf 1564833)) (lf 1053962173263995074) (lf 3318163) (lf 837764095536480300)) (node (node (lf 3288670245) (lf 7969876235535350530084) (lf 3288670245) (lf 3288670245)) (lf 5973401625) (lf 125351171489803) (lf 1026919677798645812))) (node (node (node (lf 106507) (lf 1026938369630568534) (lf 106507) (lf 106507)) (lf 99517816152213) (lf 1630363545429098538) (lf 6641584557038233780252)) (node (node (lf 2214797333) (lf 8560009900915381501960) (lf 2214797333) (lf 2214797333)) (lf 15235326147) (lf 3293449) (lf 8412535045109425029160)) (node (node (lf 2886000675) (lf 7305631311597431685142) (lf 2886000675) (lf 2886000675)) (lf 6107603027) (lf 3391851) (lf 963864885103083564)) (node (node (lf 1044928033423917192) (lf 7969849217236121141290) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 120410684874907) (lf 6862945483724127797272) (lf 918834386387435574))) (node (node (node (lf 1543675923) (lf 84670247976986) (lf 1543675923) (lf 1543675923)) (lf 1107986125593821334) (lf 974965) (lf 810733701276532764)) (node (node (lf 972865490711134356) (lf 7969849198544423469064) (lf 972865490711134356) (lf 972865490711134356)) (lf 125908377182403) (lf 3457325) (lf 963862685677174824)) (node (node (lf 55528894341157) (lf 122055857782806) (lf 55528894341157) (lf 55528894341157)) (lf 102762974708232082422267924) (lf 3252619) (lf 8043600170231632674868)) (node (node (lf 26941055131661) (lf 108864402407486) (lf 26941055131661) (lf 26941055131661)) (lf 193520556818464) (lf 774702705234247704) (lf 1026920777310273590))) (node (node (node (lf 46732801155093) (lf 999910175803162698) (lf 46732801155093) (lf 46732801155093)) (lf 102816351084699) (lf 135255098540210) (lf 8634040082585348653084)) (node (node (lf 18143888236557) (lf 7305604284502109274124) (lf 18143888236557) (lf 18143888236557)) (lf 7047159879) (lf 3375437) (lf 8043591158634331406380)) (node (node (lf 56628540153895) (lf 8191210140623480274976) (lf 56628540153895) (lf 56628540153895)) (lf 122610110881991) (lf 3506559) (lf 918833286875807796)) (node (node (lf 96768634421388) (lf 122059079008326) (lf 96768634421388) (lf 96768634421388)) (lf 13134604255219358924836) (lf 7896026202248525037592) (lf 954875278034370636)))) (node (node (node (node (lf 13020446866) (lf 116555078434900) (lf 13020446866) (lf 13020446866)) (lf 12550856883) (lf 7047274537) (lf 963853889986805784)) (node (node (lf 14429659287) (lf 7231799291609604079624) (lf 14429659287) (lf 14429659287)) (lf 12819325111) (lf 25502318652) (lf 7896017203845363302440)) (node (node (lf 1826971) (lf 7231817312605183361044) (lf 1826971) (lf 1826971)) (lf 182524098199620) (lf 3490145) (lf 918828888426643500)) (node (node (lf 7046766601) (lf 7231979452087373643814) (lf 7046766601) (lf 7046766601)) (lf 6510288921) (lf 6641530511643681980440) (lf 8634103146174271488052))) (node (node (node (lf 1155085) (lf 119853613318234) (lf 1155085) (lf 1155085)) (lf 12148048020) (lf 15772434602) (lf 8043537106642709839900)) (node (node (lf 5972959257) (lf 7010510420318724866056) (lf 5972959257) (lf 5972959257)) (lf 14161633475) (lf 3277079) (lf 8043618178033072422952)) (node (node (lf 12013838499) (lf 8560009908611962896406) (lf 12013838499) (lf 12013838499)) (lf 14295916739) (lf 3539307) (lf 981879283612598316)) (node (node (lf 58827831877675) (lf 7231979457584931782704) (lf 58827831877675) (lf 58827831877675)) (lf 120410617757850) (lf 8043537104443686584344) (lf 8412670160794827784246))) (node (node (node (lf 12013707411) (lf 999887086058979360) (lf 12013707411) (lf 12013707411)) (lf 450601) (lf 974947) (lf 6863008536317934354460)) (node (node (lf 50031738724379) (lf 891787500392595464) (lf 50031738724379) (lf 50031738724379)) (lf 125358554259650) (lf 3522869) (lf 8412697174696010661928)) (node (node (lf 99517413499043) (lf 6493974574551758274586) (lf 99517413499043) (lf 99517413499043)) (lf 117112149942421) (lf 3375485) (lf 8633895980591412068404)) (node (node (lf 26941055082509) (lf 122058542137406) (lf 26941055082509) (lf 26941055082509)) (lf 7181475939) (lf 6862999526919656341528) (lf 8634103147273783115830))) (node (node (node (lf 117108257235091) (lf 999917872384557144) (lf 117108257235091) (lf 117108257235091)) (lf 102816283967642) (lf 2023543) (lf 1053928081825988636)) (node (node (lf 10478020867438799962124) (lf 7231844329804901122060) (lf 10478020867438799962124) (lf 10478020867438799962124)) (lf 5973254153) (lf 3375445) (lf 8633886968994110799916)) (node (node (lf 100066833784994) (lf 10738319392) (lf 100066833784994) (lf 100066833784994)) (lf 122609976533143) (lf 92365822165003) (lf 8412670159695316156468)) (node (node (lf 3288703017) (lf 999907976310145094) (lf 3288703017) (lf 3288703017)) (lf 127558718603460) (lf 819738701910687768) (lf 8412679180088710447180)))) (node (node (node (node (lf 73735) (lf 1053958868151615572) (lf 73735) (lf 73735)) (lf 12550824083) (lf 860201) (lf 8634058094784834912280)) (node (node (lf 963870386017198226) (lf 8191029983444245594120) (lf 963870386017198226) (lf 963870386017198226)) (lf 516129) (lf 210014640652350) (lf 810740298748952616)) (node (node (lf 1318945) (lf 7231844334202947633172) (lf 1318945) (lf 1318945)) (lf 182524098150412) (lf 3424613) (lf 8043735273822407524396)) (node (node (lf 128104447402121) (lf 107763280150566) (lf 128104447402121) (lf 128104447402121)) (lf 14564368537) (lf 7895909108658213191704) (lf 837769592691966006))) (node (node (node (lf 11544002701) (lf 1053962166686498906) (lf 11544002701) (lf 11544002701)) (lf 4228309031) (lf 909419) (lf 6862963500321660567580)) (node (node (lf 88520954929289) (lf 8560036922513145774088) (lf 88520954929289) (lf 88520954929289)) (lf 5704818755) (lf 3244321) (lf 8412634124301227360296)) (node (node (lf 15235080355) (lf 7305766419586253045782) (lf 15235080355) (lf 15235080355)) (lf 14430134419) (lf 3441009) (lf 1053936877919010860)) (node (node (lf 129205167038635) (lf 7969876242132420296752) (lf 129205167038635) (lf 129205167038635)) (lf 6510338139) (lf 8633832914803465977880) (lf 963870382258569270))) (node (node (node (lf 14161207443) (lf 855777395541000234) (lf 14161207443) (lf 14161207443)) (lf 434201) (lf 679987) (lf 8633895967397272535068)) (node (node (lf 102814874558611) (lf 127552476479496) (lf 102814874558611) (lf 102814874558611)) (lf 14362927298) (lf 3440955) (lf 92365822623784)) (node (node (lf 125905692598437) (lf 8191210137324945391642) (lf 125905692598437) (lf 125905692598437)) (lf 972894631594852500) (lf 3473789) (lf 8412553066105004310580)) (node (node (lf 11068316684945203691532) (lf 972881980499361854) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 15369789603) (lf 8043591147639215128600) (lf 8412670162993851039802))) (node (node (node (lf 99516339658901) (lf 5460866824533992112136) (lf 99516339658901) (lf 99516339658901)) (lf 4094124061) (lf 7986798679) (lf 6641602578033813061672)) (node (node (lf 86322065875085) (lf 7969786150348663422988) (lf 86322065875085) (lf 86322065875085)) (lf 1663051) (lf 3490133) (lf 7896026213243641315372)) (node (node (lf 12215181474) (lf 8191120070829955956772) (lf 12215181474) (lf 12215181474)) (lf 9076770979996205891734) (lf 112157031759883) (lf 963869282746941492)) (node (node (lf 11879678120) (lf 122060286967896) (lf 11879678120) (lf 11879678120)) (lf 127558718357668) (lf 8412634115505134338072) (lf 1026932872072429644)))) (node (node (node (node (lf 11275534473) (lf 8634058128869695373398) (lf 11275534473) (lf 11275534473)) (lf 3557187605) (lf 61030076801099) (lf 1026904284770107416)) (node (node (lf 18143619768329) (lf 7231844327605877866504) (lf 18143619768329) (lf 18143619768329)) (lf 1441185969645944864) (lf 3195139) (lf 7822239234749645635624)) (node (node (lf 6509830169) (lf 1044916484793237524) (lf 6509830169) (lf 6509830169)) (lf 112713499443340) (lf 3359079) (lf 8634031084182186917932)) (node (node (lf 128104984289417) (lf 972868786359828518) (lf 128104984289417) (lf 128104984289417)) (lf 1558297154224275482) (lf 8633778871607937433624) (lf 7896125297933001785398))) (node (node (node (lf 1140957193) (lf 1053967664244637796) (lf 1140957193) (lf 1140957193)) (lf 7986405399) (lf 202317522337840) (lf 6715425576528734748700)) (node (node (lf 119307817394325) (lf 8560081958509419560968) (lf 119307817394325) (lf 119307817394325)) (lf 5704818693) (lf 3195179) (lf 8412670153098246389800)) (node (node (lf 1351717) (lf 107762206408726) (lf 1351717) (lf 1351717)) (lf 1744981) (lf 3539313) (lf 6863008549512073887796)) (node (node (lf 128655344099490) (lf 7305793463174249873470) (lf 128655344099490) (lf 128655344099490)) (lf 14967062742) (lf 7527046284777389129752) (lf 981884780768084022))) (node (node (node (lf 1220629) (lf 96764875882544) (lf 1220629) (lf 1220629)) (lf 11584834534455804051482) (lf 2023603) (lf 8412670146501176623132)) (node (node (lf 120409073868947) (lf 82472767504396) (lf 120409073868947) (lf 120409073868947)) (lf 14362927298) (lf 3408193) (lf 6862999537914772619308)) (node (node (lf 1026915284316102818) (lf 7969786161343779700768) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 47834326425623) (lf 3383707) (lf 7896125296833490157620)) (node (node (lf 95119232770189) (lf 122058944790596) (lf 95119232770189) (lf 95119232770189)) (lf 1876069) (lf 8633886957998994522136) (lf 1026922976467779642))) (node (node (node (lf 810733705035423890) (lf 5534689829625983565832) (lf 810733705035423890) (lf 810733705035423890)) (lf 4094074925) (lf 2023607) (lf 8043555127638289121320)) (node (node (lf 86321998758028) (lf 7969876222341210996748) (lf 86321998758028) (lf 86321998758028)) (lf 129207314784459) (lf 3391835) (lf 8633895976193365557292)) (node (node (lf 3288670247) (lf 7231979450987862016036) (lf 3288670247) (lf 3288670247)) (lf 53332287348821) (lf 125351037239303) (lf 981883681256456244)) (node (node (lf 1466419) (lf 14899069022) (lf 1466419) (lf 1466419)) (lf 61029808365607) (lf 8043735262827291246616) (lf 8412679184486756958292))))))
set_option maxRecDepth 524288 in
private def p21260 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x12d427480f0935b0a0c13f891c81e303c42c28a7f04f224762b6807d0ae503c602f8029004e03c42b6807d0ae611b425341d395c62b642bc85850712074c57582b90aee0c8401a856d005626b448e81df00d22b4a575cad90af21614574c38913b9074e56c857908d615c40e9858715cf09ec572c1f3082215be2538429894211120e9cad90af215c4235842915ca074c57183ee83a7009c0158407083215bc0f8844503a6130c29a4ae5805a00ac1e583d30b1210ac29784cb0a752b8e56c85790b0a0e240138ae313e60c6448049f3805a27ca571cad915c315e42c28389005a0b2c15189f295bf0a8c1654429805a00ac09f8adf07e20f4c2c4827b086e10a256fc13f083215bc0a08ad295bb118c1fa4adb89ee154256ccad50afa0d541958a970af613fc1dd850b15b20f0c2c24ad98706161256bc3b707892b56196835495a708bc2b94ad189e214541f0845306850e961dd83a4959f0cb41ac4acd82b608b2565c20904592b2613f82750ae629742ba4311805a009c54b8359056a0b241888576885315042928428958f12041bd4ac5840e2ad2561c48104892b06253852b08552afe23083ef054a0b2a55ec32b06a92aee06d8ab985fe0eba55bc2c907e92ad6240809104892ace13e856c9563056c51b4aaf84122ab60db826e955710dc2144aa987a610b2553c28904c12a9617f83a8954712cc2a84aa18a0215f41918333068a15ec54fc4f107722a7628583c29537036c1d54a9987ae003a1d0c3b707412a5e014802d06460cb41d1857c8a0300a40168a7b064e140454ac4f306892a4e21585889523055451c4a8f87ae0f540074a8d865a0ea2545c07d04592a260db842e950f06dc1344a85841209a2541c02d004e0c4a540c07d045d29fe014802704fa04740774a7d879e10aa53dc327074529e619983a8945f119c517800f07aa058253bc16302be082c115454387b6150a539c2ad0556119a51cc207045128161e983ee8d370204043804f045112962a682ce82431294090464f840609722afc5050739156e26985408ab300341664557945e057a2aac14b001d154e097815c8a9f28bc0b044af89c2123a024c00900aa08ac0b0401b803612bc024454d854e0a9423344a3802e128c024454b8362125205ec0bd003d15262a885458a1e0f0a124c30f09d61542120c24108be09220f5c2a905b1049e2038a38803b07ac0934017802e00721f2c46907c900ce0138032844b11b4112434788d60d1a1a5c46b06950d262358348868b11ac1a2434388d60d0a29dc27b14090f9e23483e687c311a41f043e388d20f8a290c5490a89145e2a4852089f3152427c45118a92145a271c5530a9d130e2a984c2893b152c24e44e189c6138226ec4e309b9133e27184ce8997138c26544b589c612d2287c5110a1d1416288850489f7144427d44f78a2213da275c51109d512ce28884b28a5714ec29545238a76148a274c53b09d1146629d851888b3157c22c45258abe149228fc55f0a3d001e2a68006891f156c24745518ab2123a2a7c551091d15062a7848e894f155c247449f8aaa123a22cc54108b1001e24f8006893b1274003401b8036129a024c0490113006404442d785520b5a2a1c3d9001d131e29d84c683030f4c219417d830201140be40018476000204dc3b90e41011e023809b0111141e095815e897b103452344b18516193a253c1eb14e505f6051800082d3154c2a18458800b0a2434d4003802e05f4008801c8003005c0008507097a05a4002800314ed000600b84a70962000250ec1df025a05721dac329076a0e7a2aec83305f21fda125c10d049513562a984d48a8f151c03180670cc1151e30380690b3d14c62b084ff8aa613fa278c55309e112de23983b90931129625b85470949134e2af84d2897f11642478a1d0a8112e624c81b1891e28742ae416b9426144a093c02b0036049c0b581b10972153425f44bb8c76192c0a3867082d7049c0b54001803a000404444ab8a9612aa257c4af0a6212ea53bc089003a128e255854b094529d62b085278aa6149a539c12702d129c6095816e94df04ac0b84a6d8aca14e621f84a1894214e209bc00d02b904d609a813708cd29ae048824694d301dc533c2070455295e24783c714ae1542532ca2f001d297e195839114bd298e23a849894c301dc52e4a5f80fa0d5252ec2090455296e1e18a5989e2295e2a9850a94ab0cac1c98a3180f20d52266c48f14621332529c20900f608aa4f5c43905aa27aa528c38305aa27b22a2c54508b113ce2a484f2949f13bc27ec55f09f92936135826d042a06ea525c54909990f76004800b07b92926164831a948f1254522c43d0aba157c2994a4388d60e0419283429483002c16548ff91fe073c4db412f825e04b41374a3f84de28f609681ba94770aa41844a3991a6235c17388cc946f08241144a3588d20f9c519c48f0a2e28c62a48554945f04bc0988466945b11f41df4a2b876e0f1a514c0c30041289e0258080833306640114379833a008a1b9c37908ba0dca512c2a105b1288e19a833708ca08a4510c153001d287e24784fd143b157c2a74a1b85f210a228ac5530a2928660e88a17891e131c29d8556942b0be41d14a138abe1572508c32f0662003a507c1f3088928361028287141709c412e4a09826605da503c3b506520e72502c1f303a1) (ReplayFast.packedGroup 6 0xeac232826e9663051c0eb4b2f81b62c82189c4a709d20c4a596ca1703a92cae1078242965311cc24a4b2788ca091a592c20904d513ae13884ea90ff13c41a242f3858215ca055c0ab10fd049e179812691a3235c179c8d105e52c8e1f3893d087d057e096815e96430cb41d54b1f826606ea58ec3d905fa10b2582c2a31606081c5824b1b825605da485c1b703c513261e684d908721322444c8890146242a58cc279040212fa58bc32706852c562788b138a160f222b8c571079101064ed82f113d100ce0758041006504861f7809f88c20d6200bc09f0242005a506c1af1419255621c840091e310e4145857891a30ba417589f890fb12042c4430d91a20c3443e40038242000a179c9e505e627a2473c2e31195226e230845b06ed220e1e683e0910322044aa80e911e1220607580e511cd21ee17f842c90f300d4190487790f2220c43b80e7110121e643c887b01d2226a43cc0eb01ca21e2588c14707cd2c3e1928342911702944454b0d814221fa585c88b013a220a482c0ad0152028c4824b098a0214224cac28b132907de2a2856683b7076c0fb4add82b62b741144b07912602844504b0586a6020a581c33516030ac42334aff8546003a57ec4a70a56109257dc5bb0062164257cc32b15ef12042334af5865e0b32579c2bd15e30f3c1f04aef81221204576c333075207ac1bd4aeb876e2bac2298451084a29d424a4aeb876e140c5584ae387121044570c2bd15a10d06229834107c92b7e17f831e95b72b7c1f74ad3894e13a418b4ac989020dc2559c20d00ea08b2558c3b707392abe21a83d108492a9e0f6843e927b144429b4935927a08dc49a4aa188d6081246fc8df061a24fa4cac93b0476265254bc57107892a4e509849695070a342ad4a7f88a608bc02f8348943b13dc1a149f3822e03f2102c205051a16124d5c2cd06b12636231822892a3017c07f4933879e0f8a48ec38b121b0c9c1a24901894e128421e45398a72129a476c4a711d314641f048e38362125a2c2c2750b092386253884589421102420c8451082245407488ec908b21144a848d9876e0e7a45fc5210ac522de54a849e908f2b6c1a14845921a03ac471484181ca039c46c46b3826605c232cc6bf05761aca2c4c09106560ddc51283528b0f10ec27185610af116160d7854109a6097209cc1390276119a2bec467027609ba2bdc02b061115e623884968aef15dc45f8183131915de0c6817f031622da2bac333153515ce1e783e48a6314c41cf45718a1e15421b3c36705b915b62138285035a09a2281c5050ace140c2958437084a15ae22784948ab706bc21b89aa8a5b00d4080450194261252275c27d0cb1136e11c893289b30f341f144d7864a0dfc1a244c98806147c2894181864a0602262c37f089b0ee425b8449878a074e287856683030dfc25b834509e6158a078c28b14c503be03b822a80570ccc1d5402783a615b413e8026805310dc24b40278052009c2964029898a00ac013c1810966009c0e9856d005203bc287837d0b0a046c2b5839501e1098e14284b681e315ec016c3b9078500ae26285510992136c016802b08922a4c2628029004e00ac234846b089a11b42c3857904c615cc1e98575041203c409f815b03ae15c2078c22d07ea0d4407844c59566074e0e98180898311841f741d383a615f42c2837d005200b41db83a104c313fc54e41d38052009c0e984c10b0e11a40c0848904c215d406d8501082223a2130c029005609c4144855b04c113060e9802d004e00ac27584d70ae207cc0ea84c5098213cc2928aab0b120f4c0c0805f06fa12241f782b506a20d2c2bc44d789d6074c02f84d70aee15d226bc585005200b4015828904c2135c26c84dd09e614ac2b48aab096e16242bd83d303020df4244839107de15e415a834a8aef074c2808029004e036c42080db03a600a401680270056140447081b715a6129a275c27b04e209e42b88575156215ca273c32d06a50c461c88ad483a7074c06a80fe83a700a4016802b062215c401a85771506139c2698525155616240e980db0aea09c45534311804e00ac56481f303aa130426484cb09fa13ac247846908d6161c18885788a0300a4016802b01ee074c2c48aab086e14b429584eb150615dc01a8571108e09ec25341d383a60bfc1d784610859074e014802d004e15dc18984eb03a621142a841d383a609ec2b841d384e209e42ba8aaf0ae50606016802b03a6017c0788585123a15e41c48aa10a0215f4480850b09e2149c1a2834b15560c9415e82b90b1215ec2c3857707a611f41fa83ef05fe119c20c831f0302089c50e49018b0a24742bc81d300be0e24280857d1542009c1e483c3023a0ecc2b683ab01ee240248ec58501e20d4c196832b152e15f42bd84ff076e0e0c54e43158a2214a2078c58501e227cc2bc82c90b0e0c542b882b503a6104448e84690aa228d427184b3027e14d453f84450ada07b456cc03503cd247613c827d123927ce07882b503a6017c016802b0b0a0e24280834b13e615f427a82ff15a714ac5558588862b074c07883150af209ec15a81d300be161423589ad871213b656d834a862b0ad402f82c9135a161c23483150ae601f42b68585154629fa25ac13f04510c56013802b028e075c2628a4b0a22089422a83e481e30ad4013802d0aee074c570831509da)) (q (ReplayFast.packedGroup 6 0x37c3d9846d09c614d42a884b30a82284c24f84f30a8e135c33380ed019a15ec4158c0f0e51199e31e86750cce07cc21c833308fa10fc5bf84070cae0fdc1078a2e8a8f01a42a3867508722d945bf83b90cae2bbc3334c1f8056307606680ec8f6711b42a08551102e284c259843916ca0ee4401802b019a19840768b7f0a8e2bbc3d94c1b8abe30645ff846d09c614d406f883d08721cdc0f9824d087e1f2c203820f08fe0fbc1fb8461145d30662af8c17966a2ef459d455f8622157a60ac46d0e3e2e2c13f81b08abf304c2af4bb1841e11fc5d84c1385ee09e4236854109c6284c27e853517162e1c5af8837181f10e4601c1f308812e2e4058c09102d157e51d846d05ee20444188737064e09fc2af849f0a82209427984fd14f603345bd847d06e20df41ca834500ce18725bdc46108ca27be51f83f4862327bc597832d075603346018b7b17160ad45ff8311181d304620881471469303e31e8673082230165888515176b14d45074b7b980627bc5978bff0e6e20ec0a3841116f60ad458885130a3a147c26782570c3a0e5c56a805f044a115410087cb176a287c41e4c0397162e3616482a306052e2e4f78b7b865a2cbc1d5832d1719287e16a8954940f11c421c840d0772291a4f7ca07056a27bc51d82f7171630145bd8279143e20d440f841107720e0c4fe848913ed287e2368a1f093e114c194851110521ca40a383e497170ad439b883b1647051c20881f3164610e441e4a0793de28ec5038c0506a62e2c41a8b7b103e0ee42398411148e10e441b4b8b86fa0edc23682790a91281e51d846d05ee20c439b827f180a300a4f7c9ef05920a8c18349ef94760bdc4f78b8b060e0abc2368a070e622dec606c27f181720dc40f85018a8211c421c83b90a01281e23682790a82284c27e8a0716f620ac604c3b716c92e2e4f78a3b08da2e2c398827f106e15042388439142612541dc881f180f0cac5bd4b8b947630141ac805f171609fc6034b8b96f61cf45c58728980f11b42a084fd093e292c17b8ab108ae089409f8be3156d3016197830898072dec412855f865215441dd855e93df20f44188a3b087227bc1a98be3180312241f749ef907a0cac4f7882497c70ac4184461180f20d6a131ca1304c50c462368551096603b45f1846d0aa212cc08e80ed152e017c03183b915aa0c441cb861097ff0a0413f863c97270edc5c94bfd8046032a5fdc147028a1a025bdc39116f52fe61dc8af297ef292c22a822497632ec41344bf5876e03c250fca1f15611bb613d86ec97e709ec3744bf184f62efa0ddc1bb04dd2fbe1078af897db0334176c28504d90b9e17682e713b52fae1dd882097cf0cb45f34be987ae05341f84be786a62f9615182cc97c70df402f8ad494eb10ec5578a750af12f861dd8af297bf083c23f846694a31c6438e8a510e292d665ac81ba97bb09343d64af3955e29d45e74a1d95e6287428d4bdb84fa09ec31a4b8788d61cc45c3873697b311ac41a873b10762d7c13f8a1e96b30f5c5ac4bd787120af41a14bd580be08925e9c2a3059d2f4614b83c4979f10ec2388494979b0c9c423421f843e12fa5e5c27b0aa12f26066826c978f11f42334bc583fe09ba5d4cba90a352f0e1dc8494880310ec2004a9995320fc25e0c2570c052efe08f8570805b143c0164bbd81b60eac2308465147e09ac1fa8319020e03f25ddc463147d2ee609f83f0908f11ac4234bb7850a12e2342c2550d092ed6412861d06662ece240809106e92ec658f8b2a975f047408c85d8975b10ec3c44b01855e2c025d5c22508ae0d225d4c4f706952e9e01c81e681bf0cec06f83aa974b0ee454b4ba385161eaa5d0c3cf173f28cc1f14afd879e2bf25cec11d023218625cdc3bb07392e6623983bb09712e5e037800e972b04742cf464d84f219325c9c3b910352e462088a34971f00840d44b8d86a60d641cb804d00fd2e2e21c89ee971310ec4194b8796be13f413c8540970b0cd40074b83893e14442798389057a0d2c1a1822306812e060fa844096ff11d4145849696fb29ec02f80cd01fd190613c864096f711f41b84b7982f6100a5bbc4f70a352dd609d812d07e12dce0df800d06112d8e3b58b630ee5192e13e864a96e30a2c3a74b6f823a03ca551c11d154603ca5b6c3cd081223b25b5c41902ae0fda5b4c52716cf14d421e49ef877627ba5b2c471087212525b1c3a50ed927be16a89ee96c310e440b4b5f864e2ac25aec00f042e234619b8466824f049c4684a4f9562293c1a14b5b8776208a257c279095e0a7a361c2550d85100616a840096b304b41fa4b57857a290a5aac37f00d2047458acb1509ad2d4e12687ca96a311cc25c4b4f896e1df25a6c52b0aca125a5a5c24d0f792d2621c8578968f0df42454b45823a15c218ac31507c51afe12a86be8c8709e413e8642958311a45604b4388222bca326c27d0c9903b608e80ec96830e0c3ff4b3f8706200a59ec11f0b1d2bae09981be9227244c14a891493d71e444f5877c94a310ec5284ac1879e2b02320c27d04e2190200bc043002d00060c180008093012c02444c9881213224aac47112a921f61c9887c82fb07a40be48e785d6239a1d2c43715d500ce19483a48027004c01940478812136200cc019008d2cee1828303001a0abc54d81bc96730b341a94b3781b60eb259ac0db1667) (q (ReplayFast.packedGroup 6 0x2dee1358215145d2dd60418a4a966f2ef459b4b2983e615ba129cb75145d037e3308253058e037c195847d0f6628ba06fc25305922dec16380df077e2ca25bdc32d01b62e341d74b4b876e1e12370c27b0dc12cce13d86e695df09ec37247eb87a210d421342538fd6094c330c209074301f4115439d871e0e0c2ea425384a6037c31e83a1073a2924257866113be0bc401088d484a7037c31e83a1073a29242578661166627f41ce841916520f545ef8aef1646177c129874e96670e8406f863d0cc20cbc594c39d05b627ac591c43713fe29261dc83b70ee90e861d08a48962b09ec3774aef8d221a2c0fb8698873b1dfc3bb87630f160be41ce4aaf85f20bb2555c27b0ced292e1358a3b820e03ea517c9ad001e035c0dd4a2d939e0f044b149ad842a085c00747f18f7e1e8c2a084fd1429037e06f87eb81b6140c5974661877e1fac31e40df81be19843f5c2c7077e0cac516839106aa01cc00787b3842a0f5c233466181be18f41df41f785f20e9206fc7b301be11b43f881f704f2129c25087eb070610dc21e840d0cc220723f5c7eb056a2b4c2b8802f022e04041a8843713f51fae1648661086e1fac1dc89fe83ef0b2423683b7135a09fc1d2843705f219843868473070607dc24a49ad876e129c2a0852b142613f44d64a1b871e2efa3f8c7b301be11b43f887310cc230322a2c55107720e0c2a247f1856a11b41db82790a82154427e850f0fe22b4c52b802f022e03f4066839f08a20a5c25c47f1859219841e183830fe127d61e8843b0ada15e23d9c2790f66037c23689f5086e286c1dc84730a95286e23689f5086e18f439084a70942300a4fac63d18151ece06f8279076e11b425385410a56284c27e87b3135b10dc24a849b089e25462288285084e0e7c422c1ad17911ece23685510a1e150450983b716ca295c1e1837d015e0d6c03c862281bf195c06f8437108a19843d94845886e18f43d9c7b30fdb09343df47b38e5607cc40c847317620a1424b84c1908a159206fc65701be130416487b304fe1c3c33082f90e460eec4fa47b389820b2432b846d086e129c2a0852b142613f407687b30cc30b1c16c8c068983195c06f84c10fda09fc387863d05f219823f6c46d086e129c2a0852b142613f4076863d0f671fb4339c3bb165103b621b82f9143603b421281ad050a114c13680cd142919a65bf87a28ccf11fc1cb848a898311b413c831f086e130425384a1087a101c1f78bbb07ed130607b835b06b21224260465788da1cdc13f84a70942283c206883c8c7b0cac1c8835281bf037c0878503822a293206fc21b01bd10ae1428bb081bf037c17b8b2f1476140c2158c07074a1c845fc872e8857140c5978a3b01be11b417b827f0c7a301c17684a70a8214ac5098aaf0f86207421b847517850e861648be307de12241a9835b064203dc5bd42ed8a8213f4253852b076e0e8455880cd08a6114421584b9035a0bb2188c52b0621140e32b80de873b0ca41dd850307390e8e1d187be8caf2cbc51d82f70cae1cac60386618e462f8439a43a3886e2aac0768425035a0a14229826d019a0e8a019caab01da06b41428bc90065195e17b8b2f04fe11b42a084fd14760934603863d0f7e1edc1948b9a8c7b09fc23684a70a82284c29582f717620a140764611886e11cc24b4547849a095c2f5403385161efc01987b6895f0e5c30843e584ae186a188ca1301db10dc212844f092d037e18c80df062212bc33080ed05ee2ffc236854109fa2d7c398863d00d2127c27984d70e521544259854681db0c4406f8319095e198417b866718262ffc0a3846d094e131c29d81ad166611b424f824d0a22154425980cd074e03b432b8bdf07960af41f240ed80d203b2333cbff08da19cc5ec8069023a15442bd84b3183e20a2330cbff08da1cdc41d81470abf127c2888047107912be5ff846d0e3e20540a3849f0a22011c40b422588da127c2538a4b098e08940eb802f12a10c6613c83190622037c1e384af01b615d41d5846504d60a1408380fb051e017c0c08b4a895f0bdc18880df06320f1c25782bd17b112be06f82f7170e0bdc25744cd880e122a257cc1117b10f1e236871f102a09fc0a383c70a82284c5c543c78e3e036c2ba8b350756200c0d6846504d60a1425b8561098614ea18cc0df0622204441d82bd16461cda079c1ad0a75037e07980df056a0c4418c83c717fe0ad417b84af071213322a3c02b00d23072266c46d0a82284c24f84f3056a151c1a544af88da26b42a0806909fa2d7c33443c797fe11b438f86610aa2138c287853508da04740f984af078e124c220431997fe11b440887370cde01a424f84cd09e60d2c5218bab06fa20940a0847d0db20c4e20c848a81e7037c151831106262ef40798279182a0bdc5c3831905460ad423681f30abe017c4d6455f85ee03fc08080d7022e003c10a846d0a8212bc27e828505162d7c13487c5163e11fc59540f38622037c151831308da1cdc13f80f286270c1c59d8b3481e7204415a82f706322ef44188327093e150427984fd16fa0d2206fcc1917fe0c4423682f70abe306c06f831317fe11b427185350aa212cc24f84f30cce01a426b811d01da03cc066802b0e5200c43f846678c7a07cc22084390ce90c4e38f87e90cc200c4189457b86fe2c5206fcc1b062230645ff855f05f6) (ReplayFast.packedGroup 6 0x2f3e06d850315352f26236827f09c52ee60a185a2976b286c2e44bad8e9609442ed4bab927a11125cdc41115c62d9a5c5c24d0bd1059e0b38402904b20940dd4b8184f61cb25bec60d04a21ee25bdc34916ee2bc25b1c78504ae185a5acc13f146d2d4e12b8774897f11ec25f4b47837609bc0048b4685bf29cc16f4b47801a0cf409c4b3788d22e82599cb7707cd2c6602f837d0689034e06980db0a062f6254fc0db04a5296e02b8096942b19a41e149ef88d60e2c5f849bd82b228da470c285035a2a1242fc1f304f623821f9c27b07162a7a1a3c15907e5053619a8466825f033409740ed8a4e284c4fa40df84f60d1a069c0ed0832101c0a680df01a6122442f878b0eda1ba45f98bad08d614e60f9853890bf07f44de86e30ee609ec21b81f310be15ba4dec1fd13de1bbc3c8838903e610e44de49ef886e0e244fd472f84f62ca2069c0d304a70824097ca3f146d03b60a680df01da2c641628253025e1e2c3b686e917e62852097c0ed16320b14129814d01be04bc37187730ed610dc0f983b7135a1b862b68440825f03b458c82c504a60ad40a6846b025e1e143738b33068d04be1938389068613bc27e88d9019a04ba129c25304c30824542810d04dd03b6076814d04c2296c3b1426181be03b40a6826114b61d72130c0ed029a098452d876084c311ac076814d0712098437083b70a82284c27e80f113de083c3a0426181be082439780cd04c12a7e08f8a9684c30e241db826111b12a761c0838d0c15296e10480df14b51e9e1c1838f0bf90c2e1db87a681db0c2c06f814d01da082452dc0d30e5d290e1c48a9f14851fc602f822a81db1fc43c5876d0efe2fcc2358541142613f429280ec8fe31fc43c286e70ed62ccc50ac46b068d1fc63f8877305f22d8a3f8c3891539053610d814c8f4f0ae41c48a5b162d1c3e1dc8b648cd3143c29e451f81b6147a2a9c1f50cfd053606f8553029a036c097870e829b09e40a645878572211a0a6c6690aa6053450a85868e5f2df43f8458788da161c27185610a6a1cbc3d387c30feb10dc5bf47a788762dfc60786f88e5f0bb41db82f9179e03c43d3458781be083c3fa80cd0a8214942718535166e161c605872e966f154428284e30ac20bb41db88d905f22f3c3f34a158cd2154c0a68a1501be04bc0668b19166e0b144d6846d0a82149412685870f852cde23684e30aa2158428283b711b22f3c21b8b7f0f6128563348553142a053258ccb9b07dd28561078bab019a11b406f8a150a82149458c8b9b08fe0fbc5ef82b506462d1c4234b198b0e202250ac3b70aa214145cd839f06462f7a334c553029a11b450a84e30ac209343344a1588da083c5d580cd01be138c2a885350ac214145c588d9106e303c398455384f2154c203846d09c614d4402c43708791b0e0838bfc8caf07cc21f455388da195c2a98bd907661b0c271856110091b0e06d86c2904b00245ba46c381be083c5ac46578832053423680df0d86154c06d8b370766138c2b08657100b03c43e8cb650fa1195e5be820f17be28fc19183f507120ad44234553829a037c20c86c30906101c2368553019a2df432b84e30ac22ed43988bf50dfd19a63e28c090fa1195e107826f03762f7c58f8009001a091c5ba80910679154e23684e30aa214d428288d9106e1b4c21c8b808a3f119419d8b748923147c299414d892209e40a6846d0aa6195c27185510a82158428285250cd2037c387466981be10dc3fa866901da30323facb7d041e1fc651f81bb17760fca387cb7d1791195e2038419086e138c2a885410a6a158428285250cae2f641d98bcf0dae1cd40f7843e8caf10dc21f81f30e1e03b4395455384f20534236873703e6154c39b81f304f22df42368657035a2ee450c465784de083c5a94553880e15ba248c14d025e053423682790922138c29a856116fa10642a9843707ea0b145bd82850af2300c39a44918e6e07cc097840709c620f429a8439087d107e1c08824829b036c066846d01be09e40a684e30aa2150429a85610a0a149432b8805083e1244605872a8923083c2368327142a161c3fa441f84f21fb423685510a0a138c2b0832714f628541cf87f10cd2124420f4805900a03b43f1414d97fe195c0a68b18981b2dfc3df4b19886e09e423684e30ac214d45bf8c030df5053632b827908da138c29a8437029a2c6423f8b9b07de0ad45a38bcc981710dc6014b19880e10f220fc41f16312ffe13c846d01be1c64408834783e610dc470414d81b60d1c23f8b4702990d1e20c82550d99053606d8b9b0e5607cc5ff83ef07e20d1c16284f5145e12840a6843f082e1b321a3c47f041e036c06b80df17be0c8c1f783f1056a0b141a38a2f067a019c0958a6b0c252ffe20c848903fa26f22b6c5350a66149c50984950936113c2b64bf9886e152a5f1c56109352d665ac826e97c30ae45214bd981b6305c1d64bc995b62afc1d74bc583ee1b825dfc26f163e29aa5a5c1ad1789161e2c3843b07a215b254ec32705722efc58b82f909e22d2c54e4bbf85720d0c18784e909e9293e19382f907120ae452749ef91b22f3406682b516fa27ba5acc1bb001a0b2c5ac4bbd807603fa5ddc00d05952eae5be8a3f07e1236619388d897370f5c1ea8a2e825f2df41f783f1058a04bc5174b8d858a0fd25c3c1f10add2df623183d70375)))) (q (q (ReplayFast.packedGroup 6 0x20de1db84e30ac22d94405ca1b0c451c5e1db83cf086e126c4a88494839b12d405b8311039a1b9c398843704ae171452a8b9b0e2d073625a8469016e11f4188827b03e607341ca8a551016129c42285190f0a051c023883690171dac40584371497122c203843f179214d20e6c4b5016e0c440e68b63108b09ec2ffc469094e14645a141cd96c611f42ff83910c7a0ad42458407039a283a2ffc5ff04ae1daa25ac0b7062208245308a5f0c2e0edc25a88e1108a172c48ec11f07160f1428584f109fe247446c805f019a292a422c0b714be0c445308617076e12d442288e184121c7c28ec4370ada1b8225aca61041211a413d84e3091e150426f84cb09fa069408b811f096a147446c44b58c0e0e9425a86848c2f185c38b8731108b10dc5cd461788d209ec42284e3091e129c26f84cb0a32069408f8b430c2d21162ff880b023e10dc370860984f614d4304853e90070b0c37089ad0ad90c561db84e30a82158427e85250936236421382851089073649e8af0838b0f3c21f81c5039a0c542be46e1882210f2342c27b08d2123c265853b0846217a2e1c26f01fe07fc5ea451d819a09bc07e81ad0d0910ae271848f09be132c0d240b78856034c18880b7019a2e4c2e18a610dc2147452887248a3b1b840698b9304f6200c4148779086e11b428e84e31762158458a480388e60ed428285670aa2125423684370f1d1b860698b930e5a20d43c0827b03e610dc28e820f0dc1170e5c988030b860cf4223844b073e14142b380f1092a126421b881f850a2ec43e7480397261cb430a8835103609ec08f843708e612542b08569098613840d2872184ae1e02215c0b7019a0c444708a6108d2200c04d872114a21ca4372843704f206c42154721813611a439087310dce11cc21b82790a95200e234827b103e0edc27185410ac213f41da88d9073e0c8c2288319092a10dc401481f84f611a42718561158203c4584881f0f6a10dc5d88b15850a126a584c473096e1254142843717621f12560c4690772037c40f48e1816e033418888e10b87026c50b8a510b861ca408f84370856159c2878a2a885703c424d842b0ded294623983b50a0a159c07884b7092a0a1421b8a4d97621bfa50bc09b0b8a1c84398811f070a11cc21b897796120f12470c469016e0334188833c8c13130c27081a4878f2edc5d8433d84f6150427e84e30ac2137c25384c704da03c40eb83b5073e114425c8495050a10dc5d887bc83af09ec271856109be129c26381d7023e2a5c0d2838516a5075e30481d70c2d09b613d8529023e069412b8a4883af11cc1e341a583e60a7c4708b590a7502de05b81a514c20c441df80d31726075c2368279067a1cec1368724867b034c18880b7034a0efc5308b9303ae11b413c8977067a147425c828b0f9d25de236820f08fe09bc5a381ad00f203fc342c02f165914762368b93067a2fe21e3c43709290cf623984750f7109b62398bf883af1bac3bc878f04f611cc21b84950ac221cc27140b7834a0c4419e81d7041e11fc1378a3f168e06b458f8079095e0e5c0fc824701fe03ec15a848b016e00bc20381a10a3a09e4342822588d22fc20ebc311034a0cf423481d7050a09ac13681ff035a09e414584a70a56089437f82ed886e15f2112c1470449075e18883bf034a0cf423480d304f20bb40eb83c7049a2d443de42ed8622026c25c847308ea1bda04dc3b70135075e19e827908d229840a381d7042a05841e3898504ca25dc1268a1705da138c2118be2942f11a45a887b4878f0edc1dc824d0f69075e0a3827908d209bc0d6812301fa00bc50b81d6867b11a45308a49067a083c23f8bb1168e0a142578397078e0ad4245840715e2144c509843709350cf619e8a6114a2292423483c7149a09ec25c4a5188e611d43a24a4d879e11a437386dd0dca11d40788437065215842938169169615f218cc07903770e5c1aa41a581a60c6418881a5041e082419e81ba86330c640d28209041e0854069816103f2008450189eb82ee0682294c3b70772182218cc319067b0a145264319862206941048469078e0efc59141a5834a09ac1428a3f0622034c18c847f146e06ea18cc1a5149609ac142831101a62d1c03e828f03772eb42368279172614a20d2c26b037609bc09d833d17be0c640fc8469050a2c7c51f8311077e294451b802113d6120c0d28a02952b2d342be4a51867a121418c4a0384ae093412a85a4867b0c4452581bb001a002419e834f037600341888309063527ae1ce8a49078e10dc501457d879e109a294cb5116f90f1e5a78b1503610c4618883c689af0ef42ba43c781b62f3c232826f0a062cea188c0db062211f419983af05f626b418cc57d03750c4606d850301b62f3c232832d16ea2984135828504de06b419180d3075a0bdc08380fb01fa017c0178319078e0c441c489ea878f036c1d6805f05ae0bdc0698a7d0a5213cc1e38a5109ae2b0413c8aee94a329f429784cb17b209e45988a50878f017c06d83ad06fa0f1a188c9eb068a13d418884ee93d729d440943c785ee29f41e38a950a510c6616b831913d50f1e17b8bd9078e29f42958565096e29d44004b7581b62f3c2328a3f06760cb451b8b749677036c59d83ac97e328cc578451d84fe051c58881d709961472596c27b03e62cb25ecc77314ea1dc228fc32d0a3d) (q (ReplayFast.packedGroup 6 0x27ca131c033016e034c3e38a9f039b09343c340cd97620a145cc4033816e00cc39b80cd0f16051c13f84690abd033610483a1006602dc54f88310e6e09ec530861d041211a4408832709c6129c24f84df098e13cc0d2822b00be02bc1a24033819a00cc05b82ed039a1ba42ff871914aa095c2e341cd819a00cc23e80b7039a0e4431e82b5086e122c203820195e207de28a8b66839b0bb423484a70a3207dc0a38b430ed903360198263016e298452f81cd04021cac38c80cd0b8d094e1158b19091508061048229027e07de2348685086e2bf20e6c1f7040209ec39580cd864e104415e838d143900ce05b803304c603340e68bb1050a0bb42348541094e094c509851906222e6439181470ae60ad425783f2862318443bb42ed84f22fca129c72b05da07cc21b84c0839b0f3c23482530dd21cac39186fb086e0ca45bf81cd0ac5094e0f98427086e13045bf86730f6d03360198263079e11a405b825304f603340ff820f179615041888505142614940a38685049a0e8a129c0b70dd21cac38c872304f20eec19e8473078d033605b82630066094c23f8bb1168e0a14066827b08d22f2c2a0850514260bb418a832714f60e7c1dd8777028e1a1218ac6110ff90bb6308881884a711a413d8315179615042828a130a4a109c17680cd04a50bb613781ad05d9109e3f6877e87e7095c305425394f61a140a387f50e9100ce10483a104c602dc1f982530066033439587190df61c8c21b8b7f064e0eec29843f3851e2ec21dac193075b0e642454033816e098c13d820908d22f2c25385410a0a14ac5098229027e1a14019433d8dd21cac37d872304f20c9c0e6849e862b2f743b643118efe1d243bb8bf30eda0c9c25f426389ae098a183c511008d098e06d8bcf08ca09bc0d6826b050a098c10d851f016e09e4091850301fa0eb401782f714fa14bc2658b3114ea1cd2131c0db016e2f3c232826b04de0a140d68b7514c21ddc23984371529080613d85c683ef09ec38c41cd840211ec290412f87222af206fc4490931026e04d827f149102de0698311016e0734097826301be0c1c1db831503ee1e3c23684e30ac22d9441f4315876e1fe43b2846d09c615042b084fd0a4a03c43d2820f067a06b421b856b084d0c1e13180df14c2297c183831508d6112c40a860305f2047c55884ff0a1628aa18acaaf14361882183c5f70fca0e3c1db811f08d62a5a06fc72d106a0c1c3c0846d01bd0c1e5308a5f0c2a201c2358a1a84c709e45c0827b0dd61c4439d8a5f149e1c6a097c31101a602dc0e68263062a04bc5c98307076a11b40fb878e876b138c5578561105203c440f84b6860f1fbc3b2847308da12e4142828b17621e92097c0d3062202dc0e68263077e0c541048b93076a04bc235830707422052183c44b05f22bcc55888670a0a0c1c15782b10ace2f7c07887cc876b298410487ef0bee047c1c28a9708d60e843f2431590362e4c23983150f0211b425c828505162ec43e043158412298430a811f070a2a5c23583a1100d098e0e680d304f2098c136c27b0dd5098e246812e83af0e5424541cd88d202dc0e6826303ae0edc13686ff076e11a413d84e3091e15042b084cb09fa03c418a81470a7606b419e820f0fa10cf61db826904de0a1406684b908a20e7a18ac3b704f6138c2b08b650f21075e23483b703ae09b4377872904f211cc25c828505162932136c71704f22f120ebc3b708d207cc13d81d709c615042b084fd16ca1e440a38a19035a20ac1da8bed096d098e18881cd08d209b4373873104f2098a136c46915cd098e2718535086e1b820ebc71704fe2f120e6c469016e0c44530812f14be185c1db81cd11c2075c38985cb0582047c1c582631455075e1db82090a390736104846904f61c5c271848f093e137c26584f3034a047c2fd8607064e0b043f88348825f298405b831103ae0edc097826d0e52172c0e68a5084db0edc21b83a505f216fc386811f070a11cc4bb412f94c20824097833c83af285c13d81d709c6123c26f84cb04d9098e52c8b16839b0e141e180cd0a12098c59240b7839a034c05b847d06220fcc2e1839514aa1c7c25a86eb0e761c6c13c8437062912d61db839508fa09ec304878f102a11b427185410ac213f407888d9096a1f3a304c27b03e610dc18a86090edd1c7e39688350f0210dc0f98a4a8c1311b42718535099a10fa2e1c3f3039a034c188842b0b861e3c2368279106d170e0698311039a0fcc05b85c30dd611b413c8bb48b87034c2158437076e11f413d8315099e0e4431e82c3135a15b42668a0e899f2f043b7442b8e4218521f9c1cd01a602dc1888a6114be10ac267846b0b861cec31083b707e5170e5308209076e10dc18a827b123a172218ac3b708d6138c18a85610ad5133e38d8603102a07cc08f84370c121102215c72d0c2a201c13d811f08d610aa25ac0cd1089073623480b7096a07341db84cf0b861bfe377827909c615042b084fd01e22d9437f820f10061c7c46c80cd108a2092401ca551015170e26781cd076e12d405b84370e2e2e6c2e1471788d2138c2a0856109fa149438b45c3886e09e437188030c79133e0e683b7096a11a405b827b03e6138c24785410ac2132c26784fd0a4a03c45b28717106e295440b88d9019a21143a781470a7607640d6802f0b85211623e820f177d) (ReplayFast.packedGroup 6 0x221e005807e905f20bc48480a9112520be04e80a3110d207640e83b9105d22960a384c8912f225c49680a31149225e05680a1112d20de22e84650489101616a84048c6b10241e68836815f02bc31a497b865625ea528c20f14a129d615a82f70fe11cb615a872c94d70c94160834294a3071c54d45c384f61f42219c2ff086502ae2e180a5016202aa2f0c28b0bc104d609a8170949f0ab42164a4d87a60fd20c8c139037d04ae095819102e124ae4ee82e511a5228e0408a6691171e3412b861e8d570a24355479b85160a243cc463985160a243cd406980d205d231ac6351146028c49546358162222a034cb1b0355019e1b68ac280c701a4031863900ce18d2031c06300ca1b8a034c5c10b1a01a42dc4925815a028c4924a4b81f202124a7c27d168909be137810d04d124164a78904945f0a241458796929f047c08c8630920b16c408e858a8cdb24143368b0a91d7235417589e68083101c1758040919f11fc24540e991d603a44a7489587fa233a440c881112928760aa84d6813f0b2404f8ab694330ce44c84a1780720792505c3d702a22ada422c411108927ce5718b128dab1a4c3c381430dd105065fd873302821b522bec3cd11d9059e23c816683db07b42be49a1865a26461d7810f821e0ea24c6c1b304dd261e105822887e3055c1f8497b85920d4a298c531001d25de0c4818b12eb2eac1f341c7821e071a4b7c3b3180d1006206840092a707d433d4951890202441bb493d81220322499c46b08da174a48ec04d00a20eaa488c40911df10e42388a4691cb0aec1f048db88d6138a072c8db01d2039447748db91ca03ac4a94895912a236a47fc90f01ce245a44ac91901ce2442057c0a1015a02bc44a48f7854e0b32336c0a7022e2414586416187d6058210cc00d001608642a64239847608e22cec66d023e167247ac5d9077217520b7ca2d139904ce099816e81f7041407d48f38772165e08f811d0b2d238601081a091b3012c04b48d18122032a45fc07b045d22b623183f09113149c007806d04550c0e03e8a66856311841d782b10605219e45f849890b3119422f8374908b0aec41bc43d127a0f82418ca1106a520a62918564904b056451c481f86020ea240dcb4902d6011a2bec3cf0a3214ac2be83e2884b2da4212411b823609dc2b84819826a05ca405c3d3085d09ce17b842c8407080c139825e847308e44c8480785ca2782401c4a1154d15f62be813f035a078a264c471099105f611d817c8fe300d418f47ed84f22f6a2c4c2af16090e4e2348a9680870e4c2c440038086000a3f2c3c303a612623e8c46909c51e9e52080808e770554114473189e22f82396c13f07cd1cae13d81f3053d1c8e0aa8a368e430edc531471f82b214ba38bc09305b20dda298c36d0a611c4e04582468e1b02445d9846515851bfe16483ee8de30f5416383ee8ddf28a408044cb899626cc14e89648dc30fdc1f883d505951b7e231845b048904f60b6813c8bc30a242f046c587ae05441f846858ad6003a339c20f03890536240814c8c9f0ee42a44617820e2c920aec15d02560712309c2710dbd0be617c8a748c230b1c1978358838f045413541c38386268447b81cb12f5070e0e381c3039e23d20e3c8f3038e25d2304c28b05121bc2303c28904bd17fe1b685ca8bf70f5416283ee87e703641f945cb86662bda096c12d0379170e44480a9013a22522dfc00902b90f061e0849312dd15de139864e8ae701f41ac8465045515b612381110485034606880fb020a0172000c0a3000115ae19d80d906060eba06ac3bd01aa0eaa2aaca210a4e15522b4c52701dd157e1508526800b0a2c0024057848e015c233455580e208aa298c48111a114be4c683f08a5301c40074527841608340074521858e14821b6c2110a4d0d961b6836508cd149e109800e8a4301f4559822d0416003a28fc481066e084c233451d87120e0c3b445039422003c039835486e702445d98373066a0b6227ec0350639137e048824089af01dc11744cb852a0a5c4af44c18512282a25fc5290c260eec30544b587121e9a0c6c3b9076e1b1204ac095158d06162bb818f031a0614456448d94061a1c12885a288f7013c0288466889711fc2458241016a02e407d444985122d22213c8590add0fce19d83aa878f0f4c54443a385722ba21d0c437148d0cf615e8bf086530ddc0898370862b0a8416d43118aaa08a2179c411088909fe47f898684a70a2c0eac1b11691034e204843501a5074606d826a839b0b0c1ac41c980be0ad41ad41c5890229aa09dc2c117520bca069c46901a6138c2a08ba10a6a149421f81c30af9034e0e285350a2a149c49981c90af903360d681d0816f095436a4033816e034c019883b0e6607cc0ea882d039a1f1c1078437019a20341298bef0c7a0a9c5178839027611c42068269087e0a14131ca930a65094e01980b701a6083c1d08787107610dc23f873303e620841dd856d087e101c12b848b072e1862066c0b701a600cc41d843708fe083c39981f304f611ac19384e3093e14d4279843f080e094c3c380cd04ae122c1ca8618819b11ac01980b701a60334410425388fe094a0e6c033016e034c0e68a6104a218620eac0b701a600cc39981f304f620ec06d84d71042098c1078bb104de0a1421b8473035a125c2b08569098613840ea829f005e))) (q (ReplayFast.packedGroup 6 0x192e13c864a96b72e4c41640dd81ba0eba034c06903511c1e13d82710e0d28363eb87af102a283438d4b4b88c22d2c547481d903a0edc5ad462584fa09ec312463b84fa09ec31d42838c520a0c33c4b75947a052c2944afb947e08b454f8328947f11941944a3d8a4e08a2294c5270a5208aa309c27904f6184a2f1cafb0bc509a61048a3704d2043451f4269841228dc51e826896e32b643704b6987662c7a5b3c15314212d8e163800e91cf0cc451046d5858e1b52466c2c704161c4a020c04111ce23325aec5270e2608aa1dec32b077a0ea25acc005092d1c16138827b0e092d4e23d80808e1b118c3864b51866e186a4fac20f13e9147e20383d3140a147c5f48b4f95fe10b25a6c3d507ae1c4a5a5c07306b1147e1e9851e95331acc2174717820e090230dc4810e2d16762ce8119023a186a1fbc3f7058a2a625a3c02301912d161eb8b968bef0f5444d45c98b3617dc01885c8914709c413c87568eb309ec13882790e0e2a443ac46ed84f21bb22aec55d107d20de451862187ba147a30ac03307b20cea17cc6210c2a0be42fb4135906e04d25a1c4b9168620b65f5882c96872e4c25c40d58666035232dc27d0cb52cee19684668c5b0474316475184e21d4259aca1106aa0d4c1618b9686730ce41d44b31841e2c5e58b826a965b129418d463784fa18da389c075001d084e1098712964f0ee406f4a9b86da119a146c209045228fc52e804d010107460e881151535097e13b828d0e420edc067825f0ac12c8e180842c81fb00d407e4ab3876e12e20f6cb23006a2aca00bc43703d900460088016923b04e40de48ed88d223b246fca1106a9232e48e807e861b237c051830d11952ace55980fe86b72bd41ad4b2386b62bd41aa421984320b3258fcbe715192c6e0fd81e2963300840d340fb821603ea51dc10d14752c5e085824486470c8c1d44b158ae20a742b743e3898e146429d83e3035a2ac2589c03503c907b625081ed087d2c3614284de961704fc02f8aca9613017c52e4b0583d60ea240fc339103e003a57ec25700852b1e0368310805700ac0858aec95372cd454d81b306712ace0818100925f0b0c1a9440187a2100244cc899015a24ba453c0a30142229a545c325116d14be0ad852e924b01f44928a8a949311d414680de926f0af41e68ab316ad2496232835891d310e442f489f89ea10241e688e883a308240e84239847224da447c925111e028444f49cb886a10f24d4c87b08c22a9246bc3cd08120f82403c46916d91ece46b880713d11ba634082550dd10486164812086270e5423e8312884727644e5842313511b563d98b5c8283050436a477f94922b1c3bf4af785c627924a1c465067514c6508835886770534298433986760ce400748df91be250a579c02d0ace1c3a575c0a3013a2212483c90701522232489c155045d03a614b8285052a03a448947f78fce0af43fb4ad38f920b543db4ac787761dda1edc3d907b62e5a496ca5d14ce0a423c8c79103be149a38cc4950e310b061608ba91259239620583cd11c904f60da83db027925ee23883b7093113fe27f838f071a1db227fc5d90712174a22bc2d906f50e7e1c8897a84bf135427f825f08ae0e7a55ac36d001e0f6c57c4a9d85b20252523c00b0109226e16c889a89630a2425841498292003a50cca41010903ae46d850b08d60ae41c484ed079203ac569466f88d611b4346461d87a610641f841e1832a2bac0f045df8bbe19bc08c861c8d2b286434a82570b65286612c82550bb5276e1b4810b0055080e14482029257117c23281908f230164070402d870200b23c7c4731785077e17d8a1882c30e5449e415f83be057a098c13102c11e2e059801e8e3f106438f4589890216223c2c46b0491069613d81a480af084c02b460784e2181a18ec2d706391df622e8b268ee71dcc49582e905c2232a3b9c9e513b60bbc466475b88b6118c16f45df823e2e52021c791081a1e2c02184710872291c21e85df07721df22efc78b0a6614f4509850f0af20f245b8811f0eb6177a3a7c3b90fc91a66234856e80871e2c0218785156a1df423e837d09160edc34c8ac70f1d10a6214850c80872ad43be847d06fa1e2c1c783890bbe1dcc27382b50916010c3a78791096a093c54e878e95e30edc3f24ae9887218d255ac3830f151d6e1428289156a083c3ad4699880e106434c879103ea2d9421c8a6c95cf11f42454ac792221e4245bc46b116d2b06234840b079a28cc4724ab396ee0f8254ec4190d31254e0a384d8863f0bec162831e840310dc100463584c610f225ac4390c690e1e25a8a9d0c020e1c3fe41d788fa075a414c439169220a4201471586a22904041470d826a091a24dc4390935057609b836d02b912562038389092a254c20c871d0e360f3421c843d0c6a14dc170851712a912561c483830e2a0e3c2e0837d080e125438e46f58a0e28e224ac4710872110c2998a13092e12545bf828507661c3437a4ab1879610ba535c37f14d52a9e14484b6893729b424d463784f609c431b44ed88d613b2087c10f01c1196655386590d6d2abe00480808cb30ae432c4aa7857a19623f5c1af0fd52a7e0288b84952b2a3c0ad83f48db7103420886da94f300340dc436f86de29e2549c1b703c920d65c4883494fb1b4c1e786ce94f7149c116492d85820f82484c2070389) (q (ReplayFast.packedGroup 6 0x82c010803e859f1784148835315fe0a844d0832901bb0efc050c4bf139d00564ed836b060a0aca008c01102aa244c00a869a809f0a4444c859b0093012405680a11119012649180a311390056008873b041211941058b5d0b8e055422f8021052208342318125002a012404b83bf015e122c2f084bf11c2013c0ca8a2d132a17aa024c83b06510056008873b02aa122458c820b02ed0046008801501ba05641678048833311f41944049806e0c8200ac0dd0022056400a8049077a0e1c0cc82db02b20b3c237c0210ee5066601e8125001602041158a5d125a11940cc85c701c10ef6008815901ba0054024814b08fa11bc0078337038f0b6419440158022056401e80dd02960b3c1cc847d077a11bc293800f066e00540e38456802b056401e8125052212c40ce812b0bc6166c00a89628b3718e4205879a8963049416c8188890f11a45cf4189852222f40c485e088df002c040892d14ba00f40ac82cf00420ff6092866d0bc2270447c85f30b910ef61cc8125021620441b58209044e00842cc40499022012422f84630a4e025c41d8a3e833319b40cc84ca82fb11a42a040dd8022052c5ae83d9142205641de846f0412119c0108a1102fa0c0406e417d8016025c09283bf03f212c425f817705ba01a424383fd114e23544a3817d137511be0ac80210b8e002c04b812508de0734336803d01c111be31b82910016025c1ec8125044e1f5423383bf08de12c42f084bf10c612e2258c3bf112e02bc2c684871131128e2f0804e877b00440a58b5d07b228440ac83bd04122f1a135c10b022209aa1decb5d0016049425181cd007a12c41de80e1004219b21dec301077903862f0863705220494070825f1082166c34cc1f308221a62258c22b1422044c603855f06d60d5a074c0e9096116661488877096222f2251cb5d07b228441138bc6802308bc008869a81cf231c17289c8809f0efc25f89d4807f07e44f54011845208bc00888cd149900562088b3c802308a4117804f146e082c38987d501c218dc148812502f2008401b882d0bc2237c46c83bf097e218c4ab88fd1192261449d8967002a039c01f84a3047e0044559859891bf08a422f846507220ca42af863c905b08bc114820b0e2620b40108229045e082c38987d5024a23641df80af112e16342448898905b08a4231882d10770aa4216482d8452117c1c88a3e8fab0c044d047a583be003a390c4950e6906e60dc842e8b8f0c044c845c588e22ba22dec97b101e1c84404458d8b1a20742048b928b1b2074204882c84bf16ec2c685bd0b8e097c2e245e3929226744b68903047602842f14529947a053c29447118faa1e943fc8aa10e2120be3e387dd10762a0c39945f385760af441785f28e170aec15e870a8fc7205415c87f88fbf0aec15e87e283131f7c583417b82f606240c189728f4f01043d3812691530b44020417b915205ec4594895912a266a45dc9b911760bbc4da47a786a21e9a45ec9c11103231417289c690ef220443b82e501ca237445e80e7121d22f648b82e512310b0e03e82c291730b442ac807d11bd22d61518b5c87fb0efc25f89f687f322641fe83f887f70bf400442cf85a22c7416743f987f622c41fc88b887fb226405680a3124e0ff4490489591660bbc4cb43fb87f62252453c8b305d2266226dc4db02fe060c45e44db916a062c4c5423789b608ec11b893889b7136c4c94899914e226249fc75b062a0fba3d9caff0546054c167404180821eca3efc0a3127e0b944a04739881a104440987cd0e722a843ef4b57886e18d2161c2c317652cfe23182b2944f103430f41af8fae06bc38d4a15942a1112408ca270455107e4088389083d204659f881096670af45998b56977f002c040461195ba0d443084bb788d6129c28c82bd07c2114c4234b8d88261b6a566ca8f06da2be255bc2c916952a560ef836c8c0f209c55387de852b0a5421f40cf8ca21e4c3d580cf0c0d0d6603d835894f714542788a0b87c2114c1a445318592282c298422d82b608b40368a95058a28f2116c15b045a29ec2318b8c94f7056c53d416787a210ec0b348e7976a2e5a1acc2c9156e073447383588c232b343088526976b08540d9826e944317ec51083f69767149c1154bb184f209ec2dc4baf84fa09ec2c64a77975629da5c4cb891501033651b8a85027e03325d6c3ed10f12b660fd8ad8975715cc1638554974321e457f84fc94ef2a0403e8a76973b09f413c863e92f71eb43d8897b0f552e0613c827b0db92d36478883e958f23c440b4a09902e23943f4470184e209ec3804647975e191a290c1590a4123860f18a0911c1015604b805501a12ade55b8b4d013d287e1e68a1e92ef0b6c155835292572e043f6492584122b1a290c521124915ae005856a84cb099449541cd865e07322c4c00b0b11063e0c789768f0b0ae43c2440188ee10022aac55514792cf65ce859b023e19aa323cb3d0c8d196e138865a8e0709ec13887028e1309ec13887088fb709c43ed4b9b85761fa25ccc1bf03c92e560df8b12869f119c2a6834f05951f4e15e82bb0fa52e2639685728013149c0044aab84f22aaa5c2c27904f61b8a5c0c0330c252df613c877884db09e41364b7784f21e1a5b3c0330e091e3e21b878e801322240048310924b01f44928b6706b10cc604b88d906620d52563cac714b9) (ReplayFast.packedGroup 6 0x24151857301c2043c50e802101aa0e643b940d581aa0c12087c00905460abc070800d052206f4244810f117a067426b846e821f00242b986090ee6067c0ce803b025a070a070c3d9085a043c00482a30ae601040708a1d00410386070813b852204ec034c9d100d2271a09dc60904f60622087c2a3001212240878772825b135c0cc8386807f1e6c0238639057a2ea401f410f833a135c01040e182b2293206ec2a916e9033e25384ed108e14641a040b18076030c080408f96ce1c0c384813b0e0100f623481a680231dcc0ce80a080130024008803d124a1c8c13483d9085900f601e800900221c8c1fd8268807b0044004892514ba26f45298209007a023c16888a90182028605889f901422782058c2e715ee2772050c2e113d100f651b89bd124a08240ce803d011f29cc23e82dc807b294c16884890ee5002638f8011007a055445f873b0416117c004810f019e0284245873b1226101c058820b02aa0a444e6808f033e06fc0f1408f81620a44047841f077e0b7444089cf16b6037411283810cb5023e22f8465011d037623484eb044a2db440b40b180be117c232879b008e0af4058808f811e157c0f5831a811f023c1bb40a1807a1cec0508010819f004406e800881631e6c0238639016211a41c0865b16d902c63cd80470c72227c1a54009807a055439d820b009e004401e81550e76117c23188bf00120b44058848b085a0aa43b98039033e079a058c73b0143082c48981550335025e234849f166e28d428882bd1411011e144828b0f2500f6058871f0142011c3cd8011007a038431b8291012e052c096810f034e20bc24784dd141a0e244eb8549076e20d204bc79b0c6e0a44117822900be01b4232845f04161e9448e848b034e20bc203849f091e129c27984dd094210f4506883507122432023c011016200f438f80a10c6e11a42a08a13093e144407080cf027e052c023810f0c7216f404b82bd08fa133451a40cf8c6e11a42a08a13091e137424f84f30a2208bc114805f00da07fc22f820b09161e9420380cf057a282a070c0b10e3e0284070879b002200f41ca837d0c6e0a440e5814b025a043c0d741cb81621c7c05080e10f36004401e839506fa18dc148822f045201b4232845f04161e9448e81af905e03ac0d3c46b10ae06bc40a40eb96b61522070c011007a0e5438f80e1027e052c08780978c6e11a424f8511008e18e404b40e1814218dc23485411426123c26e8011016200f41be822f045201b406081ff04161e940748407176e033e06787f5158d00f638f80a1016218dc14882d1007a04fc09680e1031203ac430882f091e137450683a30e2103ae234849f0a22089c02383cf0cea20f450480eb0ff50386008839506fa028401e812d027e1c7c05886370522069c070882f10c215045098b490c0d038631b80e0834f1e6c070c227079e104451a8bb7173500f638f80b105a2028431b8291045211940ff845f007a24740d3848b080e05bc070882f1302273447c89a503961252070c40708d203840e6849f094e1c6428884a1141216144e587d8839b03841c487df138103864c188fb134e03844e1416f8f3618e4234816e834f08a4105822f0022066e060848901d305dc0d340dd81d208a423180dc81430044004800d07b206e204bc097089e0282051c0a308d21504509849f0a220f845a485bd05821fda0c4c79b08d2166c31c816f946600fa087c1df111103a60a583fb085a0f6444440dd87f610b2058c011014b01ec11584650375028605084690972025c1e6881c814711a422983cd09c622dc2b085bc8143206c31d409788d2121c271858d0ac212e4531847308e21eea034c2e3138100fe1e683e111ca0af43e982870f39005600a89390146231a00ac0a501622232008c01502aa244c34d80150e76055423282090416244c0088713007e24bc027c039173100fe00a89130e76082c389820900420a44106812506a20e4404b8189055226841df80a10c220e4439d8209024a083404b8489009d005600880dd051a03740088015007e08bc115845f00d2067424540698a4e083422f846502b204fc14881250916066c03484cb070e28fc2af82a91322043c18d803d01d101a631b8291024a02bc0858113006e0734034816f10820e3432e406980d21e6a0e6c291024a132a01fc0210522049401f80af0bc21c7c04083dd08f611f41c3896513ae10dc2ef401581ba00440e6822f0456008400a406988d2129c28c8291044e011c1e78639108219d200ac527041a118c232814b027e1c7c00a87910f4a00dc09280e900d219b2074c291024a178412f88410b2a167c2c98aa10b2101a61cc836b03f201a42038637052204942cc80e9056a28d459e8962802b1c7c1cc829105a200f400a83fc844f104424341cd81ba004438f8081073211f41ee8b5281c3072c385403f955e2044113803e81bb0044134802101b902862f080a081bb0b6c0a58b5d001628440ac8125077a037411581cd06ae2b5422f803d01c20a843368329012d0376005814b14220a4409282270b8e02bc2f082cf08fa0d4c57f89a101b9171e005809708fa29cc0cc43bd85b6052c5ae800b1422056409283bd0b8e0734336803d01c22b3c57f89908b8f12141a882db044e052c1de8b5d024a29cc0c444b1879a121a1decb5d00160e4404b42db8452))))) (q (q (q (ReplayFast.packedGroup 6 0x12e114814f16b900fe12785e8804310445db4003809611f401f802100061c7c5ba820714be05da01fc04b0006040401f890900da017201fc003040e0404038804b0e3e020419b803f0c4101c6025802107220cac03a892f0621012e0258003040e0c0c23f8a6901d228e2025c0030202012c038847f040e1c7c0108a39029622242528b01063501c600181010256012e23f8207004201d42b6816d1472064c245835100e100fe24080810096091408a803f012901c606e831a80a30c1c24f4041871e046a010c0510042082451b866116ea1cec077814b000618540aa402180a2000c103882514d20c0c51c814b02aa008445c833b16ea0ab4008402180a2000c1038a69060628e40a5815500e211fc01086850666172c58183a905620da40868ac28043000c103805114d228e4533847f15222094181814b02aa00841688071027e017c1be808f01460cec5ba82ad0081028e09f84070326025c121828501460754235844701a618d2051c0a31065055623f80e9876a15b2038c05101d2000c1038a67147201c40a5815481d301440748003104a29a451c82d107320b7400840e980a22a0403e85730a42052c45a8199085901ee2398471104d01760b6815880a301ec001871f00a205bc02880030e3e03a441b807a80a30404074800300f61204103805d177e020440880511586045422b40e980f6000c103871f15f223dc31e407b80f6000c38f847f040e0b4407481a70916067416f8772834f03a4001810100f604ac38f82d1040e11fc06080b5048e064c16f80408257069c51c407b800611fc080820700f615b4074812b03260b7c3d341a788fe081c408824703260e64467419b83f206a20ccc46107b226aa072c0e511fe23720c4caad01ee2a4a0bbcb03165905be51c814b158a2424048812b020e031431081598902081c5628091022a0cec54f800f055a0dea02ec207158a02440ac806d066e043402e4159840e24240b681558a860cea09dc10d022a0eaa096c5431646003a087c54d10610406533800281d328e400140e797ce2682071c3b31351038613d8538814f029c44280ad1229029e05480a711390376580800e80d3037403480e681bb26fc46082e9138501a617782e11185011e14884a2807f07ac52782d8807b248c11d895a80132bac48340038012000c104873b146e052c077803d02ee07e45c7403d80060024104873b00662dd458e83d901de28dc0ac8661033a0b4401e839905ba1dca01ec335178d000e004800316e9007601d86ee80070034148800900062c7401f8a7900d217ec02382b505860a84152801d007a037408784e30ac2038c208812c81bb0a4407489d8803b18e43cd840b0039011e001800900d2011c14885fb001a2c7401f857314f200f406e8705105e038427183890a6a15842b880e3053a110206ec573163a0a4406e80d3057a10444e240dd852210444ec4047801215cc0018b1d001a00fc03485fb0f3611a40238639057a166c4f18883021e28ca034c0030012003458e803f14f20a44203806901ba0b0c162803d0202000c58e8009001a00fc06e82a505420b0c15a8069080e0a44096813b02de055426b416f87320e1c4eb412d821e034c51a8bb7027e0df4096413b856a101c09d8155827e07dc1f3413b88fa0a84006848915f50376004857300d2101c001800d163a00fc53c82910e3e00f406e81018e0a129c27184a10ac210f4071c437169a1f3a070c7d7102a156c38d40dd80d20a444e080690006002458e857305220af44e980d3886e2d82034c407001200340018b1d007e1c7c03482b5003901a60048003163a1c7c3cd8407001a00fc2b98047057a007201fc155172900763cd86390c12220c28c8469094e034c384400380d20ab41508003068e00242b980dd001a007401f80e1052206f407180e98822103439c883e81c727144ec84230fc60af45b0403f8b3603a44898a1d00be00fa00ec069055a002406e842c8007002403480dd054215cc203829105560034527871f0202244c50e805f007e000c06e8a1d02aa0084489871f0ae6038c5cc80f7075e274c4e68835003a028c1c682f881c70df41b3839907520dac02f89d3106a007448684f50942028c17c804901f20c344e587f88147157441f83a51071007621c88128007002403482ab054215cc20380dd149e1c7c0808a1d1226017c01f81550042070400680e302f2028c4708b99032a077407c80f7075e0a8414889d3139a225400e813b057a0e241c6897f1182000c4b0401d88d2129c27185190ac205bc15e833d1346220c00e416f941210ec2de40a3807e0df41b383a90522274c051813b057a270209dc4370fb500fe02385e1071a00fa080c00900d203741508a4f001a06f4244829100121c7c2b9840701d200f4080813f02de123c04b84dd027620ba0b7c10f13a504061488573007a08a40ff81010e0a20bc24784dd027727341c48a0c820304044e0410f8e1210d43834101857a1f4c15d870b0b0a1fa2074c60904f605ba034c71f001201a4168807d122603565de810300760402034c10f01aa00242b980e9045208ac0ac805f00d2122c22e845b056501a6148837d00d2166c01f410f80121c7c08784891171043e06a80e9045212240ce877281d3119459f40d58e3e00241518573001a035409d80e182aa287401080e881ab) (ReplayFast.packedGroup 6 0x44001839901ca052610f82bd0291087e0d881e683ab00ec0ea810d8006004410f810c83430684305421f8486087a122c40b04ae06843bb424384ae1dfc488421f897e2442086c1e7103a04341c7811f07250436234860f0706152201dc011000607e401d82570eda04343b441f98c0a095c3b8403b8c0200ec2fe41d5802211fc00181ed03aa2b0423481f904ae1d8c3af839d0c9d075623481e703aa129c27184e90a160aec18782f7151a0ecc1e18383071e183a0fcc40b034217d20f6c32d10f62a9455c84630216045412241e787ca1e220eac76704ae17e20e7c2fd0fe106c615e81b08383098c32b41af837e20020d3c3c30cd210f2058c20f150d01be15e8b84802301bc05881a7056a004415e8003170a21e432141a7816201bc0d782bd072a03940d380d308d224020d7c0b100de0af40bb419b894e1504204819a82ef10440bb880f0ffa068650f85230a2e159429b811a82ef11a42088193035d05861bf864e821b11a42804097812e272a060c325043e2a2a058c01100de000c0d080c1072a233c1778161034e043446b8513142614940bb8035016207045868b488183068403780c0834306840e7839501ca069c112880700ea20f20e7c1a103621044403882307022eda0e4c3b917a212da0d8c41108d2127c27984a70a320f842298bd68343004403784110342052440741a18822089423481b101220e5425a8817034215442b7887b0a1e0a745158808836311a425a81af8a8a20020b5c70f02d6235a0d3c09104160e540d08943034702440d0895103d610b20d0c3d9113502ce5e984fc802301bc001801101660af415d82790eb9066e2508a13023502ce0598195881211a40c9c4391201025e2488400802301bc00880970182058425a810c82c3000c32180b1055103062088003018204340a4c8d7027b1454087c535035d043600180f904f21e2207ccae30712142c0ff40c18176235c2898a1304f2052a05dc2790ee102c61ca8673119e06540cb819303ce24f407c88d0812f01bc001846901760e540728225146a129c24f88070a3213a427983e1012e0f2c22980b10692088c1c48788816302c440b40bb9722000c2088469093e13cc25384e90a32201c11283e10796114c04b841f01620d2411180c08163069c3f3409787c2114c1e58343055a069c40b403795a214d414c8444802301bc01b8003012e059405d80e50006004417780b081cb101c46740b1839a0f7c1688003119e06540cb819302c222ec4688a4b016211a4253857d146a146427487211622073c18b8766812f004404884df038a045442c4011802202cc15e82bb0fbe1f8401dc3b91221004600182ef119e0f7c1688003080e025c00887730076067c058840708d2129c2be85190e422c44060c51d0f1102c6234827f176e15f438e409785ae1d6c2168096806f01bc01b8165000602ec208837d016102ee059870b057a0aec452875c81630bbc234857d094e2edc28c877116221c7201bc3df006e11fc0cd80bb0efa07e404a81a2806f101c03780b100061fb41ef82d108d204f40608037018602ec1208285021a043c072413d80de101c05880030fda07e40d0813f146a12c4059410f816611a40ea40e581ca28d42be84ba816302c4244819a812f11a404b8225036102ce1ef82bb0fed01be16d80b3039201bc107839708fe2ed408788e680df0aac05981c9027a000c2348641072e11fc3338407094e1464037800d065e013c396835280df01bc5cb814905f204e450b413d80de0f6c09e832f001a0e5c5a78352827b01bc5cb814906da04f20e4c1c903d903a612180e9022a2c82059c0b305b70e5c23f82a783962cd41b6816d011a091a0e4c39706aa0be459a41b18362010c0a382da81670aac00187ed072e11fc333840710fa07b40e4835308ca284416f816d0efa02cc3b941c988d20f7c15a8559059a08942a682a7041e06e4021857d03921cf20f6c39707be0d6c0dd407980f20e5c0f642ab85560b9a17cc16d011a1df2155c397166a05b415542ef896a1bb2173c3df095e2bd418c4269828e2ee20e4c147180a072413442db8e7a1cdc387872884d311a413442cf80061bd2105c2110415057e56f815f08650b0e21b8042835707e40d542c180462342159c11515390ac65378246855f023436142ad87c2220c22983430fcd0aae03c808d14760902154c2790ea10a9610882a382da15b20dac1b516250a5617e800e851b07d455542879576118443d428187e6207a13bc1cb0a0509a624f8bf7090d05fe0bf84c884bf10e432540e381c603c2125c1b704dd089e13e82790c91082e0b681c483ff0a6c1e441ad835a13020fbc3cd0a22145c5bc84d883c31b044a9867a83bf19ac140878683bb000c01241cd80162d420e5c32f125d025604a854e8387104449b41c1832607820dfc4730e9d06f64658ad4835f10e421e41a995fe0ce20d3c273061d06662338b4506a905de326864113ea192a0b9c45b02de022c547416f88c21c320acc2c700e62b320aac32b157a221c30d807e81630304058411382262c820a5c7690e1e1db2095c2a31551046e21c82950af1040617b8aa881df1acc58d40e98216092a06ec5b70b4216d43f585a68147091c05a8a66812b000c2ab408f800629da03ac389176d01c631882770d6101b6001817314e2261a02ec15b0451)) (q (ReplayFast.packedGroup 6 0x1fb415882cf802207dc15dc3870ae10ac60088b3d0fda0ab4236857106fa0ac41428115037a0802158c0110fda2cf4156846d0ae204944b183c114ad0ab63c6875705570a24146c40d0b890916235846d0ed2010c04b8770826b211c09a80d311c50896162836c844311fc1a682c71535080603d8b4283ef11ac236876e8387168412b8676819f081c0678143029e28e205dc1c30175072e1008a750849070e12a81c2830f061c12a81ca8147028c0eac2550519072e12c85d0838709642eb41878b52095c34540bb8b5e095c34840a384fe1a3200bc1d50b16095c3134011802211fc24583df0145004605d80171472299c23f8011016a061a0d0c181052e15ea0c3c207056105de0bb86bc8177005c23f801107be025405d416384aa1da20a2c3b9037e0a4c2a440bb830e00440d080bb02ee058c0a2877703861e220bbc2550ed902ee1ef80110836061c0d0841508fe122c1be806f0022061c0d0817702fe02ea0bbc18702ed06860d086bd0dae070c36341a183421a343608279032906860d082210361061e0e5801680970e5c23f8224802f004402580171472053c103824482ff104c238843903ee14dc21f818702fd0a8e13c819284ff095c2d5404b809600440f0827f082a0a8c12a84fe85470954037828d84b2174a13fc1e104fe0a3434680f9857a03e4208818e851b09e412b80210b55063e423845311d901be15e8ae309ca063c17a404b80de005c103804b001a0044122c47f0285090e12c85dc83930724347422184f21a3c34b829905260ee424d411b8236091203ac13b00e9072612b85ac834f09541ce418b84b217520b0c27104f21a220a0c1410d1e1a24138864e828309e412b824480df11fc00883df0836122c1be839103c20684037825904aa07d447a8a1480df06840f080d700de050206bc5b504ae1a5a037c469021e10e427182210526069a01dc6d70d9605843604017802e00ec1ef806f0147004420d406f840e11fc24582cf014500ee00b803b048600441ef847f00de02561ca822480df01bc2458407012a058c06b82550a39025620384691556058c59b8095083e129c1f1849482c7058c20a82550eee2ccc3b641638d7a1b1c2088b3281af11a412a80d704f61f442858561093e121c0e484f308a62f5c3b440d78dca2ccc371409595561a6404a406f86fa07f41ef816301ae01ba0a0c13d09b1035e1ef841b082a25f40c58023115501be1ef8aab0db6035a01dc01708fe004423483df0282090c151848b080e00ec3978494807711fc0fe848b080e0f7c01d828d0c2601bc10784a5136d0a8e008837d072a10441ef8141007609e45c2829b052613145774243802e072e23f801107be0e5c11241a594de15b2067c2071472141c2b6409588d2033c33d4017802e02540d28259082607d44ba8445057a14d42e185c0834b02541218011034a1af42d8868108220e340e541a585460e3c08f84110556283c29a853f13de130c27081a50d561caa155c9f30cf50a8e2d585a1071210440e5c27b176d025600b824300220254181825908d210545d781f50add0256181862508d202545728680812b0c0c31282a3120a049423f83df071e072c1c8832b012a25620e5c62505460e3c0e542a388d22b942d0425f84b209542dc42438022005c121825f04b209545d885d309fe008212fc1e11556097c13fc4ff04ae0e242d5425f88d2097c12b80cf0d19097e23480cf0b55090e00883df002e11fc121801103fa0f7c0b1825f03ea25e212fc01103c22aac12f8269873a095c1c185ac84bf00440f084690fa2142c122811f0791091632785ac84870e44112c41b091507860f0825904aa17620f0c5b104ae1a4a0eac25904aa163a0e5c7d10a160f2447983c283430f7c5c64017827e28e4008846907be005c0a082591556286a0a1c1710ad904d623884731001033e15e80ce81af11a42538bb70a320784346403b8076050c0a28bb70dc500ee01d8bb7028e19ea03ac47f026a090201dcbb70d19005e13485a1028a16e2008c03b00ea035c0d0801100060b0c00b81e705260a640e5401780060044161804305360a4c14c81cb002e17720e5c40914da15e20d3c39d03361dec20883b9034d035e03a803b0006072c1078a87155a06dc142842f01ae192c12f81d508122d2409f85651006242a0eac1b7000610bc06b881b0c95035e06b8542839700ec3ac803b08220a4c2e241a184f200ea03ac03b000601d414286ed033710242e240758006184c107847f162d005e208838f002e14341e4403b8022000c03a803b082211a4155819303f100ee00181d500ea00ec1c8832b01ca0d4c15a822515f901d601d81d50022000c23481a1033601d20d0c4690722039431e82b5044a064c311410d839609dc1b682a2807700ec086414988fe11942b6403b802200ec00181490342095c1ce41a188d2104408dc4e30ac214d408d8242829309140f341138216044a01dc011000606841cc80e5029200ea0d0c1d50022000c234841104fe04f446b82b509ce0df458a81a085530a742b8427f8c46079c30783b908e60e820eac1d50022000c13f821f05520aae1c68020855311a412b8a1b0ed909fe0ea80110006087c0ca807484c70af425a407583ce104403a8604843f0e440e6812f156a150c2c4842c83ab087c0ea424384ae193c3bd421f867e) (q (ReplayFast.packedGroup 6 0x21742a540418d26026c36b403b816e1e1a013c027000e007423f804100760e54048815d091617dc20383f5056a2d1c02f805701d20e2438c8b8503e611142b7853308da284c3b88c090ed503a620381fd01d207cc13d885b0add03a6074825503ea1b9c1db8a1481d32aac276867a80af11fc19985ff05420dda01dc041000e00ec1c4838302c61ae201dc05704f603a420b840d0cde00ea074c27b141e14cc29e8a130a1e0f2414b8b1508d611b40a581ae80af015c0748417022707d41dc8a148083009c003801d08fe0e5c245840710fa030402040e98d0603561dc808880830efc0fe80410706015c50781f304f61284253846d0efe217202bc6e504aa19f2020c0570081030619684e7058e0db40cc407b8d7e1dba013c007003a11fc04a8011000e09b40098383004e07dc3274027800e012c00e40138ef209543644007803a0264118801306261064333807b05da0304013880f1046160c3c4873508d6001a060c2ed013f103404f846b0325027e3b6809b88da0a8a044c3c303a62d9203dc47f00261064245837d003a199c189807b08d611b43b486e30ee20ee40f9840d142901ee00e801306261064333847f09160df403d8089162a10345f4854907660ee4393894f10be199421b83f3025a20aa044c6130fda24ac5288287157d01ee1df804108d611b43bf8771081a21c2020c07b081a1bb4020407b80f61bb404d88ee80f7064c020c81d0a91004e00e801100260e54072887d03ee01043c382a3107101861d988ee8083004400e8013072a233c43e81f704da21f4072856f05520e240f9871880270044136801d013208c403d81f700821e1c2bf85810e662084406800787020c9423981f30b0e211c2a884a7091e030454582bf056e13ec26384e100c2088c29d81d90252001c24e84ad0952004c14f885f0ade022424982e306c5021e21c84bc80830044041826d0082020c0fb8549077223a4413408387122d0203dc01d08fe00443338407010620e4399882100f607cc21c843f038214dc14282890a2e1f7420281651655020e00e839708fe020c0738b35152a05b407440838022020c1c18779104e1c9423688e8810700741cb801100ae09b40754057877e11b43bf886e808309b4375872508da193a00ec011003a1a54020805700c6078408d81c30226020c4958087082e103406b40838236044c008869508fe0f4c04f85cb010602ec24583b7080e28542a481f11555027e008869507a6044c107842d0c260f4c08d8549076e02ec43d8adb080e021e5c3819301ad020e23f83651532091a031c63d02b204ba02bc01d0226004434a81e1008211fc02b83990236122c2038063125600cc041406387a6018c108820f0371020e0d38b870281018e1e9847f153215b202bc041003a004434a805700c611fc00e80110d2a2a3c04180110d2a021c232821116c60d4a043c1e1034e2cec05d83bf076e27da041c47f04420fd40d2813706d9018e49581e1034e16fc039809f0ad602ec1df83b710d6152202bc47f07a6015c16482c706da0d3c06a405787a6015c23f8a4d026e2a640a48a6480af11fc54c8056803b0104031841917d200740438067151e0fbc19d8083044a0352098c439081a2802033c00b01260cdc1598066810f0104031801d08fe10641d6401d88fe106424581f9169604c41648715003a06aa031c011037a09b4031808703d90806206819283db07dc2a8850f037a07b427f83c883db07dc03a813b871e15c2031c0630022010410f8033055a095c03a4063802209b4031813a83cf1de412b860c827707dc0de80870575018e23f82a5002206f40318087810e047c2ed4087823e01d6236861f144e0a8a031c041002206f4136806300660ab4236857114ae0df41d98b5b04ee2c7a031c01104da010423f82dd002206f4031832d03da2944156846d0ae2295c1be8b6880c70efc5ad8a5708da0ac44324041808201d40f081e70832233c21c813b0722021c2068875123e0384031413b80ea07840208419119e0e640f3843903c2106409281f90eb610344b889f105aa182c08c866280eb04ec00b807502aa075608d894f038713fc1c4825504fd046e23581d50cdd044e12f81c280eb04ec00b811d027601d40fe847f010e1fb409283870732122c48d884d12be101c03181f1023501d603a81a7002e1fb4092811d040101d6089832d00e9080605d83bf076e213c54b41a7834e09a209dc0410586083c20c8be902760cec1e988cf07220df43f68125059e080416f42cf859e15c2161c0410fda0b6c10082c305bf177c27185610b3a11c421d8297092d0b3e428851f059d0b6e0208419119e04ec1c8837d0fda04941618571059f11ac0698852858710645f483d3037104ee02087ed0832233c09d8398840311b4323413b8832233c1be81f907a604ec1df820111e60b3c23682c310e50b3e327859684030efc092857108da1dfc427413b88c2044c09d86de83f31064467822107dd01060088041037b1e1c12b86188083004459e87ed008206f40aa81f70ae20df427f838901ca0a8c0fc41bd80222cf4167820f00222cf4092847f05be0b6c23f80110ae2138c1be856100f62cc4142820109320ecc0de42db88da2124158c78d05aa1de2020c011167a1fb4158815503ee15c41c4865f0fae0104301415587220552158c011167a) (ReplayFast.packedGroup 6 0x2c01a80ff014614c41e383d30c3a01e4029805b01b20164011846708fa11fc24280c901560e1c023400b801a002c5d040a389fa02cc2fd807901460c22059c419175a2b6203cc07900c6106456c40a382120fca04fc27316bd025e2d9800704a21a9a04ac92d0011024e00385e7049e16b2046c9cd011a2312048c411081a1e32046c2e9138d022e1cd83be810b11a43974083960a0dc203dc32b072211f431e82c7038d019e2e6824f0b45018e0a8800e80c31a3c12686a080970264012404188aa06b4558403b882e1112013c32b0da9006e1cb831908ba122a00bc1030c2d0046001813304dd001e008800708fe081c001814302a628e2009c11d07910046003800308fe033a003c027000e004c240848b072a04c406040078026005c0138007072a048c16040078022005c0098063004e001c0f080a30036061c24483a28037009c0f080170026004403181c30121001e00880170026018c003802707d20fb401281e10236028c06080ef15b2061c0bd830b01760ccc5ef81610401004e0098011004e00ec00d817307dd006e01381fb009601040038027002200ec3628013016611fc245839714822afc1be893f002e2dc41f58bdf022a008c0d481850036063404b404b808200ec00980170896042c1204041800e009c008803b0d8a05c201dc03b0912009c15780128077001c008802700760104244802300260234065404180820414120404180c205c201dc0110026001c01383ed01de0234120401b813208c40bb86d70d621b1c00d86928027009c0f0847f01ae0304009848b06fa0352009c027018211fc0038011010a004c1f682c701de0db42b6401380c2122441840118026009c008869509020252009c017004e001c008803b0d2a004c025807b00ce010415c8a4280cf00ec52182b510f1010635b82550ec9005e00b8211000e01040a8802708fe03bc2b64017802e11fc01380410126009c00b847f0172027c0208083011605bc1fa83ef00ce291c1bc80c48117005c045809f00822a3c600409f813e11fc00380270082031c24583ed03f62e9a063c0270082005c041809f143202e406380230189031e0468016817302e40b88716813f009c0208017013e1224059c47f0bf6019a04fc47f0127020c0338a47011a2d1a041ca11072e06ec1a982c7172d005e01381e1002e020c0ea4091800e009c060847f01120ecc1db80bb06662bb41d4809303d60bec564848900f102160f081c301aa035a041c027018207840aa80d7034e035203fcbbb00c101e6362800e80cf003c0b8821280c30f5c0a883f48083009c0088041044e00ec34a887d03ee01ec1c480110d2a12041ca848b080e2c5401d40418022009c23f8695002600ec20d848b072e04a201cc04115ad009e003802700720184240841916d60fc424583d507220b2a030c007004e00e40ab841900ce0fda01cc039000e009c0308395119e01e4091820b01222344063819f033a065c54f81e3038a137c0d1826480f321f41ca807e80c3009c00881bd00f201840fb84cf0712222c21c847101120ecc1db842b0aea228c2b8829711c50186008832b072218f416682a101ca222c0308ac880f300440de8125167a089c4258571071205542674039800e009c01c807904160e540e68ba100ff073403f810906e501fe0488085018d01e60088079006a02cc1904079837a133c1c481f7167a089c2b8404194b2243201cc481072204bc0e6887d021a01fa013c007004e055c01c847f08322dac30e83f10cce122c37083cb056a24fc1fb808b0dbe0df4142821302ca010403c808308d61034415877b04f210dc09a845111c5020e206880080f3091403c88230ef609e458a407988e220a2020c2850426059404580790ac213c45878041081a06bc4074041848a010203cc473096e2d24014883c808311cc069849713e226244a685610ac60d7c0b48517043a100c3b840278022009c02081f700f220843ff87ef16fa0e2407587850a92161c17b83b3064501e60088027008207dc03c8b770fe603a440640798106010601380390cce0e5c203801101ce010403c809f16b623ba04fc383107101e61df8b5b13ed006e192801a804f027c0038039002201e40fb80d10ef2009c41340d1800e027c01c8079006a0c7400880d1101a20e41c0840d08720b544f6848913e1006e16a8439081a11cc22482890ac2158c26a84f90a2e080c2bb836100361012068c007013e00e403c8083802207dc0418144813f0344008809f025201063bc8041104d027e0ef809f107104a61dc80830112204c3388b550f19034623f8039072e0a9a01cc0070252055c01c847f08322dac09683f1115a122c230871501a22a3a094c011037a079c1c18011111600440f380d5037900e609b8129000e055c23f861d054a00e45cc828f166104de0038129025b11fc20c8b6b09160b241cc4129802206f40f38b3d070600440f381bd07720f142848a130e1e222a074c55109ee2f8206bc1c904aa062a060c0d704aa090a05bcab70dfd0066255801881370f4c43d409791d627f202bc02d0ace2a9a020c46d004f1034151401d881a025a003c007004e00740bb846b05da138c020841704aa043c3c44041813e1b5a00ec011000e00ec17681fd003a11fc1cb848b080e030443e83bf0dd207cc02082550eee1e243bf84770872)))) (q (q (ReplayFast.packedGroup 6 0x1b62026c04d01ea020206dc8a10306257206cc32b0651035e1dc8473051204741c180de81a7093400e40d183ea1112067c0450193000c042409f871e0e340234085818e00a6068809f019e00a404d85b315b202142d0409f819e16c4014809b0b6603440648469027e2cdc3e885b70ac215442438a350a0a0f2c15a815f0b5e0edc04f80f10b4a0c0c2d540298b62032404d85b301a200a42d68a5f01a500a6064809b0b6600a42db87d10ac21e3a014c5a901a2032404d85b30b6200a404780d3836216aa014c0c9013616cc234855109ee1f442b080d10a520f6406985a501e20a2c01483b7060216ba069c0d1013616cc1818207029a16ac53585ac81a303442d580c9013616cc0d885b081a3001c2c585a5013616cc20880c908d20a2c23a85b1129e2acc0be84b916ae0df42d78a13076616dc0718b1e81930324067c09b082216ca064c09b0b66032413885a704fa162c33085ab057a082413d85a1019e1584068813f07ce146c27b80d314ce16941258b7f086e16da069c09b0b660af402f834b071216c2068c09b0b66032413885a704fa162c33085ab057a082413d85a11596062402f81d10b6e2dec19385ae819f145453d8b0b07cd032613c80448137026c24480ce8137033c1be80c90b560344069800b0b42035c2db8a05056a09ec5e6809b0b5d035e06880d30016168406485ab08d6107401985a704ea129c29580dc81a30344069c58b0b62033c1be80c90b5611ac4a740d18b5203242d585b1157e0c2c2d780d107660fcc1d48a8f15b503462d880cf06fa02242da40cf819e16b42da80c90b562bcc2d840cf8b6203242d5838908fa16d404483b3076e16bc19980828193032403d85ac819316c450385b4818f001c24640c181e6202a05ec789081a001c3a488f1017710e452240b988f210e414581c0816f02cc00386a5049a1a4a059c007049e09543a440b183ea00ea043c007010d02ae09c81e4812f000c358800700f1021e04380790d61021e0018755049a1e5a03cc24f0f2d01162ec807908fa01141c8832b0bba11c404383b3076e301c1ba85d703d60dba03cc5d508e623d404385dc808b24cc04b80450b722ec45944045812e01e402282890516010c2e785cd100a083c29a853301da177204bc40d0bb901e62e285dc80cb09642464035886e00d202ac8d914b6015200ec00700f200742a3874904b2000c352401d80f2007403280ab0006096404b406580f2001c2348065023e095c12c80a915ce0df4208857107920a642144065877211cc03c838508d2047c03240a38526138a04ec00704b21a7a018c46b08da1d0a00ec007003a01e4018800b0bf615545c080b7023e095c0598742806301e4058809d08da11ac00e8007023e0964018874301460ee4425810910d500c600380308163001c12b82590e82000c34e409d80f2047c00e8079000e02c412b8259014602a4573837d013902a63a280030d4102761e4850b09e20272051c00701462eac3a2409d80f2001c04e874300061a7a04ec2b90696017c054809d01f625144498a29125102c603c8385077211cc032c0df05262e92018c00317561a7a00ec079000e049400e80a3023e095c0188b9d073a212c2b8403180f2096408f801d0146049400380030a5e0a0c350884b0a89007600e8079000e096405880030a5e1a7c314869d050619e4235806500622a8a058c07904ae001c3a1863f08d60e2c4a7401d824a01e4003801d023e095c0588743173a02ce235838b0ae102c603c82590bf6001c0018a21041a0094408806d0d520b641fc401d8bf601e400380a302421bfc1eb83d30e26095c3a2874d003a010a055c00704ae1d2a03cc00700f2028c2f384730bd60ee404385ee81470e44573409386fe11ac3274079800e01e42f685e50bd60e242358093094e253c2b88b150a9212842c8829d082e0ecc1db84410b4a17a421b8be9050217c2049c00704f209ec2e6852f0b7501e600385e50bd60e2407c406b88d228d42a888ed027e13dc53f40678e8a0eec3a340638126000c2ea4053800e014a02cc9d1138e0bac4624045850a0a2c14485cd0162173a000c06300b205d4033800513260114463806b000207ec4d9406b80b207ec265404580ce01640ba878b046e012c2d2807700b205d40318067000a011446380bd0f16259411b8629023a1a92022c05902ea018c0338005132607ec4d984cb000301140f48105000224e2033c02302ea266c0c188d280c701645428a3703b6016459281030995016e01184da80b30444361829100b228dc02d8175003e005c08880af09b6169403184390b69018e4cf823b1295016e0ed826080b3008c0888107019602bc029ca0300cd011e00387ad049a093c3b680030d7900a623a8029085a16da01ac3cf03950036126868c8017002c29680fd009a0034589815117410036006800b0a5a03f40268047006a014c03182c5063e1fc4580826716e5014e005852d01fa01340238059151e0fd4162800f0366014a02cc00b01fa14b4026800d008e036c0c883a709f90036005852d01fa0134006848307ed014e5b984fc801b002c29680fd009a018c24185fa8017028c005804707a611ec00684831409003600580a307a6011c23d806b00a6055c00f800d07da0b64242812680a7028c30e8ad8808f003403181b5001d003616281ce8017) (q (ReplayFast.packedGroup 6 0x3c02983df0d76009415e806700a21aba007c021001e0a2c118802f0822015407885610a2a2e2405e80dd0ee90156007877f014a01f40ee8055012a12fa029c02f009d0146138806a807f002c12880ce805f0934003802f0f5600fc13c87bf08da2e0a017c007007e00bc0108a55095e1ed415a87bf02d61f0a01fc02f004200fc1cb831908ba001c005824d09161a8c20c87c0807f093400387c10f5600bc13c846d09c614d43df80930f6a0c4c05886a2805f086c03280ea804b00843698a7d082210dc01a88450d6900860178025004200fc003800b00ca014c12686530f2a1a8c2f480d70f6a0c4c0284053804201940058007005e009401f86450ea61d1c348804501ae01ba017c021017a093400387be804b008401280bb005e0094126805c805f0094010803f005e0a2c029804501ba01be3ba83130f02018e3c1846904a500be126802580c6001c3df800b0d4600943e2803f00421d1c23684e30ac201942f4802f00a31f040ca87c2805f0c4c3c787b4804b00fc010874700161a8c23680650bd200bc3e083c708320c4c37c8a050f6a009404987a105921eaa017c46d0aa212cc01780510f8500be09f8223028e2dbc37c802f1525018e00380210c8a0934329405d8042013a029c0650043000c01080530712002c366405380f201ba010c0790006018c01f802100ba000c0294079814a001c001800b0d460944014406f8006018e00586ba80bb001c001803f00161a8c128809b014a1aec23582530da1016e0018057801603ba029c00b0d9d00fe005803f000609f4317403f84fa00fa027c00b0d2100fe13c864480770b4432c89ae805b102405c402b8016031a013c02b0006009c3bd402b80161b2a013c007049a1eea012c27b094e039c263813f0181004e0fe8013004a04ac56e4025814a056c1168a3709ae01fc0274013947a053c444400b849e004c20b800704aa002c19f8025072e0294059874d140e10e40fa874501c6110c23e832b008614cc1a983d31426009c224873e804b096402b8013001609540bc800700a617bc5d581250b22281c08e806308fa0cac012881901b5002e12a80070016015c01682590bde022450383b3076e018c01f847d005500b604f805a8017004c20b8179000e01bc005837d005a11ac1c487c90872038437d815b00ba2b7451b80230abe0a44517808c805b004c005837d00de105c00380470f620e0c0fa84390f52110c23e85331426288c5b28b4907660edc0418ba2801701bc20b80070016011c06881f50a7a285428783b907921ea414d839510d215ba005c255082e002c0098179000e00b43d181f500760ad456e81fd0de609ec213403b800e01e4521879e805b105c0098179000e0ae403c81f5005a00ec3db87310a6901e6003839503ae00044ee83ed045d01be12a8417000e02cc3a18389005b034429a853d11b6143c0ff4013882e001c0098079005a1f1c0238ae103ea14d401d402d84aa01e40378013082e00b41ca80f280f301bc12a8007014a1d2c0bf874c80df004c02b8259082e05e400380530bda07d4234806f05e6179429a8515129e2e242c8401382f2004c20d801c80b70e242f24057800e09642f5401384aa004c02b80a50179015e12a8417000e0e0c02b80a50e95015e0038469014a1d1452a81f5173a15ba009c255082e001c02b801307121ebc23481f50ade09c413e879314c2194202bc255082e001c05e87c7008e0af4035827104fa01e45308654801705e4003800b00ae0e5402d80f3017a1f1c023800100422974138809681e705e400380130002297449680f30f362732079c00708d201bc3c982711629016e00380a514aa02f43a5863f08d2253a02bc00b000e015c05280bd02261d1202bc007005a02f43e387b7008e00845998271027e28dc03c402d8026001c01687b90f5e015c0d08b090f3100b6003846900de05143d44013800e1d0c037874a8017001c0058359073e02f43a28a070e99002e0bc8007005a0e540ba800b045a07f402d400b817a00c43a6843903ea038422186dd0a7a002c28780130c7d00b6003802d0e8a1ea43dd822d08d610e407086f6805b001c0168047140e1ec2016c0f3000e1d343e4822d005a1bf429e8a0e81e711ac0038a07017a08b421c80e10df503361db83bb0f6d00fe1278007019a1f0412a874704b200fc05287bf00de1eaa066c24f000e09543a380f301ea056c37c8007049e07bc13d82550e8e11c420784390382043c1428289098603343ca40f5849e001c12a8747146e0aac3ca406f882e0e24037403f800e00fa079c007049e1f0a077c0070d4503b6003874681d7001c5c540e983e6154a073ca4d056a040412440e583d60dc205dc24d017902ae032804480f706dc21840738ee2000c360401184120042033c209049501961288257000e019c31f80650d0e026400e841902322e743a58469027602f2033c065000e1a1c04c801d080e10643a6874b079a001c09e819b01762d941f0828907660ad415e873f0e862cbc31e806680cb05e4003809900c9003e31e812f000e0cac23e839106520a840398a5f0156003c0728a6502722c4c03d821881570cac085812f00e603dc1c8847d0c7a0ddc150800f14ca02aa072c00f135a2632071c3d1087e14dc2998517142625540b38b6505a625bc3a140dd870606fa040c633023a) (ReplayFast.packedGroup 6 0x4244b5400b8016001c030400980120004009828b08ea000c00e847d072a02dc1c487e515e20ecc01d80e500510076004800b00020934009828b0d1e0e040df80b680270074004824d00020a2c04880bd0712004c2e2878c803b000c004824d067e00041458313083202f428e81bf0262009a009c2bd082200dc0c740098002001c001800900161a1c00983130e960af400a40138012000405e8007001602a41c080d50e990026009800904f20cfc0058007006500260098007070209e4235800100121064098801e80130e04003801d001203543e3401f8c9e1f22009c2790006004c00f846b00430804013401f84f2000c00081d70626101c2358007003a064c004401d857a12d40d887c8802711ac005800700021a840eb80b70712101c58a400d8016001c006400f8016001c0074009800e013c3e640038002000c0228007001201d412685ef003a014400985e6803b001c13185e480270b540098017066227944a0835d1221004e24480010025002600080090055006621b87bc802f014418a8976802b1d2c25a874c80231d14013828b05190036006869e801f1ec4126807280131064009400588e211cc013400380ca00060038003001600040288011001202140eb8407000a011c043846b04e2064c36b40058016000c0008009010a075c2038051000a003c1c485c50d81003e005800300020024042839500220a4400289cc8013000c04c80210002014400a838b00220a4400280170012017c00c8049022e040c01c803b001e0ecc1e280df0a16114443f4019820a258c05688c48013005c0088291000a029c0828008802b094404e4001804a005c00282dd00b200042448068800300540828315002e0074052800b000a000c02c896308360fb426b822f00be02d401a80190001007600a800b000a000c04288d9003d0056036801480331b1c1c08046802b000c0058015010a029400280191262210c00e81170046005c062805f00aa11d4119803c8047007408b8003001600540208084803b000c0058015010a02940028023003a018c025401d8046000c00280150016021400c8931008629741158465124608f402986ad00b600bc06f83b30039016e001805c80a7001402980228087008c00c80051246000c0058015010a02fc00081091276029400183b907121ae2011c019000a248c49880030016005404280a50d8e1a940238233004602fc1c080008047000c3638085014a011c1928475000a210c498822b08ca008c1d98867126a0ffc36b40239276008c00ec103001d006600e80030016005404280a5000a086c08b8019047608fc11a8855007a01061be8017019500f608b80030016005404280a5000a004400b80c500be01dc01a86c7010e011c0388325068a13bc50984d308b22d6412e80410842020201ac003006a06043164035823a18aa00cc00b0d421a9401a869f09a200640c0401d8006002c002806700b6019c001800b002a02140528005046e08ec01e80c3115e02fc117822b021211941068995003a008c02187b305ae263c172823880cf000c0058015010a02940028063007a000c0058015010a02940318109132a0d7435c83890d8d018e35086a506fe1a7a02ec37d168d016e352804b889a1a8200ac0030096001404c801500120124092807d0731015e01383b90f9100960088290803f009400f8105014d009600f80088047000c1dd83b70d8d007608581030189005e0018022800b004400380030009004600b801103ae0072008c00300ae008c00e80a514ba017c00b80070022016c4ce80251291016e00e80a514ba017c003801100b622cc012889280b700740528a5d00be016c003801105d626644a080258476015200ec01d0016016c00b8209000609ac0ee80c9024a241444c88a105d625a200ec00b14c203240ee8209000e09ac330805b002e0044012889900ba223c17182f11162224411d801c80bb082402e847d0cc215342aa84a480bb002c53080c903ba08241358661004a0e64057405b84120b7423e8a7305b1005e00b8057841209aa00bc20904520de402b8489002e032a02bc4890016077406480af004a198409240558016001c001821b01521a940d0869e80a711cc1c18b2680a30e4423e80d9144a18f2027c24d0f190136013840b0f71003e1d5800e80870ec4007403f85fe003a01dc333001d000600180008027019400940358016096a019c69f01261a92017c3b7149100b6196800e80530ea4007402594ba013430b40218016021412886a4800b002c002401381a60112007c0250006001c00780210016015c367828b04a200a426b8a610026056c14880e91361009601780250eea1e0c50380bc804b00bc0078781004a0c4c0274025805e02aa007c00f00b6003c01780ec801f00bc0078025001608c40198291001e000c07481fd005a0a2c1ef8021011e00ea019c02f0042298401f402d801e11a40178021005a00cc01a86e7008608143a9403588d2003c01680210066000c005867f0d5e0814369402d804200bc0168b1d0ad200fa016c02f001e0096373802d0f05003e0078003005e00943a9827100c50096012824b08c62a22012c00f000600bc012876100860f3c21b8844804b009410a8217004200bc0078003082200d4021829500f50096010802f001e000c20880350496010a007c00b0822))) (q (ReplayFast.packedGroup 3 0xb8416689de8027002c006841900060e5c003801700a2000400280130116033443589f713ce0b845698015070609e401040058016003420c84070006001c0288001000a006402b84390b8a043c43680a28033000c1cb8007002e01444fb89e713fe2b4c1c18018800b014400283970766022c0168a3106a62e7415a801508da152c21b80190a8a1f2a009c03f085900360068003072e122c22e835500161bc45f48b96801b00040018397000e005c05082b5002a11b400d8b9d00a200340268193004d003600380010006006c5ce854502621f22005c001016e0004004800d00a2002c001839707060ee40df89f7052e) (q (ReplayFast.packedGroup 2 0x41268003000e0e5c005843913f5002e0288383002100160048005001e001c0048001000a1d0c13c8031040100160018397001611841aa83db0009002e005800d0832000c1cb8013002a0cbc1a98be5085a001200ac003072e001c005800d0832006400b80510116033400a4019805a2ce200ac9f713ce) (ReplayFast.packedGroup 1 0x100120014145828d001d0006002824d000201441458003004e037405e4003800a093400080bd000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21260 : (runProg 6 (evenMask 217) (s21260,get4 s21260 0) p21260).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H4_R1_H1_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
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
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4653 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z6037 := (m.poolC false [5, 12] [57] 0 0 (by decide))
  have Z6197 := (m.poolC false [10, 30] [57] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6289 := (m.poolC false [12, 54] [57] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 34] [57] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 54] [57] 0 0 (by decide))
  have Z6413 := (m.poolC false [18, 30] [57] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6517 := (m.poolC false [23, 43] [57] 0 0 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6641 := (m.poolC false [34, 46] [57] 0 0 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6689 := (m.poolC false [43, 46] [57] 0 0 (by decide))
  have Z6701 := (m.poolC false [46, 51] [57] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6709 := (m.poolC false [51, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h32 h36 h40 h46 h54 h56 h63 h64 h66 h79 h94 h100 h115 h124 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u69 := (R u79 (R u71 Z324 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u87 := (R u79 (R u71 Z330 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u15 := (R u79 Z705 79)
  have u92 := (R u28 Z1394 28)
  have u96 := (R u32 Z1606 32)
  have u120 := (R u56 Z2878 56)
  have u57 := Z2931
  have u121 := Z2932
  have u60 := (R u124 Z3071 124)
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u127 := (R u63 Z3211 63)
  have u112 := (R u128 (R u126 (R u124 Z3302 124) 126) 128)
  have u104 := (R (R (R (R (R Z2081 u72 72) u100 100) u103 103) u112 112) u120 120)
  have u119 := (R (R (R (R (R Z2876 u87 87) u103 103) u115 115) u120 120) u127 127)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s21260 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5756 u115 115),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u57 Z1239 57),(R (R (R Z7848 u40 40) u104 104) u119 119),(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2634,(R Z4861 u112 112)⟩,⟨⟨(R Z488 u66 66),Z6732,(R Z488 u66 66),(R Z488 u66 66)⟩,(R u62 Z1519 62),(R u121 Z3060 121),(R Z5066 u112 112)⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R (R Z7027 u40 40) u104 104),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,Z1914,Z3737,Z5224⟩,⟨⟨Z976,(R (R Z7534 u40 40) u104 104),Z976,Z976⟩,(R u36 Z2244 36),(R Z4651 u112 112),Z5391⟩⟩,⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),(R Z5796 u112 112),(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100)⟩,(R u28 Z1299 28),Z2732,Z4890⟩,⟨⟨(R u28 Z552 28),(R (R Z6788 u40 40) u104 104),(R u28 Z552 28),(R u28 Z552 28)⟩,(R u65 Z1689 65),Z3335,Z5093⟩,⟨⟨(R Z780 u15 15),Z7189,(R Z780 u15 15),(R Z780 u15 15)⟩,(R (R (R Z1976 u104 104) u110 110) u118 118),Z3787,Z5277⟩,⟨⟨(R Z1017 u92 92),Z7639,(R Z1017 u92 92),(R Z1017 u92 92)⟩,(R (R Z2319 u46 46) u61 61),Z4751,Z5456⟩⟩,⟨⟨⟨(R u7 Z336 7),Z6037,(R u7 Z336 7),(R u7 Z336 7)⟩,(R Z1388 u92 92),(R (R u56 (R (R Z2902 u40 40) u54 54) 56) u64 64),Z4938⟩,⟨⟨Z587,Z6848,Z587,Z587⟩,Z1729,Z3527,(R Z5152 u115 115)⟩,⟨⟨Z875,(R (R Z7273 u40 40) u104 104),Z875,Z875⟩,Z2145,Z3833,Z5316⟩,⟨⟨Z1076,(R (R Z7771 u40 40) u104 104),Z1076,Z1076⟩,Z2461,Z4774,Z5482⟩⟩,⟨⟨⟨Z450,(R (R Z6581 u40 40) u104 104),Z450,Z450⟩,(R Z1471 u61 61),(R u121 Z2961 121),Z5017⟩,⟨⟨(R Z650 u69 69),Z6920,(R Z650 u69 69),(R Z650 u69 69)⟩,(R u36 Z1820 36),Z3619,Z5197⟩,⟨⟨(R Z915 u66 66),Z7453,(R Z915 u66 66),(R Z915 u66 66)⟩,Z2213,Z3882,Z5365⟩,⟨⟨(R Z1123 u94 94),(R (R Z7810 u40 40) u104 104),(R Z1123 u94 94),(R Z1123 u94 94)⟩,(R Z2581 u54 54),Z4799,Z5708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5763 u115 115),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u121 Z1268 121),(R u56 Z2667 56),Z4868⟩,⟨⟨(R Z514 u15 15),Z6744,(R Z514 u15 15),(R Z514 u15 15)⟩,(R u63 (R u32 Z1557 32) 63),(R u128 (R u124 Z3114 124) 128),Z5074⟩,⟨⟨(R u79 (R u71 Z740 71) 79),(R (R Z7048 u40 40) u104 104),(R u79 (R u71 Z740 71) 79),(R u79 (R u71 Z740 71) 79)⟩,(R (R Z1923 u69 69) u103 103),Z3758,Z5231⟩,⟨⟨(R u28 Z984 28),(R Z7566 u119 119),(R u28 Z984 28),(R u28 Z984 28)⟩,(R u36 Z2253 36),(R Z4695 u115 115),(R (R Z5398 u112 112) u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5803,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R Z2743 u54 54) u61 61),Z4906⟩,⟨⟨(R u28 Z560 28),(R (R Z6801 u40 40) u104 104),(R u28 Z560 28),(R u28 Z560 28)⟩,(R u65 Z1698 65),Z3372,(R Z5097 u115 115)⟩,⟨⟨(R u1 Z830 1),(R (R Z7197 u40 40) u104 104),(R u1 Z830 1),(R u1 Z830 1)⟩,(R u57 Z2095 57),Z3805,Z5281⟩,⟨⟨(R Z1021 u92 92),Z7658,(R Z1021 u92 92),(R Z1021 u92 92)⟩,(R (R Z2342 u110 110) u125 125),Z4757,Z5464⟩⟩,⟨⟨⟨(R u1 Z398 1),Z6321,(R u1 Z398 1),(R u1 Z398 1)⟩,(R Z1392 u92 92),(R u57 Z2935 57),Z4946⟩,⟨⟨(R Z596 u92 92),Z6853,(R Z596 u92 92),(R Z596 u92 92)⟩,Z1755,Z3533,Z5159⟩,⟨⟨Z891,(R (R Z7285 u40 40) u104 104),Z891,Z891⟩,(R Z2161 u46 46),Z3861,(R Z5320 u112 112)⟩,⟨⟨Z1081,Z7778,Z1081,Z1081⟩,(R (R (R Z2480 u40 40) u46 46) u64 64),Z4778,(R (R Z5489 u112 112) u115 115)⟩⟩,⟨⟨⟨Z459,(R (R Z6673 u40 40) u104 104),Z459,Z459⟩,(R (R Z1495 u94 94) u125 125),(R u62 (R u57 Z2970 57) 62),Z5032⟩,⟨⟨Z657,Z6930,Z657,Z657⟩,(R u36 Z1827 36),Z3675,(R Z5201 u112 112)⟩,⟨⟨Z938,(R (R Z7469 u40 40) u104 104),Z938,Z938⟩,Z2222,Z3886,Z5373⟩,⟨⟨(R u7 Z1135 7),(R (R Z7825 u40 40) u104 104),(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2589,Z4805,Z5713⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z5770 u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u121 Z1276 121),(R u56 (R u36 Z2678 36) 56),Z4872⟩,⟨⟨Z529,Z6757,Z529,Z529⟩,(R (R (R Z1601 u87 87) u96 96) u127 127),(R u63 Z3228 63),Z5080⟩,⟨⟨(R u79 (R u71 Z748 71) 79),Z7061,(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,(R (R Z1946 u40 40) u46 46),Z3763,Z5262⟩,⟨⟨Z999,Z7598,Z999,Z999⟩,(R u124 Z2271 124),Z4736,(R Z5408 u115 115)⟩⟩,⟨⟨⟨Z267,(R Z5819 u112 112),Z267,Z267⟩,Z1341,(R (R (R Z2769 u118 118) u119 119) u125 125),(R Z4914 u112 112)⟩,⟨⟨(R u28 Z566 28),Z6811,(R u28 Z566 28),(R u28 Z566 28)⟩,(R u65 Z1704 65),Z3428,(R Z5108 u112 112)⟩,⟨⟨(R u65 Z847 65),Z7218,(R u65 Z847 65),(R u65 Z847 65)⟩,(R u121 Z2119 121),Z3823,Z5288⟩,⟨⟨Z1046,(R (R Z7700 u40 40) u104 104),Z1046,Z1046⟩,(R Z2347 u125 125),(R Z4761 u112 112),(R Z5468 u115 115)⟩⟩,⟨⟨⟨(R u65 Z422 65),Z6341,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u32 (R u28 Z1400 28) 32),(R u57 Z2940 57),Z4956⟩,⟨⟨(R u79 Z626 79),(R (R Z6869 u40 40) u104 104),(R u79 Z626 79),(R u79 Z626 79)⟩,(R (R Z1764 u66 66) u100 100),Z3581,(R Z5167 u115 115)⟩,⟨⟨Z897,Z7298,Z897,Z897⟩,Z2177,Z3874,Z5330⟩,⟨⟨(R Z1098 u54 54),(R (R Z7789 u40 40) u104 104),(R Z1098 u54 54),(R Z1098 u54 54)⟩,(R u57 Z2518 57),Z4788,(R Z5499 u115 115)⟩⟩,⟨⟨⟨Z472,Z6701,Z472,Z472⟩,(R u62 (R u32 Z1504 32) 62),(R u63 (R u57 Z3029 57) 63),(R Z5042 u115 115)⟩,⟨⟨(R Z677 u46 46),Z6939,(R Z677 u46 46),(R Z677 u46 46)⟩,(R u36 Z1834 36),Z3708,Z5208⟩,⟨⟨(R (R (R Z966 u67 67) u87 87) u115 115),(R Z7488 u119 119),(R (R (R Z966 u67 67) u87 87) u115 115),(R (R (R Z966 u67 67) u87 87) u115 115)⟩,Z2236,(R Z4235 u115 115),(R Z5377 u115 115)⟩,⟨⟨(R u56 Z1195 56),(R Z7832 u119 119),(R u56 Z1195 56),(R u56 Z1195 56)⟩,(R (R Z2608 u118 118) u122 122),Z4809,Z5721⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5789 u112 112),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1282,(R u124 Z2707 124),(R Z4883 u112 112)⟩,⟨⟨Z546,Z6762,Z546,Z546⟩,(R u32 (R u28 Z1617 28) 32),(R (R u63 (R Z3234 u61 61) 63) u64 64),Z5084⟩,⟨⟨(R u32 Z770 32),Z7075,(R u32 Z770 32),(R u32 Z770 32)⟩,Z1957,Z3780,(R Z5270 u112 112)⟩,⟨⟨Z1008,(R (R Z7613 u40 40) u104 104),Z1008,Z1008⟩,(R (R Z2290 u100 100) u112 112),Z4743,Z5425⟩⟩,⟨⟨⟨(R (R (R Z295 u66 66) u69 69) u72 72),(R (R Z5838 u112 112) u115 115),(R (R (R Z295 u66 66) u69 69) u72 72),(R (R (R Z295 u66 66) u69 69) u72 72)⟩,(R u28 Z1347 28),(R u63 (R u56 Z2830 56) 63),Z4927⟩,⟨⟨Z579,(R Z6817 u119 119),Z579,Z579⟩,(R u36 Z1723 36),Z3500,Z5148⟩,⟨⟨(R u65 Z854 65),Z7261,(R u65 Z854 65),(R u65 Z854 65)⟩,(R u121 Z2126 121),Z3829,(R Z5298 u115 115)⟩,⟨⟨(R (R Z1070 u69 69) u87 87),(R (R Z7723 u40 40) u104 104),(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,(R u63 Z2407 63),Z4768,Z5475⟩⟩,⟨⟨⟨(R u65 Z430 65),(R (R Z6513 u40 40) u104 104),(R u65 Z430 65),(R u65 Z430 65)⟩,(R u32 (R u28 Z1411 28) 32),(R (R u57 Z2948 57) u61 61),Z4969⟩,⟨⟨Z632,Z6892,Z632,Z632⟩,(R (R (R (R Z1814 u67 67) u100 100) u103 103) u115 115),Z3594,(R Z5174 u112 112)⟩,⟨⟨Z905,Z7407,Z905,Z905⟩,(R (R Z2187 u110 110) u122 122),Z3878,(R Z5335 u115 115)⟩,⟨⟨(R Z1102 u54 54),(R Z7796 u119 119),(R Z1102 u54 54),(R Z1102 u54 54)⟩,(R u121 Z2550 121),(R Z4792 u112 112),(R Z5546 u115 115)⟩⟩,⟨⟨⟨Z479,Z6715,Z479,Z479⟩,(R u62 (R u32 Z1513 32) 62),(R u57 Z3033 57),Z5058⟩,⟨⟨Z689,(R (R Z7004 u40 40) u104 104),Z689,Z689⟩,Z1879,Z3719,Z5214⟩,⟨⟨Z970,(R (R Z7517 u40 40) u104 104),Z970,Z970⟩,Z2240,(R Z4571 u115 115),Z5384⟩,⟨⟨(R (R (R (R Z1232 u72 72) u87 87) u96 96) u120 120),(R (R Z7844 u40 40) u104 104),(R (R (R (R Z1232 u72 72) u87 87) u96 96) u120 120),(R (R (R (R Z1232 u72 72) u87 87) u96 96) u120 120)⟩,Z2619,(R Z4854 u115 115),Z5739⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5757,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u57 Z1242 57),(R Z7850 u119 119),(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2635,Z4862⟩,⟨⟨(R Z490 u66 66),Z6733,(R Z490 u66 66),(R Z490 u66 66)⟩,(R u62 Z1520 62),(R u128 (R u124 Z3102 124) 128),(R Z5068 u115 115)⟩,⟨⟨(R u79 (R u71 Z733 71) 79),(R (R Z7029 u40 40) u104 104),(R u79 (R u71 Z733 71) 79),(R u79 (R u71 Z733 71) 79)⟩,(R (R Z1920 u69 69) u103 103),Z3738,Z5225⟩,⟨⟨(R u28 Z978 28),Z7535,(R u28 Z978 28),(R u28 Z978 28)⟩,(R u36 Z2247 36),(R (R Z4653 u112 112) u115 115),(R Z5392 u115 115)⟩⟩,⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),(R (R Z5797 u112 112) u115 115),(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100)⟩,(R u28 Z1302 28),Z2735,(R Z4894 u115 115)⟩,⟨⟨(R u28 Z554 28),Z6789,(R u28 Z554 28),(R u28 Z554 28)⟩,(R u65 Z1692 65),Z3351,Z5094⟩,⟨⟨(R u79 Z785 79),Z7193,(R u79 Z785 79),(R u79 Z785 79)⟩,Z2083,Z3789,(R Z5278 u112 112)⟩,⟨⟨(R Z1018 u92 92),Z7652,(R Z1018 u92 92),(R Z1018 u92 92)⟩,(R (R Z2320 u46 46) u61 61),Z4752,(R Z5457 u112 112)⟩⟩,⟨⟨⟨(R u7 Z339 7),Z6197,(R u7 Z339 7),(R u7 Z339 7)⟩,(R Z1389 u92 92),(R (R u56 (R Z2903 u40 40) 56) u64 64),Z4942⟩,⟨⟨Z590,Z6849,Z590,Z590⟩,Z1743,Z3528,Z5153⟩,⟨⟨Z877,(R (R Z7278 u40 40) u104 104),Z877,Z877⟩,(R Z2157 u46 46),Z3835,Z5317⟩,⟨⟨Z1077,Z7772,Z1077,Z1077⟩,(R (R (R Z2475 u40 40) u46 46) u64 64),Z4775,(R Z5483 u115 115)⟩⟩,⟨⟨⟨Z452,Z6589,Z452,Z452⟩,(R Z1472 u61 61),(R u121 Z2962 121),(R Z5022 u112 112)⟩,⟨⟨Z652,Z6923,Z652,Z652⟩,(R u36 Z1821 36),Z3620,Z5198⟩,⟨⟨(R Z916 u66 66),(R (R Z7456 u40 40) u104 104),(R Z916 u66 66),(R Z916 u66 66)⟩,Z2214,Z3883,(R Z5366 u112 112)⟩,⟨⟨(R (R Z1124 u94 94) u118 118),(R Z7817 u119 119),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,(R Z2582 u54 54),Z4802,(R Z5710 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5764,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u121 Z1270 121),(R u36 Z2669 36),(R Z4869 u112 112)⟩,⟨⟨Z522,Z6749,Z522,Z522⟩,(R u63 (R u32 Z1560 32) 63),(R u124 (R (R Z3121 u92 92) u122 122) 124),Z5077⟩,⟨⟨(R u79 (R u71 Z742 71) 79),Z7049,(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,Z1924,Z3759,Z5258⟩,⟨⟨(R u28 Z987 28),Z7584,(R u28 Z987 28),(R u28 Z987 28)⟩,Z2255,Z4733,(R Z5399 u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5807 u115 115),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R Z2744 u54 54) u61 61),Z4911⟩,⟨⟨(R u28 Z562 28),Z6804,(R u28 Z562 28),(R u28 Z562 28)⟩,(R u65 Z1700 65),Z3422,Z5105⟩,⟨⟨(R u65 Z840 65),Z7198,(R u65 Z840 65),(R u65 Z840 65)⟩,(R u121 Z2112 121),Z3806,(R Z5285 u112 112)⟩,⟨⟨(R Z1022 u92 92),(R Z7659 u119 119),(R Z1022 u92 92),(R Z1022 u92 92)⟩,(R (R Z2344 u110 110) u125 125),Z4758,Z5465⟩⟩,⟨⟨⟨(R u65 Z415 65),(R (R Z6329 u40 40) u104 104),(R u65 Z415 65),(R u65 Z415 65)⟩,Z1393,(R u57 Z2936 57),(R Z4947 u115 115)⟩,⟨⟨(R Z597 u92 92),(R (R Z6858 u40 40) u104 104),(R Z597 u92 92),(R Z597 u92 92)⟩,(R (R Z1760 u66 66) u100 100),Z3534,(R Z5160 u115 115)⟩,⟨⟨Z892,(R Z7289 u119 119),Z892,Z892⟩,(R Z2162 u46 46),Z3866,Z5321⟩,⟨⟨Z1082,Z7785,Z1082,Z1082⟩,Z2507,Z4780,(R Z5490 u112 112)⟩⟩,⟨⟨⟨Z467,(R (R Z6677 u40 40) u104 104),Z467,Z467⟩,(R (R Z1496 u94 94) u125 125),(R u62 (R u57 Z2971 57) 62),(R Z5036 u112 112)⟩,⟨⟨Z663,Z6935,Z663,Z663⟩,(R u36 Z1828 36),Z3677,Z5202⟩,⟨⟨Z940,(R (R Z7479 u40 40) u104 104),Z940,Z940⟩,Z2224,(R Z4031 u115 115),Z5374⟩,⟨⟨(R u7 Z1141 7),(R (R (R Z7826 u40 40) u104 104) u119 119),(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2596,(R Z4806 u112 112),Z5717⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z5774 u115 115),(R u1 Z40 1),(R u1 Z40 1)⟩,(R u121 Z1277 121),(R u56 Z2679 56),(R Z4876 u112 112)⟩,⟨⟨Z535,(R (R Z6759 u40 40) u104 104),Z535,Z535⟩,(R u32 (R u28 Z1607 28) 32),(R u63 Z3231 63),(R Z5081 u112 112)⟩,⟨⟨(R u79 (R u71 Z749 71) 79),Z7071,(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,(R (R (R Z1948 u40 40) u46 46) u54 54),Z3775,Z5264⟩,⟨⟨Z1000,Z7601,Z1000,Z1000⟩,Z2272,Z4737,Z5421⟩⟩,⟨⟨⟨Z269,(R Z5823 u115 115),Z269,Z269⟩,(R u28 Z1343 28),(R (R Z2770 u118 118) u125 125),Z4917⟩,⟨⟨Z574,(R (R Z6813 u40 40) u104 104),Z574,Z574⟩,Z1706,Z3456,Z5138⟩,⟨⟨(R u65 Z849 65),Z7223,(R u65 Z849 65),(R u65 Z849 65)⟩,(R u121 Z2121 121),Z3826,(R Z5292 u112 112)⟩,⟨⟨Z1054,Z7701,Z1054,Z1054⟩,Z2401,Z4762,Z5469⟩⟩,⟨⟨⟨(R u65 Z424 65),(R Z6345 u119 119),(R u65 Z424 65),(R u65 Z424 65)⟩,(R u28 Z1402 28),(R u57 Z2945 57),Z4958⟩,⟨⟨(R u79 Z628 79),(R (R Z6874 u40 40) u104 104),(R u79 Z628 79),(R u79 Z628 79)⟩,Z1765,Z3589,Z5168⟩,⟨⟨Z899,Z7299,Z899,Z899⟩,(R (R Z2183 u110 110) u122 122),Z3875,Z5332⟩,⟨⟨(R Z1099 u54 54),(R (R (R Z7790 u40 40) u104 104) u119 119),(R Z1099 u54 54),(R Z1099 u54 54)⟩,(R u121 Z2538 121),Z4789,Z5532⟩⟩,⟨⟨⟨Z473,(R Z6705 u119 119),Z473,Z473⟩,(R u62 Z1507 62),(R u63 (R u57 Z3030 57) 63),Z5043⟩,⟨⟨(R Z678 u46 46),Z6955,(R Z678 u46 46),(R Z678 u46 46)⟩,(R u36 Z1838 36),Z3710,Z5211⟩,⟨⟨(R (R Z967 u67 67) u115 115),(R (R Z7496 u40 40) u104 104),(R (R Z967 u67 67) u115 115),(R (R Z967 u67 67) u115 115)⟩,Z2237,(R Z4295 u115 115),Z5378⟩,⟨⟨(R u56 (R u32 Z1197 32) 56),(R (R Z7833 u40 40) u104 104),(R u56 (R u32 Z1197 32) 56),(R u56 (R u32 Z1197 32) 56)⟩,(R Z2610 u122 122),Z4849,(R Z5732 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5790,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1288,(R (R (R Z2715 u100 100) u115 115) u120 120),(R (R Z4884 u112 112) u115 115)⟩,⟨⟨Z547,Z6764,Z547,Z547⟩,(R u32 (R u28 Z1618 28) 32),(R (R u63 (R Z3235 u61 61) 63) u64 64),Z5088⟩,⟨⟨Z771,Z7078,Z771,Z771⟩,(R (R (R Z1971 u104 104) u110 110) u118 118),Z3782,Z5271⟩,⟨⟨Z1009,(R (R Z7623 u40 40) u104 104),Z1009,Z1009⟩,Z2295,Z4745,(R Z5426 u115 115)⟩⟩,⟨⟨⟨(R (R (R Z296 u66 66) u69 69) u72 72),(R Z5839 u112 112),(R (R (R Z296 u66 66) u69 69) u72 72),(R (R (R Z296 u66 66) u69 69) u72 72)⟩,(R u28 Z1349 28),(R u63 Z2836 63),(R Z4932 u115 115)⟩,⟨⟨Z581,(R (R Z6834 u40 40) u104 104),Z581,Z581⟩,(R u36 Z1724 36),Z3503,Z5149⟩,⟨⟨(R u65 Z856 65),Z7262,(R u65 Z856 65),(R u65 Z856 65)⟩,(R u121 Z2128 121),Z3830,Z5299⟩,⟨⟨(R (R Z1072 u69 69) u87 87),(R (R Z7724 u40 40) u104 104),(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,(R u63 Z2413 63),Z4769,(R Z5476 u115 115)⟩⟩,⟨⟨⟨(R u65 Z431 65),Z6517,(R u65 Z431 65),(R u65 Z431 65)⟩,(R (R u28 Z1418 28) u60 60),(R u121 Z2955 121),Z4970⟩,⟨⟨Z635,Z6894,Z635,Z635⟩,(R (R (R Z1815 u67 67) u100 100) u115 115),Z3595,(R Z5178 u115 115)⟩,⟨⟨Z908,Z7414,Z908,Z908⟩,(R (R Z2188 u110 110) u122 122),Z3879,Z5336⟩,⟨⟨Z1103,(R (R Z7798 u40 40) u104 104),Z1103,Z1103⟩,(R u121 Z2551 121),Z4793,Z5547⟩⟩,⟨⟨⟨Z482,Z6716,Z482,Z482⟩,(R u62 (R u32 Z1515 32) 62),(R u57 Z3034 57),Z5063⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z7005,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,Z1902,Z3722,(R Z5215 u112 112)⟩,⟨⟨(R u28 Z972 28),Z7518,(R u28 Z972 28),(R u28 Z972 28)⟩,Z2241,(R Z4603 u115 115),(R Z5385 u115 115)⟩,⟨⟨(R (R (R (R Z1233 u72 72) u87 87) u96 96) u120 120),(R (R (R Z7845 u40 40) u104 104) u119 119),(R (R (R (R Z1233 u72 72) u87 87) u96 96) u120 120),(R (R (R (R Z1233 u72 72) u87 87) u96 96) u120 120)⟩,Z2620,Z4855,(R Z5743 u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z5761 u112 112),(R u1 Z15 1),(R u1 Z15 1)⟩,(R u57 Z1248 57),Z2638,(R Z4863 u115 115)⟩,⟨⟨(R Z491 u66 66),Z6739,(R Z491 u66 66),(R Z491 u66 66)⟩,Z1553,(R u128 (R u124 Z3103 124) 128),Z5069⟩,⟨⟨(R u79 (R u71 Z736 71) 79),Z7038,(R u79 (R u71 Z736 71) 79),(R u79 (R u71 Z736 71) 79)⟩,(R (R Z1921 u69 69) u103 103),Z3739,Z5229⟩,⟨⟨(R u28 Z979 28),Z7536,(R u28 Z979 28),(R u28 Z979 28)⟩,Z2249,(R (R Z4655 u112 112) u115 115),Z5393⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u67 67) u100 100),(R Z5798 u112 112),(R (R (R Z191 u66 66) u67 67) u100 100),(R (R (R Z191 u66 66) u67 67) u100 100)⟩,Z1313,(R (R Z2740 u54 54) u61 61),Z4904⟩,⟨⟨(R u28 Z556 28),Z6790,(R u28 Z556 28),(R u28 Z556 28)⟩,(R u65 Z1694 65),Z3353,(R Z5095 u112 112)⟩,⟨⟨(R (R (R Z810 u72 72) u96 96) u112 112),Z7194,(R (R (R Z810 u72 72) u96 96) u112 112),(R (R (R Z810 u72 72) u96 96) u112 112)⟩,(R u57 Z2086 57),Z3801,Z5279⟩,⟨⟨Z1019,(R (R Z7655 u40 40) u104 104),Z1019,Z1019⟩,(R Z2321 u61 61),Z4753,Z5458⟩⟩,⟨⟨⟨(R u7 Z340 7),(R (R Z6273 u40 40) u104 104),(R u7 Z340 7),(R u7 Z340 7)⟩,(R Z1390 u92 92),(R (R u56 (R (R Z2904 u40 40) u54 54) 56) u64 64),Z4944⟩,⟨⟨(R Z593 u92 92),(R (R Z6851 u40 40) u104 104),(R Z593 u92 92),(R Z593 u92 92)⟩,Z1744,Z3530,Z5157⟩,⟨⟨Z879,(R (R Z7283 u40 40) u104 104),Z879,Z879⟩,(R Z2159 u46 46),Z3837,Z5318⟩,⟨⟨Z1078,Z7774,Z1078,Z1078⟩,(R (R Z2477 u46 46) u64 64),Z4776,Z5484⟩⟩,⟨⟨⟨Z453,Z6641,Z453,Z453⟩,Z1484,(R u121 Z2963 121),(R Z5024 u115 115)⟩,⟨⟨Z653,Z6924,Z653,Z653⟩,(R u36 Z1822 36),Z3653,Z5199⟩,⟨⟨Z917,Z7457,Z917,Z917⟩,Z2219,Z3884,Z5367⟩,⟨⟨(R (R Z1127 u94 94) u118 118),(R (R Z7823 u40 40) u104 104),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,(R Z2585 u54 54),Z4803,Z5711⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z5768 u112 112),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u121 Z1271 121),(R u56 (R u36 Z2672 36) 56),Z4870⟩,⟨⟨(R u79 Z525 79),Z6755,(R u79 Z525 79),(R u79 Z525 79)⟩,(R u63 Z1566 63),(R u62 Z3190 62),Z5078⟩,⟨⟨(R u79 (R u71 Z745 71) 79),Z7059,(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,Z1931,Z3761,Z5259⟩,⟨⟨(R u28 Z988 28),Z7586,(R u28 Z988 28),(R u28 Z988 28)⟩,(R u36 Z2257 36),Z4734,(R Z5403 u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5817 u112 112),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R (R Z1339 u94 94) u122 122),(R (R (R Z2766 u118 118) u119 119) u125 125),Z4912⟩,⟨⟨(R u28 Z563 28),Z6807,(R u28 Z563 28),(R u28 Z563 28)⟩,(R u65 Z1701 65),Z3424,Z5106⟩,⟨⟨(R u65 Z843 65),Z7199,(R u65 Z843 65),(R u65 Z843 65)⟩,(R u121 Z2115 121),Z3808,Z5286⟩,⟨⟨Z1023,(R (R Z7678 u40 40) u104 104),Z1023,Z1023⟩,(R (R Z2345 u110 110) u125 125),Z4759,(R Z5466 u112 112)⟩⟩,⟨⟨⟨(R u65 Z418 65),Z6333,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u32 (R u28 Z1395 28) 32),(R u57 Z2937 57),Z4948⟩,⟨⟨Z599,(R (R Z6864 u40 40) u104 104),Z599,Z599⟩,(R (R Z1761 u66 66) u100 100),Z3566,(R Z5165 u112 112)⟩,⟨⟨Z894,(R Z7292 u119 119),Z894,Z894⟩,Z2164,Z3868,(R Z5322 u115 115)⟩,⟨⟨Z1087,(R (R Z7787 u40 40) u104 104),Z1087,Z1087⟩,(R u57 Z2509 57),Z4784,(R Z5494 u115 115)⟩⟩,⟨⟨⟨Z469,(R (R (R Z6685 u40 40) u104 104) u119 119),Z469,Z469⟩,(R (R Z1497 u94 94) u125 125),(R u62 (R u57 Z2972 57) 62),(R (R Z5037 u112 112) u115 115)⟩,⟨⟨(R Z675 u46 46),Z6937,(R Z675 u46 46),(R Z675 u46 46)⟩,(R u36 Z1832 36),Z3679,(R Z5203 u115 115)⟩,⟨⟨Z945,(R (R Z7481 u40 40) u104 104),Z945,Z945⟩,Z2225,(R Z4103 u115 115),(R Z5375 u112 112)⟩,⟨⟨Z1182,(R Z7829 u119 119),Z1182,Z1182⟩,Z2602,Z4807,(R Z5718 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z5775,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u121 Z1279 121),(R u36 Z2682 36),Z4877⟩,⟨⟨(R u79 Z538 79),Z6760,(R u79 Z538 79),(R u79 Z538 79)⟩,(R u32 (R u28 Z1611 28) 32),(R (R u63 (R Z3232 u61 61) 63) u64 64),Z5082⟩,⟨⟨(R u79 (R u71 Z751 71) 79),Z7073,(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,(R (R Z1949 u46 46) u54 54),Z3776,Z5268⟩,⟨⟨Z1003,Z7602,Z1003,Z1003⟩,(R u124 Z2278 124),Z4741,Z5423⟩⟩,⟨⟨⟨Z293,Z5824,Z293,Z293⟩,(R u28 Z1344 28),(R u56 Z2826 56),Z4921⟩,⟨⟨Z576,Z6814,Z576,Z576⟩,Z1712,Z3458,Z5140⟩,⟨⟨(R u65 Z851 65),(R Z7226 u119 119),(R u65 Z851 65),(R u65 Z851 65)⟩,(R u121 Z2123 121),Z3827,(R (R Z5293 u112 112) u115 115)⟩,⟨⟨Z1056,(R (R Z7707 u40 40) u104 104),Z1056,Z1056⟩,Z2402,(R Z4763 u115 115),Z5473⟩⟩,⟨⟨⟨(R u65 Z427 65),Z6413,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u32 (R u28 Z1405 28) 32),(R u57 Z2946 57),(R Z4959 u112 112)⟩,⟨⟨(R u79 Z629 79),(R (R Z6875 u40 40) u104 104),(R u79 Z629 79),(R u79 Z629 79)⟩,(R u36 Z1773 36),Z3591,(R Z5172 u112 112)⟩,⟨⟨Z901,Z7300,Z901,Z901⟩,(R (R Z2185 u110 110) u122 122),Z3876,(R Z5333 u112 112)⟩,⟨⟨(R Z1100 u54 54),Z7791,(R Z1100 u54 54),(R Z1100 u54 54)⟩,(R u121 Z2541 121),Z4790,Z5536⟩⟩,⟨⟨⟨Z476,(R Z6709 u119 119),Z476,Z476⟩,(R u62 Z1509 62),(R u63 (R u57 Z3031 57) 63),(R Z5047 u115 115)⟩,⟨⟨Z679,Z6978,Z679,Z679⟩,(R (R u36 Z1844 36) u40 40),Z3712,Z5212⟩,⟨⟨(R (R (R Z968 u67 67) u87 87) u115 115),Z7508,(R (R (R Z968 u67 67) u87 87) u115 115),(R (R (R Z968 u67 67) u87 87) u115 115)⟩,Z2238,(R Z4403 u115 115),Z5382⟩,⟨⟨(R u56 (R u32 Z1200 32) 56),(R (R Z7834 u40 40) u104 104),(R u56 (R u32 Z1200 32) 56),(R u56 (R u32 Z1200 32) 56)⟩,(R (R Z2611 u118 118) u122 122),Z4850,(R (R Z5733 u112 112) u115 115)⟩⟩⟩,⟨⟨⟨⟨Z162,(R Z5791 u115 115),Z162,Z162⟩,(R u28 Z1290 28),Z2719,(R Z4885 u112 112)⟩,⟨⟨(R u28 Z549 28),Z6784,(R u28 Z549 28),(R u28 Z549 28)⟩,(R u32 (R u28 Z1623 28) 32),Z3317,Z5091⟩,⟨⟨(R u32 Z774 32),(R (R Z7163 u40 40) u104 104),(R u32 Z774 32),(R u32 Z774 32)⟩,(R (R (R Z1974 u104 104) u110 110) u118 118),Z3783,(R Z5272 u115 115)⟩,⟨⟨Z1012,(R (R Z7625 u40 40) u104 104),Z1012,Z1012⟩,(R (R Z2316 u46 46) u61 61),(R Z4746 u115 115),Z5454⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),(R (R Z5843 u112 112) u115 115),(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,(R u28 Z1350 28),(R (R u56 (R (R Z2899 u40 40) u54 54) 56) u64 64),Z4933⟩,⟨⟨Z583,Z6835,Z583,Z583⟩,(R u36 Z1726 36),Z3505,(R Z5150 u112 112)⟩,⟨⟨Z859,(R Z7264 u119 119),Z859,Z859⟩,Z2131,Z3831,(R Z5303 u115 115)⟩,⟨⟨(R Z1074 u69 69),(R Z7729 u119 119),(R Z1074 u69 69),(R Z1074 u69 69)⟩,(R u79 Z2440 79),Z4770,Z5477⟩⟩,⟨⟨⟨Z436,Z6521,Z436,Z436⟩,(R Z1469 u61 61),(R u121 Z2956 121),(R Z5014 u112 112)⟩,⟨⟨(R u79 Z641 79),(R (R Z6896 u40 40) u104 104),(R u79 Z641 79),(R u79 Z641 79)⟩,(R (R (R (R Z1816 u67 67) u100 100) u103 103) u115 115),Z3596,Z5193⟩,⟨⟨(R Z911 u66 66),(R (R Z7418 u40 40) u104 104),(R Z911 u66 66),(R Z911 u66 66)⟩,Z2196,Z3880,Z5363⟩,⟨⟨Z1105,(R (R Z7808 u40 40) u104 104),Z1105,Z1105⟩,(R Z2556 u115 115),(R Z4794 u115 115),(R Z5566 u112 112)⟩⟩,⟨⟨⟨Z485,(R (R Z6726 u40 40) u104 104),Z485,Z485⟩,(R u62 (R u32 Z1516 32) 62),(R u124 (R u121 Z3047 121) 124),Z5064⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z7006,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,Z1903,Z3733,(R Z5217 u115 115)⟩,⟨⟨Z973,Z7520,Z973,Z973⟩,Z2242,(R Z4631 u115 115),Z5386⟩,⟨⟨(R (R (R Z1234 u72 72) u96 96) u120 120),(R (R Z7846 u40 40) u104 104),(R (R (R Z1234 u72 72) u96 96) u120 120),(R (R (R Z1234 u72 72) u96 96) u120 120)⟩,Z2623,Z4859,(R Z5754 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z5762,(R u1 Z18 1),(R u1 Z18 1)⟩,(R u121 Z1265 121),Z2666,Z4864⟩,⟨⟨(R Z492 u66 66),(R (R Z6743 u40 40) u104 104),(R Z492 u66 66),(R Z492 u66 66)⟩,(R u32 Z1554 32),(R u124 Z3105 124),Z5073⟩,⟨⟨(R u79 (R u71 Z739 71) 79),Z7044,(R u79 (R u71 Z739 71) 79),(R u79 (R u71 Z739 71) 79)⟩,(R Z1922 u69 69),Z3756,(R Z5230 u115 115)⟩,⟨⟨(R u28 Z981 28),Z7542,(R u28 Z981 28),(R u28 Z981 28)⟩,(R u36 Z2251 36),(R Z4675 u115 115),(R Z5397 u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5802 u115 115),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,Z1322,(R (R Z2741 u54 54) u61 61),Z4905⟩,⟨⟨(R u28 Z558 28),Z6791,(R u28 Z558 28),(R u28 Z558 28)⟩,(R u65 Z1695 65),Z3357,Z5096⟩,⟨⟨(R u1 Z823 1),Z7195,(R u1 Z823 1),(R u1 Z823 1)⟩,(R u57 Z2089 57),Z3803,(R Z5280 u115 115)⟩,⟨⟨(R Z1020 u92 92),Z7656,(R Z1020 u92 92),(R Z1020 u92 92)⟩,Z2339,Z4754,(R Z5459 u115 115)⟩⟩,⟨⟨⟨(R u1 Z389 1),(R Z6289 u119 119),(R u1 Z389 1),(R u1 Z389 1)⟩,(R Z1391 u92 92),(R u57 Z2933 57),(R Z4945 u112 112)⟩,⟨⟨(R Z595 u92 92),Z6852,(R Z595 u92 92),(R Z595 u92 92)⟩,Z1746,Z3531,(R Z5158 u112 112)⟩,⟨⟨Z882,(R (R Z7284 u40 40) u104 104),Z882,Z882⟩,Z2160,Z3854,Z5319⟩,⟨⟨Z1079,(R (R Z7777 u40 40) u104 104),Z1079,Z1079⟩,(R (R (R Z2478 u40 40) u46 46) u64 64),(R Z4777 u112 112),(R Z5488 u112 112)⟩⟩,⟨⟨⟨Z456,Z6661,Z456,Z456⟩,Z1490,(R (R (R u121 Z2964 121) u122 122) u125 125),Z5025⟩,⟨⟨Z654,Z6925,Z654,Z654⟩,(R u36 Z1826 36),Z3671,Z5200⟩,⟨⟨Z926,Z7458,Z926,Z926⟩,Z2220,Z3885,(R Z5368 u115 115)⟩,⟨⟨(R (R Z1128 u94 94) u118 118),(R (R Z7824 u40 40) u104 104),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,(R Z2586 u54 54),Z4804,(R Z5712 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R Z5769 u112 112) u115 115),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u121 Z1274 121),(R u56 Z2673 56),(R Z4871 u115 115)⟩,⟨⟨(R u79 Z526 79),Z6756,(R u79 Z526 79),(R u79 Z526 79)⟩,(R u79 Z1591 79),(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64),Z5079⟩,⟨⟨(R u79 (R u71 Z746 71) 79),Z7060,(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,(R (R (R Z1945 u40 40) u46 46) u54 54),Z3762,(R Z5261 u112 112)⟩,⟨⟨(R u28 Z990 28),Z7597,(R u28 Z990 28),(R u28 Z990 28)⟩,(R u36 Z2260 36),Z4735,Z5404⟩⟩,⟨⟨⟨Z247,(R (R Z5818 u112 112) u115 115),Z247,Z247⟩,(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z2767 u118 118) u119 119) u125 125),Z4913⟩,⟨⟨(R u28 Z565 28),Z6809,(R u28 Z565 28),(R u28 Z565 28)⟩,(R u65 Z1703 65),Z3427,Z5107⟩,⟨⟨(R u65 Z845 65),Z7200,(R u65 Z845 65),(R u65 Z845 65)⟩,(R u121 Z2117 121),Z3809,(R Z5287 u115 115)⟩,⟨⟨Z1032,Z7697,Z1032,Z1032⟩,(R (R Z2346 u110 110) u125 125),Z4760,Z5467⟩⟩,⟨⟨⟨(R u65 Z421 65),Z6337,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u32 (R u28 Z1399 28) 32),(R u57 Z2939 57),Z4952⟩,⟨⟨Z609,(R Z6868 u119 119),Z609,Z609⟩,(R (R Z1762 u66 66) u100 100),Z3570,Z5166⟩,⟨⟨Z895,Z7296,Z895,Z895⟩,Z2171,Z3873,Z5323⟩,⟨⟨Z1088,(R (R Z7788 u40 40) u104 104),Z1088,Z1088⟩,(R u57 Z2512 57),Z4785,Z5495⟩⟩,⟨⟨⟨Z470,Z6689,Z470,Z470⟩,(R (R Z1498 u94 94) u125 125),Z3018,(R Z5038 u112 112)⟩,⟨⟨(R Z676 u46 46),Z6938,(R Z676 u46 46),(R Z676 u46 46)⟩,(R u36 Z1833 36),Z3707,Z5204⟩,⟨⟨(R (R Z964 u67 67) u87 87),(R (R (R Z7482 u40 40) u104 104) u119 119),(R (R Z964 u67 67) u87 87),(R (R Z964 u67 67) u87 87)⟩,Z2233,(R Z4171 u115 115),Z5376⟩,⟨⟨(R u32 Z1193 32),(R Z7831 u119 119),(R u32 Z1193 32),(R u32 Z1193 32)⟩,(R (R Z2607 u118 118) u122 122),(R Z4808 u115 115),Z5719⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5779 u115 115),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u121 Z1280 121),(R u56 (R u36 Z2685 36) 56),Z4879⟩,⟨⟨(R Z543 u67 67),Z6761,(R Z543 u67 67),(R Z543 u67 67)⟩,(R u32 (R u28 Z1612 28) 32),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z5083 u115 115)⟩,⟨⟨Z758,Z7074,Z758,Z758⟩,(R (R (R Z1950 u40 40) u46 46) u54 54),Z3778,Z5269⟩,⟨⟨Z1006,(R (R Z7607 u40 40) u104 104),Z1006,Z1006⟩,(R u124 Z2284 124),Z4742,(R Z5424 u112 112)⟩⟩,⟨⟨⟨(R (R (R Z294 u66 66) u69 69) u72 72),(R Z5828 u115 115),(R (R (R Z294 u66 66) u69 69) u72 72),(R (R (R Z294 u66 66) u69 69) u72 72)⟩,(R u28 Z1346 28),(R u63 (R u56 Z2827 56) 63),Z4923⟩,⟨⟨Z577,Z6816,Z577,Z577⟩,(R u36 Z1714 36),Z3471,Z5142⟩,⟨⟨(R u65 Z853 65),Z7258,(R u65 Z853 65),(R u65 Z853 65)⟩,(R u121 Z2125 121),Z3828,(R Z5294 u112 112)⟩,⟨⟨Z1058,Z7708,Z1058,Z1058⟩,(R u63 Z2404 63),Z4764,(R Z5474 u112 112)⟩⟩,⟨⟨⟨(R u65 Z428 65),Z6457,(R u65 Z428 65),(R u65 Z428 65)⟩,(R u32 (R u28 Z1406 28) 32),(R u57 Z2947 57),Z4962⟩,⟨⟨Z631,(R (R Z6876 u40 40) u104 104),Z631,Z631⟩,(R (R (R Z1813 u67 67) u100 100) u103 103),Z3593,(R (R Z5173 u112 112) u115 115)⟩,⟨⟨Z903,Z7367,Z903,Z903⟩,(R Z2186 u122 122),Z3877,Z5334⟩,⟨⟨(R Z1101 u54 54),(R Z7793 u119 119),(R Z1101 u54 54),(R Z1101 u54 54)⟩,(R u121 Z2542 121),Z4791,Z5545⟩⟩,⟨⟨⟨Z478,Z6713,Z478,Z478⟩,(R u62 Z1510 62),(R u57 Z3032 57),Z5057⟩,⟨⟨Z683,Z6988,Z683,Z683⟩,Z1871,Z3713,Z5213⟩,⟨⟨(R (R (R Z969 u67 67) u87 87) u115 115),Z7509,(R (R (R Z969 u67 67) u87 87) u115 115),(R (R (R Z969 u67 67) u87 87) u115 115)⟩,Z2239,(R Z4535 u115 115),(R Z5383 u112 112)⟩,⟨⟨(R (R (R Z1229 u72 72) u87 87) u96 96),(R (R Z7843 u40 40) u104 104),(R (R (R Z1229 u72 72) u87 87) u96 96),(R (R (R Z1229 u72 72) u87 87) u96 96)⟩,(R (R Z2612 u118 118) u122 122),Z4853,(R Z5738 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z5792,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u28 Z1291 28),Z2731,(R Z4889 u115 115)⟩,⟨⟨Z551,Z6785,Z551,Z551⟩,(R (R u32 Z1630 32) u64 64),Z3319,Z5092⟩,⟨⟨(R u32 Z777 32),(R Z7172 u119 119),(R u32 Z777 32),(R u32 Z777 32)⟩,(R (R Z1975 u110 110) u118 118),Z3784,Z5273⟩,⟨⟨Z1015,(R Z7629 u119 119),Z1015,Z1015⟩,(R (R Z2318 u46 46) u61 61),Z4747,Z5455⟩⟩,⟨⟨⟨(R u7 Z335 7),(R Z5853 u115 115),(R u7 Z335 7),(R u7 Z335 7)⟩,(R u28 Z1351 28),(R (R u56 (R Z2900 u54 54) 56) u64 64),Z4937⟩,⟨⟨Z585,Z6837,Z585,Z585⟩,(R u36 Z1727 36),Z3519,Z5151⟩,⟨⟨Z864,(R (R Z7267 u40 40) u104 104),Z864,Z864⟩,Z2136,Z3832,Z5313⟩,⟨⟨(R (R Z1075 u69 69) u87 87),Z7769,(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,(R (R (R Z2448 u103 103) u112 112) u127 127),Z4773,(R Z5481 u112 112)⟩⟩,⟨⟨⟨Z440,(R Z6529 u119 119),Z440,Z440⟩,(R Z1470 u61 61),(R u121 Z2957 121),Z5015⟩,⟨⟨Z644,(R (R Z6912 u40 40) u104 104),Z644,Z644⟩,(R (R (R Z1817 u67 67) u103 103) u115 115),Z3615,Z5194⟩,⟨⟨(R Z913 u66 66),Z7440,(R Z913 u66 66),(R Z913 u66 66)⟩,Z2204,Z3881,Z5364⟩,⟨⟨Z1108,(R (R Z7809 u40 40) u104 104),Z1108,Z1108⟩,Z2560,Z4795,(R Z5572 u115 115)⟩⟩,⟨⟨⟨(R Z487 u66 66),Z6731,(R Z487 u66 66),(R Z487 u66 66)⟩,(R u62 Z1518 62),(R u124 (R u121 Z3048 121) 124),Z5065⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z7012,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,Z1905,Z3735,Z5218⟩,⟨⟨(R u28 Z975 28),Z7531,(R u28 Z975 28),(R u28 Z975 28)⟩,Z2243,(R Z4649 u112 112),(R Z5390 u112 112)⟩,⟨⟨Z1235,(R (R (R Z7847 u40 40) u104 104) u119 119),Z1235,Z1235⟩,Z2626,Z4860,Z5755⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21260 ok21260)
