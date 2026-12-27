import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H4_R1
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
private def s42861 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391845) (lf 999900282278887444) (lf 57349)) (node (lf 99517413499043) (lf 8486276978811053899804) (lf 99517413499043) (lf 99517413499043)) (node (lf 15369543875) (lf 8265123229802647207990) (lf 15369543875) (lf 15369543875)) (node (lf 1621361844068073544) (lf 1130534357481406472) (lf 1621361844068073544) (lf 1621361844068073544))) (node (node (lf 42333143932933) (lf 94563100622855) (lf 855785095410728998) (lf 42333143932933)) (node (lf 97318390292645) (lf 8486511165991677591580) (lf 97318390292645) (lf 97318390292645)) (node (lf 5167996941) (lf 9150593972437638709312) (lf 5167996941) (lf 5167996941)) (node (lf 2056371) (lf 1130496975964553252) (lf 2056371) (lf 2056371))) (node (node (lf 12147925125) (lf 1008926169741606923) (lf 12147925125) (lf 12147925125)) (node (lf 846777897163571364) (lf 8855401020266358947884) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 16577650839) (lf 1026938369496236108) (lf 16577650839) (lf 16577650839)) (node (lf 3514795) (lf 6272523563778688778248) (lf 3514795) (lf 3514795))) (node (node (lf 10477894764999764770828) (lf 7896071238244798824472) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 864795044384964764) (lf 8265105214304626065460) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 6510223393) (lf 8855464095949909688410) (lf 6510223393) (lf 6510223393)) (node (lf 3309873) (lf 7674512144379207122956) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1597573) (lf 3482023) (lf 1071957876451164182) (lf 1597573)) (node (lf 10846928735012479320070) (lf 8264961085922410414108) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 98531217821735768159698950) (lf 9150611981338590085174) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 62129856929839) (lf 1130488178797658132) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 385031) (lf 1116991671687872523) (lf 7305766430581369323562) (lf 385031)) (node (lf 3288719399) (lf 1080949680932519964) (lf 3288719399) (lf 3288719399)) (node (lf 1712209) (lf 1116998269160849472) (lf 1712209) (lf 1712209)) (node (lf 16712130791) (lf 1130517866820010022) (lf 16712130791) (lf 16712130791))) (node (node (lf 118209782145171) (lf 126452293746699) (lf 118209782145171) (lf 118209782145171)) (node (lf 105015777091751) (lf 1026915281496997932) (lf 105015777091751) (lf 105015777091751)) (node (lf 2039961) (lf 1117015860944044108) (lf 2039961) (lf 2039961)) (node (lf 3211535) (lf 7231817306008113594376) (lf 3211535) (lf 3211535))) (node (node (lf 1826977) (lf 9150485864056349065240) (lf 1826977) (lf 1826977)) (node (lf 1441187619047604256) (lf 8855464075059188760628) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15504023779) (lf 9150612004428334268512) (lf 15504023779) (lf 15504023779)) (node (lf 3473723) (lf 7010483400919983849484) (lf 3473723) (lf 3473723)))) (node (node (node (lf 9463472261) (lf 3359103) (lf 936849887898239002) (lf 9463472261)) (node (lf 12416589989) (lf 9150449837458353291292) (lf 12416589989) (lf 12416589989)) (node (lf 5436416069) (lf 8412616123096857378880) (lf 5436416069) (lf 5436416069)) (node (lf 16108085478) (lf 1130507970141470742) (lf 16108085478) (lf 16108085478))) (node (node (lf 1812111379) (lf 981890277923356683) (lf 909834889216999492) (lf 1812111379)) (node (lf 11216124835161333678096) (lf 819749697295401004) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 131956429430984) (lf 9150548940839411433544) (lf 131956429430984) (lf 131956429430984)) (node (lf 2056381) (lf 1130517867491098672) (lf 2056381) (lf 2056381))) (node (node (lf 88520954929289) (lf 702645111867277336) (lf 88520954929289) (lf 88520954929289)) (node (lf 106115288719541) (lf 819754095341912116) (lf 106115288719541) (lf 106115288719541)) (node (lf 1126021967331868826) (lf 8265123247394833252438) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3490073) (lf 882806691161735176) (lf 3490073) (lf 3490073))) (node (node (lf 10625756967207516209168) (lf 8265123213309972791320) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 7121298999747529801888) (lf 8265006136212335362102) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1892455) (lf 1080989262411546724) (lf 1892455) (lf 1892455)) (node (lf 3211591) (lf 7453277316283856453644) (lf 3211591) (lf 3211591)))) (node (node (node (lf 40133852274697) (lf 83571339624459) (lf 7231979448788838760480) (lf 40133852274697)) (node (lf 7181000739) (lf 85769021128732) (lf 7181000739) (lf 7181000739)) (node (lf 1663051) (lf 8412679173491640680512) (lf 1663051) (lf 1663051)) (node (lf 1085498367919390896) (lf 1130514567479771162) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 29138736029701) (lf 119852807847947) (lf 8781541996272953114686) (lf 29138736029701)) (node (lf 12282388627) (lf 900814490588217388) (lf 12282388627) (lf 12282388627)) (node (lf 1613973) (lf 1026930673317609544) (lf 1613973) (lf 1613973)) (node (lf 1157561459784024256) (lf 1130525565414785092) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 1946378259) (lf 8412526029114077249560) (lf 1946378259) (lf 1946378259)) (node (lf 16711688377) (lf 8265042163909842763828) (lf 16711688377) (lf 16711688377)) (node (lf 69825498701903) (lf 9150611998930776129622) (lf 69825498701903) (lf 69825498701903)) (node (lf 3211559) (lf 8191246156226359771144) (lf 3211559) (lf 3211559))) (node (node (lf 12013838499) (lf 8855473066865280729112) (lf 12013838499) (lf 12013838499)) (node (lf 13624729795) (lf 900819989488533558) (lf 13624729795) (lf 13624729795)) (node (lf 1108016365720846502) (lf 1130480481410842632) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3359063) (lf 7674521155976508391444) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 548869) (lf 3457383) (lf 6272586621870053474326) (lf 548869)) (node (lf 11611185285) (lf 8043591149838238384156) (lf 11611185285) (lf 11611185285)) (node (lf 15369543813) (lf 8855419040162426601526) (lf 15369543813) (lf 15369543813)) (node (lf 1630363545429098538) (lf 1130491476795719692) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 81000834017446539126980612) (lf 1116987273641295879) (lf 936849888703545382) (lf 81000834017446539126980612)) (node (lf 97318390243469) (lf 1008892086894460956) (lf 97318390243469) (lf 97318390243469)) (node (lf 5167947789) (lf 8855464081656258527296) (lf 5167947789) (lf 5167947789)) (node (lf 1126035161941164210) (lf 1130511269615927332) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 47832447000599) (lf 1026943867054456843) (lf 47832447000599) (lf 47832447000599)) (node (lf 846777897163456660) (lf 8412697176895033917484) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 1761481) (lf 117656200593484) (lf 1761481) (lf 1761481)) (node (lf 3211529) (lf 7674476113383164837896) (lf 3211529) (lf 3211529))) (node (node (lf 86322065875085) (lf 864774698452910104) (lf 86322065875085) (lf 86322065875085)) (node (lf 8523358271) (lf 8265123228703135580212) (lf 8523358271) (lf 8523358271)) (node (lf 15101321377) (lf 8855473103149164445786) (lf 15101321377) (lf 15101321377)) (node (lf 3424565) (lf 6272568601973985820684) (lf 3424565) (lf 3424565)))) (node (node (node (lf 106663500726404) (lf 3539315) (lf 7674737329858134196246) (lf 106663500726404)) (node (lf 88859811120685952352403462) (lf 8855256896282189807644) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 117661167575234) (lf 9150620988537844842550) (lf 117661167575234) (lf 117661167575234)) (node (lf 69826438324327) (lf 1130496974890811412) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1140957193) (lf 963870381587218443) (lf 7674755355251759988778) (lf 1140957193)) (node (lf 4228243499) (lf 8264952087519248678956) (lf 4228243499) (lf 4228243499)) (node (lf 62127843418185) (lf 1026930672914759752) (lf 62127843418185) (lf 62127843418185)) (node (lf 16577781943) (lf 138001058709546) (lf 16577781943) (lf 16577781943))) (node (node (lf 18143619768341) (lf 1117024657037197323) (lf 18143619768341) (lf 18143619768341)) (node (lf 105015642841255) (lf 1035922480751755308) (lf 105015642841255) (lf 105015642841255)) (node (lf 1117015867253129368) (lf 1080989262411497548) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 3326223) (lf 7010483398720960593928) (lf 3326223) (lf 3326223))) (node (node (lf 1564823) (lf 1008889885857775640) (lf 1564823) (lf 1564823)) (node (lf 175926222913568) (lf 9150620987438333214772) (lf 175926222913568) (lf 175926222913568)) (node (lf 15504007331) (lf 9150621011627589025888) (lf 15504007331) (lf 15504007331)) (node (lf 3350935) (lf 7305649320498383061004) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10000375941) (lf 3473791) (lf 7674755346455666966554) (lf 10000375941)) (node (lf 828759099600830600) (lf 8043681221830785957916) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 12101424440460528091144) (lf 9150485886046581620800) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 7584210993) (lf 1130517865746268182) (lf 7584210993) (lf 7584210993))) (node (node (lf 10134659219) (lf 105560230330379) (lf 936857586492899398) (lf 10134659219)) (node (lf 132504104607917) (lf 7379562415175108132908) (lf 132504104607917) (lf 132504104607917)) (node (lf 5839151123) (lf 8486484168583169130568) (lf 5839151123) (lf 5839151123)) (node (lf 140754267504828) (lf 138001998348358) (lf 140754267504828) (lf 140754267504828))) (node (node (lf 12416393367) (lf 7379472332187444281368) (lf 12416393367) (lf 12416393367)) (node (lf 12953526455) (lf 7379562419573154644020) (lf 12953526455) (lf 12953526455)) (node (lf 794715) (lf 8855419057754612645974) (lf 794715) (lf 794715)) (node (lf 3277083) (lf 1071957875511640072) (lf 3277083) (lf 3277083))) (node (node (lf 15100813469) (lf 981868290106933272) (lf 15100813469) (lf 15100813469)) (node (lf 9445602264933327044768) (lf 8855301946572114755638) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 61029808365607) (lf 1080989263351119972) (lf 61029808365607) (lf 61029808365607)) (node (lf 3342663) (lf 909828289194442764) (lf 3342663) (lf 3342663)))) (node (node (node (lf 9740205143286557491204) (lf 981870486713761803) (lf 8781650066171335786528) (lf 9740205143286557491204)) (node (lf 1409195) (lf 8265105201110486532124) (lf 1409195) (lf 1409195)) (node (lf 99739700883462732043010058) (lf 963875881829974080) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 974947) (lf 1130493677161185312) (lf 974947) (lf 974947))) (node (node (lf 10268876947) (lf 126450682920971) (lf 7674755369545411149892) (lf 10268876947)) (node (lf 169328347856916) (lf 963864884029259820) (lf 169328347856916) (lf 169328347856916)) (node (lf 52232641470487) (lf 1035937872572366920) (lf 52232641470487) (lf 52232641470487)) (node (lf 3219847) (lf 1130525565549002822) (lf 3219847) (lf 3219847))) (node (node (lf 10537361555) (lf 9150395792063801491480) (lf 10537361555) (lf 10537361555)) (node (lf 4228210715) (lf 8855337974269622157364) (lf 4228210715) (lf 4228210715)) (node (lf 69825364418639) (lf 1035945570495938646) (lf 69825364418639) (lf 69825364418639)) (node (lf 3326247) (lf 5534689831825006821388) (lf 3326247) (lf 3326247))) (node (node (lf 15235080355) (lf 1116976278525526040) (lf 15235080355) (lf 15235080355)) (node (lf 15235375299) (lf 1026920777310109750) (lf 15235375299) (lf 15235375299)) (node (lf 9076870067985174806694) (lf 1130491476527284232) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3178845) (lf 7674539170375017906196) (lf 3178845) (lf 3178845))))) (node (node (node (node (lf 286731) (lf 3391851) (lf 828755799991205910) (lf 286731)) (node (lf 15369281669) (lf 810733701947621404) (lf 15369281669) (lf 15369281669)) (node (lf 47834058006599) (lf 8486511180285328752694) (lf 47834058006599) (lf 47834058006599)) (node (lf 16175177957) (lf 1130500272888872972) (lf 16175177957) (lf 16175177957))) (node (node (lf 11543879812) (lf 864790088797028363) (lf 7305703380186586021930) (lf 11543879812)) (node (lf 130303739076749) (lf 9150611967044938924060) (lf 130303739076749) (lf 130303739076749)) (node (lf 6376005711) (lf 8855473088855513284672) (lf 6376005711) (lf 6376005711)) (node (lf 8121147479) (lf 1130534359360454692) (lf 8121147479) (lf 8121147479))) (node (node (lf 10256777044238889312274) (lf 1080987063388209163) (lf 10256777044238889312274) (lf 10256777044238889312274)) (node (lf 65424633159703) (lf 8486511174787770613804) (lf 65424633159703) (lf 65424633159703)) (node (lf 16711950551) (lf 119853881704524) (lf 16711950551) (lf 16711950551)) (node (lf 3326217) (lf 7305577260705321746440) (lf 3326217) (lf 3326217))) (node (node (lf 720662262378037388) (lf 900803493458673688) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 4228309039) (lf 8412724202890844700724) (lf 4228309039) (lf 4228309039)) (node (lf 17248821409) (lf 1117012562409242714) (lf 17248821409) (lf 17248821409)) (node (lf 3408183) (lf 7674521151578461880332) (lf 3408183) (lf 3408183)))) (node (node (node (lf 2483101701) (lf 3424633) (lf 7010483408616565243930) (lf 2483101701)) (node (lf 127005875298467) (lf 864776895462899740) (lf 127005875298467) (lf 127005875298467)) (node (lf 126458200121538) (lf 100064014712886) (lf 126458200121538) (lf 126458200121538)) (node (lf 69826438291535) (lf 1130534358286712852) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 2214731785) (lf 1026920777309929483) (lf 7674737344151785357360) (lf 2214731785)) (node (lf 7449600047) (lf 7084369473998944649260) (lf 7449600047) (lf 7449600047)) (node (lf 101553901283135817486237712) (lf 1117002666804346952) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 25233924214) (lf 1130514568553513002) (lf 25233924214) (lf 25233924214))) (node (node (lf 1261025489527685140) (lf 6346382606463792283672) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 135802505322663) (lf 9150666019036560490540) (lf 135802505322663) (lf 135802505322663)) (node (lf 6376087579) (lf 1080990361923141708) (lf 6376087579) (lf 6376087579)) (node (lf 3277077) (lf 6493992579054663139336) (lf 3277077) (lf 3277077))) (node (node (lf 1318945) (lf 1116976278525280280) (lf 1318945) (lf 1318945)) (node (lf 106115691389089) (lf 98964503085108) (lf 106115691389089) (lf 106115691389089)) (node (lf 6778560549) (lf 123153758896224) (lf 6778560549) (lf 6778560549)) (node (lf 3473729) (lf 828755799320117260) (lf 3473729) (lf 3473729)))) (node (node (node (lf 13221666949) (lf 864774695634010123) (lf 7453250305681208459296) (lf 13221666949)) (node (lf 101166882275464) (lf 900805694495195164) (lf 101166882275464) (lf 101166882275464)) (node (lf 14027399367) (lf 1008911876090331200) (lf 14027399367) (lf 14027399367)) (node (lf 132507192107217) (lf 1130493676758532122) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 12013723795) (lf 1008916274136809479) (lf 999913478834339920) (lf 12013723795)) (node (lf 3691421747) (lf 864785693569187884) (lf 3691421747) (lf 3691421747)) (node (lf 1728659) (lf 981894678385999944) (lf 1728659) (lf 1728659)) (node (lf 1720444884563509310) (lf 138004682702958) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 10268876937) (lf 8264916047727113371672) (lf 10268876937) (lf 10268876937)) (node (lf 16711622839) (lf 8412580087702768582708) (lf 16711622839) (lf 16711622839)) (node (lf 794653) (lf 8486511197877514797142) (lf 794653) (lf 794653)) (node (lf 3178785) (lf 8191210127429340741640) (lf 3178785) (lf 3178785))) (node (node (lf 123708011454621) (lf 8855446045267516456984) (lf 123708011454621) (lf 123708011454621)) (node (lf 5033730115) (lf 7896107283534492270646) (lf 5033730115) (lf 5033730115)) (node (lf 131407143526599) (lf 126452293779558) (lf 131407143526599) (lf 131407143526599)) (node (lf 3244363) (lf 7453340366678639755276) (lf 3244363) (lf 3244363)))) (node (node (node (lf 13490135177) (lf 85769020735499) (lf 828759099465662500) (lf 13490135177)) (node (lf 26941055131685) (lf 9150548916650155622428) (lf 26941055131685) (lf 26941055131685)) (node (lf 1663170) (lf 981890278997311552) (lf 1663170) (lf 1663170)) (node (lf 679987) (lf 138001058627616) (lf 679987) (lf 679987))) (node (node (lf 86321931657349) (lf 8456339467) (lf 86321931657349) (lf 86321931657349)) (node (lf 101716973740181) (lf 1035922479140929580) (lf 101716973740181) (lf 101716973740181)) (node (lf 12618104419007622332438) (lf 1080973869248757832) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3285391) (lf 1130534361910591562) (lf 3285391) (lf 3285391))) (node (node (lf 1286173) (lf 7896026202248525037592) (lf 1286173) (lf 1286173)) (node (lf 172627486654490) (lf 981883680853688372) (lf 172627486654490) (lf 172627486654490)) (node (lf 123710025195735) (lf 1080981566769725526) (lf 123710025195735) (lf 123710025195735)) (node (lf 3375405) (lf 6124985642184786214924) (lf 3375405) (lf 3375405))) (node (node (lf 1351717) (lf 6715389547731715719196) (lf 1351717) (lf 1351717)) (node (lf 55530505183301) (lf 100064014467126) (lf 55530505183301) (lf 55530505183301)) (node (lf 8121098343) (lf 1130500272620437512) (lf 8121098343) (lf 8121098343)) (node (lf 3277151) (lf 7674566191972782178324) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 548899) (lf 3285391) (lf 882806692101259286) (lf 548899)) (node (lf 125906229436549) (lf 7084369465202851627036) (lf 125906229436549) (lf 125906229436549)) (node (lf 98530627489893313900199942) (lf 1008906380545622070) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1957999) (lf 1130514566540247052) (lf 1957999) (lf 1957999))) (node (node (lf 139271) (lf 1008905279020367883) (lf 936849888971980842) (lf 139271)) (node (lf 8707709976289488486540) (lf 9150620974244193681436) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 7449731147) (lf 1116998268758081600) (lf 7449731147) (lf 7449731147)) (node (lf 8523800631) (lf 1130507971215212582) (lf 8523800631) (lf 8523800631))) (node (node (lf 12282175639) (lf 1080989262411497483) (lf 12282175639) (lf 12282175639)) (node (lf 11437512780695877238806) (lf 8486529189186280128556) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 2040033) (lf 1026943867054456908) (lf 2040033) (lf 2040033)) (node (lf 3260685) (lf 7231799291609604079624) (lf 3260685) (lf 3260685))) (node (node (lf 846764701413179532) (lf 8412616101106624823320) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 12953575607) (lf 9150593965840568942644) (lf 12953575607) (lf 12953575607)) (node (lf 6913040483) (lf 1117012562812010586) (lf 6913040483) (lf 6913040483)) (node (lf 3522871) (lf 7305604284502109274124) (lf 3522871) (lf 3522871)))) (node (node (node (lf 4630618117) (lf 3539321) (lf 7674611231267590848538) (lf 4630618117)) (node (lf 11208532105) (lf 8412580074508629049372) (lf 11208532105) (lf 11208532105)) (node (lf 40136939708425) (lf 900825483691229248) (lf 40136939708425) (lf 40136939708425)) (node (lf 16108085478) (lf 1130494776001740822) (lf 16108085478) (lf 16108085478))) (node (node (lf 5436088337) (lf 100064014286859) (lf 936853188446388286) (lf 5436088337)) (node (lf 62126769446957) (lf 8043600165833586163756) (lf 62126769446957) (lf 62126769446957)) (node (lf 131956429430984) (lf 8412679177889687191624) (lf 131956429430984) (lf 131956429430984)) (node (lf 140754200477880) (lf 138001058758704) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 88520954929301) (lf 7895909108658213191704) (lf 88520954929301) (lf 88520954929301)) (node (lf 9076653869361651925142) (lf 7379517383576880857140) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 52232909840411) (lf 136347495776332) (lf 52232909840411) (lf 52232909840411)) (node (lf 3277079) (lf 7010528434717234380808) (lf 3277079) (lf 3277079))) (node (node (lf 35736342700049) (lf 8412679151501408124952) (lf 35736342700049) (lf 35736342700049)) (node (lf 106115557105825) (lf 7379562420672666271798) (lf 106115557105825) (lf 106115557105825)) (node (lf 129757741858980) (lf 1035953265735155812) (lf 129757741858980) (lf 129757741858980)) (node (lf 3195205) (lf 7453250294686092181516) (lf 3195205) (lf 3195205)))) (node (node (node (lf 319495) (lf 83569997447179) (lf 891813892027105312) (lf 319495)) (node (lf 58827026571307) (lf 981870486714155036) (lf 58827026571307) (lf 58827026571307)) (node (lf 114912455598217) (lf 1116998268757835840) (lf 114912455598217) (lf 114912455598217)) (node (lf 132507057660081) (lf 138001058578458) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 7748434236364146507923) (lf 1080973869248479239) (lf 7674728344649111994430) (lf 7748434236364146507923)) (node (lf 12282405043) (lf 8043681230626878980140) (lf 12282405043) (lf 12282405043)) (node (lf 14698569923) (lf 8855446071655795523656) (lf 14698569923) (lf 14698569923)) (node (lf 17249018049) (lf 1130517868430622782) (lf 17249018049) (lf 17249018049))) (node (node (lf 12416458905) (lf 774702707247513624) (lf 12416458905) (lf 12416458905)) (node (lf 136902151184565) (lf 9150449850652492824628) (lf 136902151184565) (lf 136902151184565)) (node (lf 53332690034775) (lf 1008923972731666518) (lf 53332690034775) (lf 53332690034775)) (node (lf 3178789) (lf 7674728314962298044424) (lf 3178789) (lf 3178789))) (node (node (lf 2885984291) (lf 1026904285038542872) (lf 2885984291) (lf 2885984291)) (node (lf 13356277955) (lf 8486403093894271664182) (lf 13356277955) (lf 13356277955)) (node (lf 135805726941351) (lf 1117024657037197418) (lf 135805726941351) (lf 135805726941351)) (node (lf 3211601) (lf 7674737324360576057356) (lf 3211601) (lf 3211601)))) (node (node (node (lf 352267) (lf 85770362912779) (lf 999900283352629284) (lf 352267)) (node (lf 1351106279510458404) (lf 8486484144393913319452) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 44535388921925) (lf 8412724209487914467392) (lf 44535388921925) (lf 44535388921925)) (node (lf 2023635) (lf 1130517866417356832) (lf 2023635) (lf 2023635))) (node (node (lf 12147957909) (lf 1117010363385823239) (lf 12147957909) (lf 12147957909)) (node (lf 103916265447589) (lf 8043744281021662281772) (lf 103916265447589) (lf 103916265447589)) (node (lf 14967038151) (lf 1080973870188331080) (lf 14967038151) (lf 14967038151)) (node (lf 3350935) (lf 5460866824533992112136) (lf 3350935) (lf 3350935))) (node (node (lf 15944730714125) (lf 819738702179123224) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953559197) (lf 98963160662068) (lf 12953559197) (lf 12953559197)) (node (lf 123160269373654) (lf 1008926170412744794) (lf 123160269373654) (lf 123160269373654)) (node (lf 3178801) (lf 7010429357724455305228) (lf 3178801) (lf 3178801))) (node (node (lf 10773348923200854310916) (lf 7895981168451274506268) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 11953940559313576148996) (lf 963870382929657910) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7584129097) (lf 1130512367248523272) (lf 7584129097) (lf 7584129097)) (node (lf 3408225) (lf 855785094202769428) (lf 3408225) (lf 3408225)))))) (node (node (node (node (node (lf 90117) (lf 3424613) (lf 7453340371076686266388) (lf 90117)) (node (lf 125905692565667) (lf 9150359765465805717532) (lf 125905692565667) (lf 125905692565667)) (node (lf 15369576645) (lf 8412697182392592056374) (lf 15369576645) (lf 15369576645)) (node (lf 61030076801067) (lf 1130484879725854732) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 42334217805837) (lf 94563100622859) (lf 882806693175001126) (lf 42334217805837)) (node (lf 97318390292621) (lf 1008892085552283676) (lf 97318390292621) (lf 97318390292621)) (node (lf 5436448837) (lf 1008911878103760960) (lf 5436448837) (lf 5436448837)) (node (lf 1859795) (lf 1130500274499485732) (lf 1859795) (lf 1859795))) (node (node (lf 6641530511650192507012) (lf 1117012562409111563) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 846777897163571348) (lf 9150548925446248644652) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 122609976533143) (lf 1035945568885194828) (lf 122609976533143) (lf 122609976533143)) (node (lf 3547567) (lf 6493884492663606050824) (lf 3547567) (lf 3547567))) (node (node (lf 88521223397525) (lf 8265006119719660945432) (lf 88521223397525) (lf 88521223397525)) (node (lf 1564735) (lf 8412679166894570913844) (lf 1564735) (lf 1564735)) (node (lf 1585320401457250336) (lf 9150612001129799385178) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3326257) (lf 8191020978444014092300) (lf 3326257) (lf 3326257)))) (node (node (node (lf 1335443) (lf 3359091) (lf 7674701301061115166742) (lf 1335443)) (node (lf 10847144907794593103878) (lf 8412535038512355262492) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 127007083520195) (lf 1026920779055136822) (lf 127007083520195) (lf 127007083520195)) (node (lf 69826572574823) (lf 1130491477332590612) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 647175) (lf 98964502642699) (lf 7674701312056231444522) (lf 647175)) (node (lf 4228259887) (lf 1116978477951549468) (lf 4228259887) (lf 4228259887)) (node (lf 53331750412361) (lf 963880277192048712) (lf 53331750412361) (lf 53331750412361)) (node (lf 16712130775) (lf 1130525563401519142) (lf 16712130775) (lf 16712130775))) (node (node (lf 14429905047) (lf 136347495776267) (lf 14429905047) (lf 14429905047)) (node (lf 105015777091735) (lf 1035922479409578028) (lf 105015777091735) (lf 105015777091735)) (node (lf 15101141145) (lf 123153758814284) (lf 15101141145) (lf 15101141145)) (node (lf 3244303) (lf 7305604282303086018568) (lf 3244303) (lf 3244303))) (node (node (lf 1269911) (lf 900803496814116888) (lf 1269911) (lf 1269911)) (node (lf 175926223028272) (lf 9150611980239078457396) (lf 175926223028272) (lf 175926223028272)) (node (lf 15369789635) (lf 1026943868799320160) (lf 15369789635) (lf 15369789635)) (node (lf 3522875) (lf 7305631306099873546252) (lf 3522875) (lf 3522875)))) (node (node (node (lf 10000343173) (lf 3383707) (lf 7453340374375221149722) (lf 10000343173)) (node (lf 11879620745) (lf 864776898818342940) (lf 11879620745) (lf 11879620745)) (node (lf 44535120437257) (lf 8486403099391829803072) (lf 44535120437257) (lf 44535120437257)) (node (lf 1958118) (lf 1130511268676403222) (lf 1958118) (lf 1958118))) (node (node (lf 5570207763) (lf 1008911876090232843) (lf 936856486981271620) (lf 5570207763)) (node (lf 11216124835161333661712) (lf 8855256905078282829868) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 1728595) (lf 963880279876485192) (lf 1728595) (lf 1728595)) (node (lf 2105581) (lf 1130525564072607792) (lf 2105581) (lf 2105581))) (node (node (lf 10805780631) (lf 8855139800492854706200) (lf 10805780631) (lf 10805780631)) (node (lf 12416639157) (lf 8855256909476329340980) (lf 12416639157) (lf 12416639157)) (node (lf 1126021967331803290) (lf 8412697199984778100822) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3162395) (lf 891813890416492552) (lf 3162395) (lf 3162395))) (node (node (lf 10625756967207516176400) (lf 981868288764755992) (lf 10625756967207516176400) (lf 10625756967207516176400)) (node (lf 9445602264933595545776) (lf 8412580088802280210486) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7449927751) (lf 1117018059967381604) (lf 7449927751) (lf 7449927751)) (node (lf 3227975) (lf 855785093665898508) (lf 3227975) (lf 3227975)))) (node (node (node (lf 9739988966106397196292) (lf 810733698323546123) (lf 7453340377673756033056) (lf 9739988966106397196292)) (node (lf 90068884478223274941366282) (lf 1080949679992700956) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 58829979623499) (lf 963875880487796800) (lf 58829979623499) (lf 58829979623499)) (node (lf 9445818464107209818288) (lf 1130517866014703642) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 83417800140907063963435012) (lf 123151745384459) (lf 8191264200311683235902) (lf 83417800140907063963435012)) (node (lf 819754100241744018) (lf 8855337969871575646252) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 14094467220) (lf 8855464086054305038408) (lf 14094467220) (lf 14094467220)) (node (lf 3162371) (lf 1130534361507938372) (lf 3162371) (lf 3162371))) (node (node (lf 6107144219) (lf 8486313005409049673752) (lf 6107144219) (lf 6107144219)) (node (lf 16711622809) (lf 8412616116499787612212) (lf 16711622809) (lf 16711622809)) (node (lf 52232909938767) (lf 1026938371241181270) (lf 52232909938767) (lf 52232909938767)) (node (lf 3227943) (lf 7674755336560062316552) (lf 3227943) (lf 3227943))) (node (node (lf 15235063971) (lf 9150620972045170425880) (lf 15235063971) (lf 15235063971)) (node (lf 14161600707) (lf 963870381587398710) (lf 14161600707) (lf 14161600707)) (node (lf 1071983720075411622) (lf 1130484879457419272) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3408215) (lf 828747003763834900) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 286727) (lf 3211625) (lf 828750302432985110) (lf 286727)) (node (lf 15369347237) (lf 8264952078723155656732) (lf 15369347237) (lf 15369347237)) (node (lf 1026930679425286276) (lf 9150566945342316298294) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1630363545428901930) (lf 1130493675819008012) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 95118293049477) (lf 1116987273641295883) (lf 999900283486847014) (lf 95118293049477)) (node (lf 103915728511117) (lf 8486529180390187106332) (lf 103915728511117) (lf 103915728511117)) (node (lf 12248998395249496195084) (lf 9150611986836148224064) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 2023543) (lf 1130512369127571492) (lf 2023543) (lf 2023543))) (node (node (lf 47832446984211) (lf 1035951066443415559) (lf 47832446984211) (lf 47832446984211)) (node (lf 1499191) (lf 981879283881033772) (lf 1499191) (lf 1499191)) (node (lf 2040023) (lf 1008926169741606988) (lf 2040023) (lf 2040023)) (node (lf 3227913) (lf 5682263782215928414216) (lf 3227913) (lf 3227913))) (node (node (lf 103914386186381) (lf 8855301930079440338968) (lf 103914386186381) (lf 103914386186381)) (node (lf 35738356211759) (lf 981883681927544884) (lf 35738356211759) (lf 35738356211759)) (node (lf 123710025113761) (lf 9150621008329054142554) (lf 123710025113761) (lf 123710025113761)) (node (lf 3473717) (lf 828744804203675660) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1089541) (lf 3252619) (lf 8781541974282720559126) (lf 1089541)) (node (lf 12282290339) (lf 9150404801462079504412) (lf 12282290339) (lf 12282290339)) (node (lf 126457260597442) (lf 1035927978309894198) (lf 126457260597442) (lf 126457260597442)) (node (lf 61030076833871) (lf 1130500273425743892) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 2214731789) (lf 981884780365135883) (lf 855785096081817648) (lf 2214731789)) (node (lf 7449468971) (lf 8412526040109193527340) (lf 7449468971) (lf 7449468971)) (node (lf 62128917192781) (lf 1035937872303718472) (lf 62128917192781) (lf 62128917192781)) (node (lf 16577650871) (lf 1130507971483648042) (lf 16577650871) (lf 16577650871))) (node (node (lf 13745439023113) (lf 131949851967499) (lf 13745439023113) (lf 13745439023113)) (node (lf 105015642841239) (lf 1080958476085968940) (lf 105015642841239) (lf 105015642841239)) (node (lf 1794139) (lf 1117018059967332428) (lf 1794139) (lf 1794139)) (node (lf 3178773) (lf 7305631303900850290696) (lf 3178773) (lf 3178773))) (node (node (lf 1826967) (lf 1026904284635693080) (lf 1826967) (lf 1826967)) (node (lf 106115691421873) (lf 1035926878798266420) (lf 106115691421873) (lf 106115691421873)) (node (lf 1035953273856082082) (lf 1035951068054077536) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3375425) (lf 7453223273088327909388) (lf 3375425) (lf 3375425)))) (node (node (node (lf 11074117765) (lf 3506559) (lf 8781587012478017601562) (lf 11074117765)) (node (lf 101166882275492) (lf 8265042150715703230492) (lf 101166882275492) (lf 101166882275492)) (node (lf 114912455614661) (lf 900825487046672448) (lf 114912455614661) (lf 114912455614661)) (node (lf 62129856716849) (lf 1130525562327777302) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10403094675) (lf 1080969471201902603) (lf 1071965575314260038) (lf 10403094675)) (node (lf 16174817457) (lf 864785691555921964) (lf 16174817457) (lf 16174817457)) (node (lf 1761491) (lf 981894677043822664) (lf 1761491) (lf 1761491)) (node (lf 69826438225983) (lf 138002266783818) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 88520954912905) (lf 774702703892070424) (lf 88520954912905) (lf 88520954912905)) (node (lf 106115288719513) (lf 864790089602433076) (lf 106115288719513) (lf 106115288719513)) (node (lf 745549) (lf 9150566962934502342742) (lf 745549) (lf 745549)) (node (lf 3293467) (lf 7231979435594699227144) (lf 3293467) (lf 3293467))) (node (node (lf 12953329817) (lf 8412724187497681911832) (lf 12953329817) (lf 12953329817)) (node (lf 9445602263833815416992) (lf 9150449851752004452406) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 56631493189671) (lf 1117018060370149476) (lf 56631493189671) (lf 56631493189671)) (node (lf 3457353) (lf 936849886958714892) (lf 3457353) (lf 3457353)))) (node (node (node (lf 9740205143287027277830) (lf 1008892084880637963) (lf 828753601907441700) (lf 9740205143287027277830)) (node (lf 11544125602) (lf 8412679153700431380508) (lf 11544125602) (lf 11544125602)) (node (lf 99740291233317385855918090) (lf 8265123235300205346880) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 974899) (lf 1130494776672829472) (lf 974899) (lf 974899))) (node (node (lf 99516339626131) (lf 7114162187) (lf 8191291225207982391364) (lf 99516339626131)) (node (lf 1387137825643986964) (lf 981879282807177260) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 52232641372183) (lf 8855473093253559795784) (lf 52232641372183) (lf 52232641372183)) (node (lf 3227907) (lf 1130534361642156102) (lf 3227907) (lf 3227907))) (node (node (lf 14698127515) (lf 810731504266543128) (lf 14698127515) (lf 14698127515)) (node (lf 3422904347) (lf 9150485879449511854132) (lf 3422904347) (lf 3422904347)) (node (lf 12913153249393756520526) (lf 1080981565830152278) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 3162411) (lf 5682263784414951669772) (lf 3162411) (lf 3162411))) (node (node (lf 12013887651) (lf 83571340296216) (lf 12013887651) (lf 12013887651)) (node (lf 8338874188302428700867) (lf 1035927976699068470) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 7584145509) (lf 1130493675550572552) (lf 7584145509) (lf 7584145509)) (node (lf 3293533) (lf 828750302298767380) (lf 3293533) (lf 3293533))))) (node (node (node (node (lf 548875) (lf 3441003) (lf 7010528442413815775254) (lf 548875)) (node (lf 99517413499013) (lf 8855247889082935050268) (lf 99517413499013) (lf 99517413499013)) (node (lf 56630151028807) (lf 1008906379203444790) (lf 56630151028807) (lf 56630151028807)) (node (lf 16175177901) (lf 138001058463756) (lf 16175177901) (lf 16175177901))) (node (node (lf 11544002701) (lf 900818886352863243) (lf 855785095679164458) (lf 11544002701)) (node (lf 6936768500368374268044) (lf 1026906485403975708) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 7449747535) (lf 9150620994035402981440) (lf 7449747535) (lf 7449747535)) (node (lf 8121147447) (lf 1130496976098770982) (lf 8121147447) (lf 8121147447))) (node (node (lf 10256777044238889312262) (lf 1117015860944044039) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 11437260579116744491030) (lf 8855446056262632734764) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 16711868617) (lf 1080983764853276748) (lf 16711868617) (lf 16711868617)) (node (lf 3178765) (lf 7674512142180183867400) (lf 3178765) (lf 3178765))) (node (node (lf 846764701413228692) (lf 7896107267041817853976) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 8523341879) (lf 8486511179185817124916) (lf 8523341879) (lf 8523341879)) (node (lf 141302345375905) (lf 119855224012890) (lf 141302345375905) (lf 141302345375905)) (node (lf 3424567) (lf 6272586616372495335436) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4630585349) (lf 3449251) (lf 7305631313796454940698) (lf 4630585349)) (node (lf 126456052375714) (lf 7896071240443822080028) (lf 126456052375714) (lf 126456052375714)) (node (lf 1646665) (lf 9150666024534118629430) (lf 1646665) (lf 1646665)) (node (lf 69826438291503) (lf 1130488178931875862) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 3288473609) (lf 1035927976698888203) (lf 882809992917844030) (lf 3288473609)) (node (lf 1450033) (lf 7379517379178834346028) (lf 1450033) (lf 1450033)) (node (lf 101553901350691461298487312) (lf 109959619117128) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 17249018103) (lf 1130517867088445482) (lf 17249018103) (lf 17249018103))) (node (node (lf 1261021641035644936) (lf 6641530511643681980440) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 135801968320663) (lf 1080958477025542188) (lf 135801968320663) (lf 135801968320663)) (node (lf 6107586635) (lf 1117019159478976588) (lf 6107586635) (lf 6107586635)) (node (lf 3162391) (lf 7231862342004387381256) (lf 3162391) (lf 3162391))) (node (node (lf 35736342732825) (lf 83571340050456) (lf 35736342732825) (lf 35736342732825)) (node (lf 106115691323553) (lf 9150666023434607001652) (lf 106115691323553) (lf 106115691323553)) (node (lf 1603336999258325028) (lf 9150666047623862812768) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3522881) (lf 7010528436916257636364) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13221798021) (lf 900803493189845003) (lf 8191120068630932701216) (lf 13221798021)) (node (lf 101166882259080) (lf 8855337961075482624028) (lf 101166882259080) (lf 101166882259080)) (node (lf 114912455614601) (lf 1026926274868248640) (lf 114912455614601) (lf 114912455614601)) (node (lf 141303419363537) (lf 1130494776270176282) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 14161207443) (lf 1008916274136809483) (lf 1071971072872398928) (lf 14161207443)) (node (lf 434227) (lf 9150449846254446313516) (lf 434227) (lf 434227)) (node (lf 14698602707) (lf 8412724213885960978504) (lf 14698602707) (lf 14698602707)) (node (lf 14093884494345342271550) (lf 1130511271360757822) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 12416393365) (lf 8486276976612030644248) (lf 12416393365) (lf 12416393365)) (node (lf 136901614297241) (lf 8486367063997741006900) (lf 136901614297241) (lf 136901614297241)) (node (lf 630813) (lf 1008923971389489238) (lf 630813) (lf 630813)) (node (lf 3211553) (lf 8781505937789120135176) (lf 3211553) (lf 3211553))) (node (node (lf 1008911880453062808) (lf 9150593950447406153752) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 5033746499) (lf 8043681236124437119030) (lf 5033746499) (lf 5033746499)) (node (lf 131407143526567) (lf 9150666050922397696102) (lf 131407143526567) (lf 131407143526567)) (node (lf 3342667) (lf 7453367388276404027404) (lf 3342667) (lf 3342667)))) (node (node (node (lf 109961364447364) (lf 1080949679992307723) (lf 7305703376888051138596) (lf 109961364447364)) (node (lf 26941055131661) (lf 963856090620674076) (lf 26941055131661) (lf 26941055131661)) (node (lf 1786059) (lf 8855419045659984740416) (lf 1786059) (lf 1786059)) (node (lf 1666396739890462770) (lf 1130507970812559392) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 99516339658901) (lf 1008923970718318603) (lf 99516339658901) (lf 99516339658901)) (node (lf 103915996995749) (lf 1080958476085723180) (lf 103915996995749) (lf 103915996995749)) (node (lf 12618104422856248573974) (lf 1117002666804592712) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3293443) (lf 1130525566220091472) (lf 3293443) (lf 3293443))) (node (node (lf 18143888236565) (lf 8264961083723387158552) (lf 18143888236565) (lf 18143888236565)) (node (lf 172626681348122) (lf 1008905279020564532) (lf 172626681348122) (lf 172626681348122)) (node (lf 15101321435) (lf 1117010363788755030) (lf 15101321435) (lf 15101321435)) (node (lf 3440941) (lf 6272559594774731063308) (lf 3440941) (lf 3440941))) (node (node (lf 55528894275619) (lf 7084324429206577840156) (lf 55528894275619) (lf 55528894275619)) (node (lf 55530505150469) (lf 8043744286519220420662) (lf 55530505150469) (lf 55530505150469)) (node (lf 7584145481) (lf 138001058430984) (lf 7584145481) (lf 7584145481)) (node (lf 3318163) (lf 6493992585651732906004) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309935) (lf 891813891356016662) (lf 77978150488493595035746308)) (node (lf 8412526040113556504708) (lf 7379517370382741323804) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 98531217785703672605851654) (lf 8486529194683838267446) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 62129856929895) (lf 1130525561656688652) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 385041) (lf 1026919677798285323) (lf 999900283755282474) (lf 385041)) (node (lf 8707709974640019669132) (lf 1035913684658733084) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6375989319) (lf 105561572851776) (lf 6375989319) (lf 6375989319)) (node (lf 7986798679) (lf 1130511269750145062) (lf 7986798679) (lf 7986798679))) (node (node (lf 14429659287) (lf 1117018059967332363) (lf 14429659287) (lf 14429659287)) (node (lf 11437512784544503480342) (lf 1026915280154820652) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1843353) (lf 1035951066443415628) (lf 1843353) (lf 1843353)) (node (lf 3293453) (lf 7305586267904576503816) (lf 3293453) (lf 3293453))) (node (node (lf 1319067) (lf 8486403077401597247512) (lf 1319067) (lf 1319067)) (node (lf 12886466742) (lf 1008905281033994292) (lf 12886466742) (lf 12886466742)) (node (lf 7181475939) (lf 8486529217773582450784) (lf 7181475939) (lf 7181475939)) (node (lf 3359035) (lf 7453178237092054122508) (lf 3359035) (lf 3359035)))) (node (node (node (lf 2483200005) (lf 3187075) (lf 7674638252865355120666) (lf 2483200005)) (node (lf 12416589991) (lf 8486367050803601473564) (lf 12416589991) (lf 12416589991)) (node (lf 5436416071) (lf 7896107289032050409536) (lf 5436416071) (lf 5436416071)) (node (lf 16108085478) (lf 1130496975025029142) (lf 16108085478) (lf 16108085478))) (node (node (lf 5436219409) (lf 105558217064459) (lf 999903583229689918) (lf 5436219409)) (node (lf 11215908654132681342992) (lf 8264961094718503436332) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 15034097864) (lf 8486466154184659615816) (lf 15034097864) (lf 15034097864)) (node (lf 2056411) (lf 1130507971886301232) (lf 2056411) (lf 2056411))) (node (node (lf 84122774184073) (lf 8264843990133075312664) (lf 84122774184073) (lf 84122774184073)) (node (lf 9076626847213796245654) (lf 819754093328646196) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122610245001371) (lf 1117024657037197388) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293463) (lf 7231889363602151653384) (lf 3293463) (lf 3293463))) (node (node (lf 53330676293657) (lf 963853890255241240) (lf 53330676293657) (lf 53330676293657)) (node (lf 106115288670369) (lf 864791189114060854) (lf 106115288670369) (lf 106115288670369)) (node (lf 125909249589412) (lf 8855473108646722584676) (lf 125909249589412) (lf 125909249589412)) (node (lf 3227973) (lf 8191120057635816423436) (lf 3227973) (lf 3227973)))) (node (node (node (lf 581639) (lf 1080947480969019403) (lf 936849888300892192) (lf 581639)) (node (lf 7181017131) (lf 1008892084881031196) (lf 7181017131) (lf 7181017131)) (node (lf 13490495625) (lf 105561572606016) (lf 13490495625) (lf 13490495625)) (node (lf 141303419117745) (lf 1130507970409906202) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1220629) (lf 1080973869248479243) (lf 8191237178713918963774) (lf 1220629)) (node (lf 12148170915) (lf 8265042159511796252716) (lf 12148170915) (lf 12148170915)) (node (lf 14698569875) (lf 9150593976835685220424) (lf 14698569875) (lf 14698569875)) (node (lf 17248952545) (lf 1130525565012131902) (lf 17248952545) (lf 17248952545))) (node (node (lf 12416393353) (lf 7379508360984463310872) (lf 12416393353) (lf 12416393353)) (node (lf 12416622745) (lf 900818886621462580) (lf 12416622745) (lf 12416622745)) (node (lf 53332690034767) (lf 8486529212276024311894) (lf 53332690034767) (lf 53332690034767)) (node (lf 3195173) (lf 8191237149027105013768) (lf 3195173) (lf 3195173))) (node (node (lf 2886000675) (lf 8855464059666025971736) (lf 2886000675) (lf 2886000675)) (node (lf 13624713411) (lf 900819988146356278) (lf 13624713411) (lf 13624713411)) (node (lf 131407143297191) (lf 131949851967594) (lf 131407143297191) (lf 131407143297191)) (node (lf 3244369) (lf 8191264172823892541452) (lf 3244369) (lf 3244369)))) (node (node (node (lf 614411) (lf 810742494416699403) (lf 7231979450987862016036) (lf 614411)) (node (lf 1351106279510458380) (lf 9150566931048665137180) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 5436448843) (lf 8486511185782886891584) (lf 5436448843) (lf 5436448843)) (node (lf 2023603) (lf 1130525562998865952) (lf 2023603) (lf 2023603))) (node (node (lf 99516339626117) (lf 1117010363385823243) (lf 99516339626117) (lf 99516339626117)) (node (lf 103916265447573) (lf 8412679162496524402732) (lf 103916265447573) (lf 103916265447573)) (node (lf 14967038103) (lf 1117002667207360584) (lf 14967038103) (lf 14967038103)) (node (lf 3416479) (lf 5682227753418909384712) (lf 3416479) (lf 3416479))) (node (node (lf 1946378261) (lf 9150404799263056248856) (lf 1946378261) (lf 1946378261)) (node (lf 12685058221) (lf 1080962874132234292) (lf 12685058221) (lf 12685058221)) (node (lf 1843297) (lf 8855446081551400173658) (lf 1843297) (lf 1843297)) (node (lf 3211569) (lf 7231790286609372577804) (lf 3211569) (lf 3211569))) (node (node (lf 11611185315) (lf 8043555121041219354652) (lf 11611185315) (lf 11611185315)) (node (lf 11953940561512800755716) (lf 8855401025763917086774) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 8121000009) (lf 1130514566271811592) (lf 8121000009) (lf 8121000009)) (node (lf 3490145) (lf 882806691967041556) (lf 3490145) (lf 3490145)))))) (node (node (node (node (node (lf 155653) (lf 3457381) (lf 7674737328758622568468) (lf 155653)) (node (lf 125906229436579) (lf 7379508363183486566428) (lf 125906229436579) (lf 125906229436579)) (node (lf 13490495621) (lf 8486484158687564480566) (lf 13490495621) (lf 13490495621)) (node (lf 61030076604459) (lf 1130485979237498892) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 80999653353768227677749252) (lf 963864884028997643) (lf 891813892429758502) (lf 80999653353768227677749252)) (node (lf 95119232770189) (lf 8855446047466539712540) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535388872717) (lf 8486529200181396406336) (lf 44535388872717) (lf 44535388872717)) (node (lf 1859763) (lf 138001058660388) (lf 1859763) (lf 1859763))) (node (node (lf 1237015) (lf 119855223881739) (lf 1237015) (lf 1237015)) (node (lf 828761849185206420) (lf 963864886713696300) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 9076798001593970114710) (lf 1080981565829988428) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3383707) (lf 7231754255613330292744) (lf 3383707) (lf 3383707))) (node (node (lf 88521223397517) (lf 8412580072309605793816) (lf 88521223397517) (lf 88521223397517)) (node (lf 4362592311) (lf 8855401024664405458996) (lf 4362592311) (lf 4362592311)) (node (lf 15101321425) (lf 1026940570264436826) (lf 15101321425) (lf 15101321425)) (node (lf 3375413) (lf 8781316788803793485836) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1597587) (lf 3391859) (lf 7453367393773962166294) (lf 1597587)) (node (lf 10847144912192639614982) (lf 8486322014807327686684) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 127008023060679) (lf 1035927976967716918) (lf 127008023060679) (lf 127008023060679)) (node (lf 62129856897103) (lf 1130493676355878932) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 647215) (lf 864791188308672523) (lf 8191210146121038413866) (lf 647215)) (node (lf 7449485359) (lf 7379508371979579588652) (lf 7449485359) (lf 7449485359)) (node (lf 62127843434569) (lf 981894675969966152) (lf 62127843434569) (lf 62127843434569)) (node (lf 16712130743) (lf 1130534359494672422) (lf 16712130743) (lf 16712130743))) (node (node (lf 963870386017198226) (lf 8456585227) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 101717107859607) (lf 8855473077860397006892) (lf 101717107859607) (lf 101717107859607)) (node (lf 16711950489) (lf 1035953265466703948) (lf 16711950489) (lf 16711950489)) (node (lf 3260687) (lf 7674539163777948139528) (lf 3260687) (lf 3260687))) (node (node (lf 1564827) (lf 963853888912982040) (lf 1564827) (lf 1564827)) (node (lf 175926223028256) (lf 1026919679543509044) (lf 175926223028256) (lf 175926223028256)) (node (lf 15369789603) (lf 1035951066711900256) (lf 15369789603) (lf 15369789603)) (node (lf 3244351) (lf 7674566187574735667212) (lf 3244351) (lf 3244351)))) (node (node (node (lf 11074084997) (lf 3408255) (lf 7674701303260138422298) (lf 11074084997)) (node (lf 12416491657) (lf 900805692481929244) (lf 12416491657) (lf 12416491657)) (node (lf 4899512329) (lf 900825485704495168) (lf 4899512329) (lf 4899512329)) (node (lf 1974385) (lf 1130512368188047382) (lf 1974385) (lf 1974385))) (node (node (lf 1812127763) (lf 1035933474257109003) (lf 999906881764573252) (lf 1812127763)) (node (lf 12953460909) (lf 9150404810258172526636) (lf 12953460909) (lf 12953460909)) (node (lf 6107619411) (lf 8265123239698251857992) (lf 6107619411) (lf 6107619411)) (node (lf 2105533) (lf 1130534360165761072) (lf 2105533) (lf 2105533))) (node (node (lf 101715094462601) (lf 9150287705672744402968) (lf 101715094462601) (lf 101715094462601)) (node (lf 101717107974297) (lf 9150404814656219037748) (lf 101717107974297) (lf 101717107974297)) (node (lf 1126020317460381850) (lf 8486484176279750525014) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3195163) (lf 936849886690279432) (lf 3195163) (lf 3195163))) (node (node (lf 10805813401) (lf 8855419023669752184856) (lf 10805813401) (lf 10805813401)) (node (lf 9445602264933595545760) (lf 8486367065097252634678) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7449927719) (lf 125352782151780) (lf 7449927719) (lf 7449927719)) (node (lf 3260743) (lf 882806691430170636) (lf 3260743) (lf 3260743)))) (node (node (node (lf 79791760533807327459983364) (lf 864776894657298443) (lf 8191210140623480274976) (lf 79791760533807327459983364)) (node (lf 11544125602) (lf 1116978477548535836) (lf 11544125602) (lf 11544125602)) (node (lf 58829979639883) (lf 8855401031261475225664) (lf 58829979639883) (lf 58829979639883)) (node (lf 1153054011731607728) (lf 1130525562596212762) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 10182728842672787832836) (lf 125351037075463) (lf 8191291221909447508030) (lf 10182728842672787832836)) (node (lf 1482805) (lf 9150485875051465343020) (lf 1482805) (lf 1482805)) (node (lf 1761367) (lf 9150611991234194735176) (lf 1761367) (lf 1761367)) (node (lf 3187075) (lf 1130514570432561222) (lf 3187075) (lf 3187075))) (node (node (lf 6107127827) (lf 810731502924365848) (lf 6107127827) (lf 6107127827)) (node (lf 9150449853405433594008) (lf 8486403092794760036404) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 69825364451415) (lf 1035945569153761366) (lf 69825364451415) (lf 69825364451415)) (node (lf 3260711) (lf 8191291192222633558024) (lf 3260711) (lf 3260711))) (node (node (lf 11476983971) (lf 1035911485635477528) (lf 11476983971) (lf 11476983971)) (node (lf 15235342531) (lf 981884780365316150) (lf 15235342531) (lf 15235342531)) (node (lf 1108012517094375590) (lf 1130485978969063432) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3424599) (lf 7010456383720266088468) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 548871) (lf 3309929) (lf 7674566193072293806102) (lf 548871)) (node (lf 12148056197) (lf 8412526031313100505116) (lf 12148056197) (lf 12148056197)) (node (lf 1630279) (lf 981884782781349942) (lf 1630279) (lf 1630279)) (node (lf 1630361895557480490) (lf 1130494775330652172) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 94568470126724) (lf 94566456066059) (lf 1071957877524906022) (lf 94568470126724)) (node (lf 130304007577741) (lf 1026906484061798428) (lf 130304007577741) (lf 130304007577741)) (node (lf 5436465227) (lf 1026926276613275712) (lf 5436465227) (lf 5436465227)) (node (lf 8523817079) (lf 1130514568150859812) (lf 8523817079) (lf 8523817079))) (node (node (lf 10256632912558071889926) (lf 1035951066443415563) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 30239992635415) (lf 9150566939844758159404) (lf 30239992635415) (lf 30239992635415)) (node (lf 1761433) (lf 1026940568519524428) (lf 1761433) (lf 1761433)) (node (lf 3260681) (lf 5903624711100845686792) (lf 3260681) (lf 3260681))) (node (node (lf 88521223348365) (lf 9150449835259330035736) (lf 88521223348365) (lf 88521223348365)) (node (lf 69823350956087) (lf 9150566944242804670516) (lf 69823350956087) (lf 69823350956087)) (node (lf 17248821457) (lf 1035947769519194202) (lf 17248821457) (lf 17248821457)) (node (lf 3522869) (lf 7231799293808627335180) (lf 3522869) (lf 3522869)))) (node (node (node (lf 872488965) (lf 3375481) (lf 7674755344256643710998) (lf 872488965)) (node (lf 15503515811) (lf 819740902544556060) (lf 15503515811) (lf 15503515811)) (node (lf 1035945575462789314) (lf 1080963973644107830) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 69826438324303) (lf 1130507970007253012) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 3288473613) (lf 1008906378532012039) (lf 891813893100847152) (lf 3288473613)) (node (lf 4228243495) (lf 8855247897879028072492) (lf 4228243495) (lf 4228243495)) (node (lf 62128917192777) (lf 109958276939848) (lf 62128917192777) (lf 62128917192777)) (node (lf 1117028512710705334) (lf 1130511270018580522) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 18143619768329) (lf 136347898544135) (lf 18143619768329) (lf 18143619768329)) (node (lf 100617327796375) (lf 1116987273641803820) (lf 100617327796375) (lf 100617327796375)) (node (lf 6376087635) (lf 125352782102604) (lf 6376087635) (lf 6376087635)) (node (lf 3195157) (lf 7674566185375712411656) (lf 3195157) (lf 3195157))) (node (node (lf 1827007) (lf 1035911484024651800) (lf 1827007) (lf 1827007)) (node (lf 106115691421857) (lf 1080962874132480052) (lf 106115691421857) (lf 106115691421857)) (node (lf 1876069) (lf 1080987063388291168) (lf 1876069) (lf 1876069)) (node (lf 3408193) (lf 828753600296828940) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13221601413) (lf 3539327) (lf 828753601639006240) (lf 13221601413)) (node (lf 96768164659336) (lf 8412616103305648078876) (lf 96768164659336) (lf 96768164659336)) (node (lf 13490512069) (lf 963875879145537600) (lf 13490512069) (lf 13490512069)) (node (lf 7583965233) (lf 1130534358420930582) (lf 7583965233) (lf 7583965233))) (node (node (lf 12013707411) (lf 1116998268757737483) (lf 936859785516154954) (lf 12013707411)) (node (lf 131954281685164) (lf 8043645201829859950636) (lf 131954281685164) (lf 131954281685164)) (node (lf 1794259) (lf 8855419050058031251528) (lf 1794259) (lf 1794259)) (node (lf 1720444884563640414) (lf 138002669437008) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 10805780629) (lf 7895981166252251250712) (lf 10805780629) (lf 10805780629)) (node (lf 136902151184567) (lf 7896071253637961613364) (lf 136902151184567) (lf 136902151184567)) (node (lf 745501) (lf 981902374967394390) (lf 745501) (lf 745501)) (node (lf 3326235) (lf 7305766411889671651336) (lf 3326235) (lf 3326235))) (node (node (lf 15101075617) (lf 8486511163792654336024) (lf 15101075617) (lf 15101075617)) (node (lf 1597507) (lf 864791192469504054) (lf 1597507) (lf 1597507)) (node (lf 61029808136231) (lf 1080990361923174502) (lf 61029808136231) (lf 61029808136231)) (node (lf 3162443) (lf 999900281742016524) (lf 3162443) (lf 3162443)))) (node (node (node (lf 10268778629) (lf 1026906483658555403) (lf 828755800930730020) (lf 10268778629)) (node (lf 1400994) (lf 963856089278496796) (lf 1400994) (lf 1400994)) (node (lf 99740291233317385788735498) (lf 8412697187890150195264) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 811091) (lf 1130496975696117792) (lf 811091) (lf 811091))) (node (node (lf 10537312403) (lf 131948912148491) (lf 7674755370644922777670) (lf 10537312403)) (node (lf 169328347742228) (lf 1008900880974053420) (lf 169328347742228) (lf 169328347742228)) (node (lf 12618104422856248672326) (lf 9150620998433449492552) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3252619) (lf 1130517869235929162) (lf 3252619) (lf 3252619))) (node (node (lf 120407060603027) (lf 7084369463003828371480) (lf 120407060603027) (lf 120407060603027)) (node (lf 172627486720042) (lf 900818889976905780) (lf 172627486720042) (lf 172627486720042)) (node (lf 12913288357932669026382) (lf 1117010363385987158) (lf 12913288357932669026382) (lf 12913288357932669026382)) (node (lf 3195179) (lf 5903624713299868942348) (lf 3195179) (lf 3195179))) (node (node (lf 15235113123) (lf 9150666008041444212760) (lf 15235113123) (lf 15235113123)) (node (lf 1613893) (lf 1080963973643862070) (lf 1613893) (lf 1613893)) (node (lf 8121016421) (lf 1130494775062216712) (lf 8121016421) (lf 8121016421)) (node (lf 3211615) (lf 7010483405318030360596) (lf 3211615) (lf 3211615))))) (node (node (node (node (lf 286739) (lf 3457387) (lf 828759098526138390) (lf 286739)) (node (lf 125906229502117) (lf 9150395794262824747036) (lf 125906229502117) (lf 125906229502117)) (node (lf 56630687899719) (lf 8855446061760190873654) (lf 56630687899719) (lf 56630687899719)) (node (lf 15906676909) (lf 1130507969470382092) (lf 15906676909) (lf 15906676909))) (node (node (lf 94568470126724) (lf 98961147199499) (lf 882806693443436586) (lf 94568470126724)) (node (lf 8707709976289488486564) (lf 1035913683316555804) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5302214727) (lf 1035933475868033088) (lf 5302214727) (lf 5302214727)) (node (lf 8523800679) (lf 1130500274633703462) (lf 8523800679) (lf 8523800679))) (node (node (lf 10256777044238822162438) (lf 1117015860944044043) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 11437512784544503578662) (lf 9150593961442522431532) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 16711868569) (lf 1117012562409111628) (lf 16711868569) (lf 16711868569)) (node (lf 3195149) (lf 828744803935240200) (lf 3195149) (lf 3195149))) (node (node (lf 846764701413228684) (lf 8043681219631762702360) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 8523341871) (lf 1008905279691817012) (lf 8523341871) (lf 8523341871)) (node (lf 1153045214564843680) (lf 9150666044325327929434) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3473719) (lf 828747003226963980) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1409392645) (lf 3473785) (lf 7674566195271317061658) (lf 1409392645)) (node (lf 11879637157) (lf 8043645193033766928412) (lf 11879637157) (lf 11879637157)) (node (lf 44535120453701) (lf 1080963974583681078) (lf 44535120453701) (lf 44535120453701)) (node (lf 110620845065368920025317422) (lf 1130491477466808342) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 5435957257) (lf 1116992771199516679) (lf 891817192172601406) (lf 5435957257)) (node (lf 35737416622125) (lf 819749695282135084) (lf 35737416622125) (lf 35737416622125)) (node (lf 101553901350691461298454544) (lf 8043744296414825070664) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16712130745) (lf 1130525563669954602) (lf 16712130745) (lf 16712130745))) (node (node (lf 1261025489527685128) (lf 7379400274593406222360) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 7010591510958326464662) (lf 1116987274044571692) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6107521051) (lf 126452293746764) (lf 6107521051) (lf 6107521051)) (node (lf 3211543) (lf 828753600028393480) (lf 3211543) (lf 3211543))) (node (node (lf 53328528777241) (lf 8043744270026546003992) (lf 53328528777241) (lf 53328528777241)) (node (lf 141300197744817) (lf 1080962875072053300) (lf 141300197744817) (lf 141300197744817)) (node (lf 130307497681061) (lf 1080987064327864416) (lf 130307497681061) (lf 130307497681061)) (node (lf 3547567) (lf 7231889365801174908940) (lf 3547567) (lf 3547567)))) (node (node (node (lf 73735) (lf 83567984181259) (lf 855785095008075808) (lf 73735)) (node (lf 1400875) (lf 9150485866255372320796) (lf 1400875) (lf 1400875)) (node (lf 13490512009) (lf 1035933474257207360) (lf 13490512009) (lf 13490512009)) (node (lf 141303419363505) (lf 1130496975293464602) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 12013756563) (lf 1026930672914726923) (lf 1071978769453793374) (lf 12013756563)) (node (lf 450611) (lf 864785694911365164) (lf 450611) (lf 450611)) (node (lf 14430134467) (lf 8486511190180933402696) (lf 14430134467) (lf 14430134467)) (node (lf 17249018097) (lf 1130512370872401982) (lf 17249018097) (lf 17249018097))) (node (node (lf 101715631349897) (lf 774702705905336344) (lf 101715631349897) (lf 101715631349897)) (node (lf 12953526453) (lf 864790091615698996) (lf 12953526453) (lf 12953526453)) (node (lf 1567305452923486236) (lf 8855446079352376918102) (lf 1567305452923486236) (lf 1567305452923486236)) (node (lf 3244321) (lf 7305793433487435923464) (lf 3244321) (lf 3244321))) (node (node (lf 1335331) (lf 1008889887871205400) (lf 1335331) (lf 1335331)) (node (lf 5570650179) (lf 8265042165009354391606) (lf 5570650179) (lf 5570650179)) (node (lf 127008828350631) (lf 1080990362862747750) (lf 127008828350631) (lf 127008828350631)) (node (lf 3391821) (lf 8781532961585907662860) (lf 3391821) (lf 3391821)))) (node (node (node (lf 106507) (lf 1116978477548142599) (lf 855785095276511268) (lf 106507)) (node (lf 24741897609229) (lf 8265123215508996046876) (lf 24741897609229) (lf 24741897609229)) (node (lf 14631395522) (lf 9150566950839874437184) (lf 14631395522) (lf 14631395522)) (node (lf 2056439) (lf 1130512368859136032) (lf 2056439) (lf 2056439))) (node (node (lf 10537345173) (lf 117654858416139) (lf 10537345173) (lf 10537345173)) (node (lf 103915996995733) (lf 1116987273641558060) (lf 103915996995733) (lf 103915996995733)) (node (lf 14430134471) (lf 109959619362888) (lf 14430134471) (lf 14430134471)) (node (lf 3318163) (lf 1130534362313244752) (lf 3318163) (lf 3318163))) (node (node (lf 18143888236557) (lf 8412535036313332006936) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953559221) (lf 1026919677798481972) (lf 12953559221) (lf 12953559221)) (node (lf 15101321431) (lf 8412724223781565628506) (lf 15101321431) (lf 15101321431)) (node (lf 3457325) (lf 6493920523659648335884) (lf 3457325) (lf 3457325))) (node (node (lf 55528894341157) (lf 7379472334386467536924) (lf 55528894341157) (lf 55528894341157)) (node (lf 11953832472922519257092) (lf 8265105215404137693238) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 8121016393) (lf 1130507969201946632) (lf 8121016393) (lf 8121016393)) (node (lf 3342687) (lf 828753600833699860) (lf 3342687) (lf 3342687))))) (node (node (node (node (lf 1204357) (lf 3342703) (lf 936849887629803542) (lf 1204357)) (node (lf 1368103) (lf 819740899189112860) (lf 1368103) (lf 1368103)) (node (lf 98531217821732469624815622) (lf 1026920777712959542) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 69826572574827) (lf 1130534357749841932) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 647185) (lf 1035926877187244043) (lf 1071957877793341482) (lf 647185)) (node (lf 8707709976289488437388) (lf 1116978477548781596) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 7449731143) (lf 9150666030031676768320) (lf 7449731143) (lf 7449731143)) (node (lf 7986798647) (lf 1130512369261789222) (lf 7986798647) (lf 7986798647))) (node (node (lf 118209782161559) (lf 125352782102539) (lf 118209782161559) (lf 118209782161559)) (node (lf 101717107957927) (lf 8855464070661142249516) (lf 101717107957927) (lf 101717107957927)) (node (lf 2040009) (lf 123152416637004) (lf 2040009) (lf 2040009)) (node (lf 3326221) (lf 7674521149379438624776) (lf 3326221) (lf 3326221))) (node (node (lf 1319063) (lf 900803495471939608) (lf 1319063) (lf 1319063)) (node (lf 1581121) (lf 8486529193584326639668) (lf 1581121) (lf 1581121)) (node (lf 7181492323) (lf 1026943867457142880) (lf 7181492323) (lf 7181492323)) (node (lf 3391803) (lf 7674539165976971395084) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4630683653) (lf 3219847) (lf 855785094605422618) (lf 4630683653)) (node (lf 11879637129) (lf 864776897476165660) (lf 11879637129) (lf 11879637129)) (node (lf 44535120453641) (lf 8043681241621995257920) (lf 44535120453641) (lf 44535120453641)) (node (lf 16108085478) (lf 1130500273559961622) (lf 16108085478) (lf 16108085478))) (node (node (lf 1204243) (lf 963875879145439243) (lf 1071961177267748926) (lf 1204243)) (node (lf 11216124826914795126800) (lf 8412535047308448284716) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 16107839688) (lf 963880278534307912) (lf 16107839688) (lf 16107839688)) (node (lf 2105595) (lf 1130512369932877872) (lf 2105595) (lf 2105595))) (node (node (lf 101715094462613) (lf 8412417942723020161048) (lf 101715094462613) (lf 101715094462613)) (node (lf 9076653869361651826838) (lf 8264961099116549947444) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 120410684874907) (lf 131949851967564) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326231) (lf 7674611221371986198536) (lf 3326231) (lf 3326231))) (node (node (lf 10625612834976674545680) (lf 8855401009271242670104) (lf 10625612834976674545680) (lf 10625612834976674545680)) (node (lf 141300197695649) (lf 7896071254737473241142) (lf 141300197695649) (lf 141300197695649)) (node (lf 1062975421309026468) (lf 9150621013826612281444) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3342661) (lf 828759097855049740) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1122313) (lf 1116976278524854279) (lf 999900283084193824) (lf 1122313)) (node (lf 3154468899) (lf 1026906483658948636) (lf 3154468899) (lf 3154468899)) (node (lf 14027399305) (lf 8043744292016778559552) (lf 14027399305) (lf 14027399305)) (node (lf 1153054011731837136) (lf 1130511268944838682) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 29138736029715) (lf 109959619084299) (lf 7674737351848366751806) (lf 29138736029715)) (node (lf 12148170899) (lf 8412616112101741101100) (lf 12148170899) (lf 12148170899)) (node (lf 1728709) (lf 1008916276150272072) (lf 1728709) (lf 1728709)) (node (lf 17248952513) (lf 1130534361105285182) (lf 17248952513) (lf 17248952513))) (node (node (lf 6789122479188201341064) (lf 810731500911099928) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 16711622837) (lf 7896107282434980642868) (lf 16711622837) (lf 16711622837)) (node (lf 69825498701915) (lf 1026938369899003990) (lf 69825498701915) (lf 69825498701915)) (node (lf 3227941) (lf 7453376393276635529224) (lf 3227941) (lf 3227941))) (node (node (lf 11208532131) (lf 9150611964845915668504) (lf 11208532131) (lf 11208532131)) (node (lf 14161584323) (lf 8855337975369133785142) (lf 14161584323) (lf 14161584323)) (node (lf 135805189808295) (lf 136347898544234) (lf 135805189808295) (lf 135805189808295)) (node (lf 3260753) (lf 8781559983183671934988) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1155085) (lf 819749693805658123) (lf 828755801064947750) (lf 1155085)) (node (lf 1351104630041640972) (lf 981870489130188828) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 44535388921869) (lf 1008911876761583680) (lf 44535388921869) (lf 44535388921869)) (node (lf 2056419) (lf 1130534359092019232) (lf 2056419) (lf 2056419))) (node (node (lf 10537312389) (lf 117656200593419) (lf 10537312389) (lf 10537312389)) (node (lf 101716973625493) (lf 8486466138791496826924) (lf 101716973625493) (lf 101716973625493)) (node (lf 16577650887) (lf 981902372551442508) (lf 16577650887) (lf 16577650887)) (node (lf 3449251) (lf 5903588682303826657288) (lf 3449251) (lf 3449251))) (node (node (lf 18143888187405) (lf 819738703521300504) (lf 18143888187405) (lf 18143888187405)) (node (lf 12685058205) (lf 1116991671688069172) (lf 12685058205) (lf 12685058205)) (node (lf 6510338081) (lf 9150593986731289870426) (lf 6510338081) (lf 6510338081)) (node (lf 3244337) (lf 7305577262904345001996) (lf 3244337) (lf 3244337))) (node (node (lf 12148056227) (lf 8264916049926136627228) (lf 12148056227) (lf 12148056227)) (node (lf 13490495683) (lf 9150548930943806783542) (lf 13490495683) (lf 13490495683)) (node (lf 8121098313) (lf 1130517864806744072) (lf 8121098313) (lf 8121098313)) (node (lf 3514795) (lf 891813891221798932) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 286725) (lf 3539301) (lf 7674755343157132083220) (lf 286725)) (node (lf 12148121765) (lf 810733699934355484) (lf 12148121765) (lf 12148121765)) (node (lf 125907571875973) (lf 981884781439172662) (lf 125907571875973) (lf 125907571875973)) (node (lf 1630363545429098570) (lf 1130488178260787212) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 81000833945388945089052676) (lf 1008900880973791243) (lf 909828290939273254) (lf 81000833945388945089052676)) (node (lf 130303739125901) (lf 9150593952646429409308) (lf 130303739125901) (lf 130303739125901)) (node (lf 5436448781) (lf 1026926275271098432) (lf 5436448781) (lf 5436448781)) (node (lf 1728691) (lf 1130507971080994852) (lf 1728691) (lf 1728691))) (node (node (lf 30238247673875) (lf 1026943867054456839) (lf 30238247673875) (lf 30238247673875)) (node (lf 846776247694688404) (lf 8265123224305089069100) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1843415) (lf 1117010363385823308) (lf 1843415) (lf 1843415)) (node (lf 3178761) (lf 7453115184498247565320) (lf 3178761) (lf 3178761))) (node (node (lf 103914654638235) (lf 8486367048604578218008) (lf 103914654638235) (lf 103914654638235)) (node (lf 4362592303) (lf 9150548929844295155764) (lf 4362592303) (lf 4362592303)) (node (lf 17248821471) (lf 1035947768177016922) (lf 17248821471) (lf 17248821471)) (node (lf 3391797) (lf 6051207673089068548108) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1597603) (lf 3424627) (lf 7674728322658879438870) (lf 1597603)) (node (lf 10847144912193109417990) (lf 819740901202378780) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 127008023044291) (lf 8855473083357955145782) (lf 127008023044291) (lf 127008023044291)) (node (lf 62129856897071) (lf 1130494775867523092) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 9961593105863934033926) (lf 100060658843659) (lf 7674728333653995716650) (lf 9961593105863934033926)) (node (lf 3154468903) (lf 810742496027377708) (lf 3154468903) (lf 3154468903)) (node (lf 53331750395977) (lf 1008916274136842312) (lf 53331750395977) (lf 53331750395977)) (node (lf 16577781975) (lf 1130500274902138922) (lf 16577781975) (lf 16577781975))) (node (node (lf 1253401) (lf 1117024657037197319) (lf 1253401) (lf 1253401)) (node (lf 135802102669463) (lf 9150620983040286703660) (lf 135802102669463) (lf 135802102669463)) (node (lf 16711753881) (lf 125351439925324) (lf 16711753881) (lf 16711753881)) (node (lf 3293455) (lf 828750301493461000) (lf 3293455) (lf 3293455))) (node (node (lf 1826971) (lf 981868287690899480) (lf 1826971) (lf 1826971)) (node (lf 1441187619047604256) (lf 8855473082258443518004) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15504007363) (lf 8855473106447699329120) (lf 15504007363) (lf 15504007363)) (node (lf 3277119) (lf 828752500785184780) (lf 3277119) (lf 3277119)))) (node (node (node (lf 13221568645) (lf 3441023) (lf 7674728324857902694426) (lf 13221568645)) (node (lf 12416589961) (lf 7896107269240841109532) (lf 12416589961) (lf 12416589961)) (node (lf 5436416009) (lf 8855337980866691924032) (lf 5436416009) (lf 5436416009)) (node (lf 7584211025) (lf 1130514567211335702) (lf 7584211025) (lf 7584211025))) (node (node (lf 5570224147) (lf 105560230330375) (lf 1071964475802632260) (lf 5570224147)) (node (lf 16174686381) (lf 819749698637578284) (lf 16174686381) (lf 16174686381)) (node (lf 5839151171) (lf 8412697192288196706376) (lf 5839151171) (lf 5839151171)) (node (lf 1941693) (lf 138001461477438) (lf 1941693) (lf 1941693))) (node (node (lf 10268893321) (lf 702645113209454616) (lf 10268893321) (lf 10268893321)) (node (lf 136901614297269) (lf 819754096684089396) (lf 136901614297269) (lf 136901614297269)) (node (lf 9224371956382669815962) (lf 981902373625217110) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3244315) (lf 999900281473581064) (lf 3244315) (lf 3244315))) (node (node (lf 12953329821) (lf 9150566928849641881624) (lf 12953329821) (lf 12953329821)) (node (lf 9445602264933595480224) (lf 864791191127326774) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 6912794663) (lf 9150666049822886068324) (lf 6912794663) (lf 6912794663)) (node (lf 3293511) (lf 891813890684928012) (lf 3293511) (lf 3293511)))) (node (node (node (lf 9740205138888510980100) (lf 85767007469579) (lf 7674737335355692335136) (lf 9740205138888510980100)) (node (lf 11544125602) (lf 85770363306012) (lf 11544125602) (lf 11544125602)) (node (lf 58829979607107) (lf 9150548936441364922432) (lf 58829979607107) (lf 58829979607107)) (node (lf 1153054011597390000) (lf 1130534358689366042) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 86321931657363) (lf 125351037075467) (lf 7674737355146901635140) (lf 86321931657363)) (node (lf 169328347856932) (lf 900814491930394668) (lf 169328347856932) (lf 169328347856932)) (node (lf 52232641470535) (lf 1026930674659786824) (lf 52232641470535) (lf 52232641470535)) (node (lf 3195139) (lf 1130517868967493702) (lf 3195139) (lf 3195139))) (node (node (lf 10404368996933625331722) (lf 8855247886883911794712) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 4228276267) (lf 900818888634728500) (lf 4228276267) (lf 4228276267)) (node (lf 69825364451407) (lf 9150621006130030886998) (lf 69825364451407) (lf 69825364451407)) (node (lf 3309863) (lf 8781587002582412951560) (lf 3309863) (lf 3309863))) (node (node (lf 12013854883) (lf 1080947480969691160) (lf 12013854883) (lf 12013854883)) (node (lf 14161633475) (lf 1008906378532192310) (lf 14161633475) (lf 14161633475)) (node (lf 1108016365720617126) (lf 1130488177992351752) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3490135) (lf 7305604288900155785236) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 155659) (lf 3359083) (lf 828753600967917590) (lf 155659)) (node (lf 15369412773) (lf 8486313007608072929308) (lf 15369412773) (lf 15369412773)) (node (lf 47833655337027) (lf 8412724203990356328502) (lf 47833655337027) (lf 47833655337027)) (node (lf 13355938164155175485482) (lf 1130496974353940492) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 10470137988) (lf 819754091852234763) (lf 828759099868315690) (lf 10470137988)) (node (lf 103915460010125) (lf 8855464061865049227292) (lf 103915460010125) (lf 103915460010125)) (node (lf 5436465223) (lf 1035933474525855808) (lf 5436465223) (lf 5436465223)) (node (lf 8121147495) (lf 1130525563267301412) (lf 8121147495) (lf 8121147495))) (node (node (lf 10256777027746147745798) (lf 123152416636939) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 34638307581975) (lf 8412724198492798189612) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101255881) (lf 1035947767908483148) (lf 15101255881) (lf 15101255881)) (node (lf 3293449) (lf 828743704423596040) (lf 3293449) (lf 3293449))) (node (node (lf 103914654638221) (lf 864774699795087384) (lf 103914654638221) (lf 103914654638221)) (node (lf 69823350956079) (lf 981883683269722164) (lf 69823350956079) (lf 69823350956079)) (node (lf 15101206689) (lf 1080983764853407834) (lf 15101206689) (lf 15101206689)) (node (lf 3359031) (lf 7453160222693544607756) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1409359877) (lf 3408249) (lf 828750302701420570) (lf 1409359877)) (node (lf 15503646887) (lf 7379562406379015110684) (lf 15503646887) (lf 15503646887)) (node (lf 126458200129735) (lf 1116992771199942710) (lf 126458200129735) (lf 126458200129735)) (node (lf 69826438324271) (lf 1130525562193559572) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 5435957261) (lf 1008906378532012043) (lf 936849889374634032) (lf 5435957261)) (node (lf 7449468967) (lf 9150395803058917769260) (lf 7449468967) (lf 7449468967)) (node (lf 101553310987325458780586000) (lf 1080973869248512072) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2039929) (lf 1130512369530224682) (lf 2039929) (lf 2039929))) (node (node (lf 18143619751945) (lf 136347898544139) (lf 18143619751945) (lf 18143619751945)) (node (lf 105015642742935) (lf 94566456573996) (lf 105015642742935) (lf 105015642742935)) (node (lf 6376087627) (lf 126450951569484) (lf 6376087627) (lf 6376087627)) (node (lf 3227925) (lf 6272631650169745866760) (lf 3227925) (lf 3227925))) (node (node (lf 999903581619568790) (lf 1080947480969445400) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 106115691389105) (lf 1116991671688314932) (lf 106115691389105) (lf 106115691389105)) (node (lf 6778806309) (lf 1117015860944126048) (lf 6778806309) (lf 6778806309)) (node (lf 3440961) (lf 7453232280287582666764) (lf 3440961) (lf 3440961)))) (node (node (node (lf 11074183301) (lf 774702701744422923) (lf 7010528447911373914144) (lf 11074183301)) (node (lf 101166211170440) (lf 8486403079600620503068) (lf 101166211170440) (lf 101166211170440)) (node (lf 110514274869385) (lf 981890277923455040) (lf 110514274869385) (lf 110514274869385)) (node (lf 1657386792661942320) (lf 1130491477735243802) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 14161191059) (lf 105561572507659) (lf 999910180299456586) (lf 14161191059)) (node (lf 1466419) (lf 8412580083304722071596) (lf 1466419) (lf 1466419)) (node (lf 1728707) (lf 9150566955237920948296) (lf 1728707) (lf 1728707)) (node (lf 1720444884563640382) (lf 138003608961118) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 101715094446217) (lf 8043555118842196099096) (lf 101715094446217) (lf 101715094446217)) (node (lf 12416639129) (lf 8265006135112823734324) (lf 12416639129) (lf 12416639129)) (node (lf 794701) (lf 8412724221582542372950) (lf 794701) (lf 794701)) (node (lf 3440925) (lf 7674701293364533772296) (lf 3440925) (lf 3440925))) (node (node (lf 106113677893785) (lf 1008889886529028120) (lf 106113677893785) (lf 106113677893785)) (node (lf 4765294659) (lf 900819986133090358) (lf 4765294659) (lf 4765294659)) (node (lf 108203214782563297027211302) (lf 1117019159479009382) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3195211) (lf 7231979437793722482700) (lf 3195211) (lf 3195211)))) (node (node (node (lf 13490004101) (lf 1035913683047514123) (lf 7305676355290286866468) (lf 13490004101)) (node (lf 1417261) (lf 8855401011470265925660) (lf 1417261) (lf 1417261)) (node (lf 14631395522) (lf 8486484164185122619456) (lf 14631395522) (lf 14631395522)) (node (lf 811059) (lf 1130500274231050272) (lf 811059) (lf 811059))) (node (node (lf 12147925139) (lf 136347495530507) (lf 8191291226307494019142) (lf 12147925139)) (node (lf 101716973740197) (lf 1026915279751970860) (lf 101716973740197) (lf 101716973740197)) (node (lf 12618104422856248672278) (lf 1035937873914544200) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3260675) (lf 1130525565817438282) (lf 3260675) (lf 3260675))) (node (node (lf 119857237680274) (lf 7379517368183718068248) (lf 119857237680274) (lf 119857237680274)) (node (lf 172627486720026) (lf 963869282075770932) (lf 172627486720026) (lf 172627486720026)) (node (lf 12913288357382577635406) (lf 9150666042126304673878) (lf 12913288357382577635406) (lf 12913288357382577635406)) (node (lf 3260715) (lf 6051198665889813790732) (lf 3260715) (lf 3260715))) (node (node (lf 8338730055520019054755) (lf 1116976278928293912) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 55530505150531) (lf 1116992771199696950) (lf 55530505150531) (lf 55530505150531)) (node (lf 6913040457) (lf 1130496974085505032) (lf 6913040457) (lf 6913040457)) (node (lf 3244383) (lf 7305631310497920057364) (lf 3244383) (lf 3244383))))) (node (node (node (node (lf 548883) (lf 3539307) (lf 855785094336987158) (lf 548883)) (node (lf 125905692565637) (lf 810733703289798684) (lf 125905692565637) (lf 125905692565637)) (node (lf 56630687948871) (lf 9150593966940080570422) (lf 56630687948871) (lf 56630687948871)) (node (lf 131957302001836) (lf 1130512367516958732) (lf 131957302001836) (lf 131957302001836))) (node (node (lf 139275) (lf 1008905279020367879) (lf 891813892698193962) (lf 139275)) (node (lf 8707655931444491223180) (lf 8855473069064303984668) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6375989323) (lf 1080969471202246720) (lf 6375989323) (lf 6375989323)) (node (lf 8523800663) (lf 138001058676774) (lf 8523800663) (lf 8523800663))) (node (node (lf 100615582834835) (lf 123153758814219) (lf 100615582834835) (lf 100615582834835)) (node (lf 11437512784544503578646) (lf 1008900882987483180) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1843401) (lf 119855223881804) (lf 1843401) (lf 1843401)) (node (lf 3244301) (lf 7010438362724686807048) (lf 3244301) (lf 3244301))) (node (node (lf 846763051944411276) (lf 8265042148516679974936) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 11732696719620923899950) (lf 8855446060660679245876) (lf 11732696719620923899950) (lf 11732696719620923899950)) (node (lf 1859683) (lf 1080983765792981082) (lf 1859683) (lf 1859683)) (node (lf 3506487) (lf 7010456379322219577356) (lf 3506487) (lf 3506487)))) (node (node (node (lf 2483134469) (lf 3506553) (lf 828753601236353050) (lf 2483134469)) (node (lf 12416508069) (lf 8265006121918684200988) (lf 12416508069) (lf 12416508069)) (node (lf 4899528773) (lf 1116992771602710582) (lf 4899528773) (lf 4899528773)) (node (lf 110621361578709332299202606) (lf 1130493676490096662) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 3288604689) (lf 1116992771199516683) (lf 909831590682116158) (lf 3288604689)) (node (lf 35737416605713) (lf 7896026213243641315372) (lf 35737416605713) (lf 35737416605713)) (node (lf 132506252353737) (lf 8265105225299742343240) (lf 132506252353737) (lf 132506252353737)) (node (lf 17249018041) (lf 1130534359763107882) (lf 17249018041) (lf 17249018041))) (node (node (lf 1261025489527668744) (lf 702645109854011416) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 9076653869361651925158) (lf 7084369478396991160372) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 52232909905947) (lf 131948912394316) (lf 52232909905947) (lf 52232909905947)) (node (lf 3227927) (lf 6494019600652427411464) (lf 3227927) (lf 3227927))) (node (node (lf 53330676293661) (lf 8265105198911463276568) (lf 53330676293661) (lf 53330676293661)) (node (lf 141300197744801) (lf 1116991672091082804) (lf 141300197744801) (lf 141300197744801)) (node (lf 129757741859012) (lf 1117015861346893920) (lf 129757741859012) (lf 129757741859012)) (node (lf 3178821) (lf 7305676342096147333132) (lf 3178821) (lf 3178821)))) (node (node (node (lf 188423) (lf 1008889885857349643) (lf 882806692772347936) (lf 188423)) (node (lf 3154485291) (lf 900805695837372444) (lf 3154485291) (lf 3154485291)) (node (lf 14027399365) (lf 1080969471202000960) (lf 14027399365) (lf 14027399365)) (node (lf 132507191877809) (lf 1130500273828397082) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14161240211) (lf 1035937872303685639) (lf 7305793463174249873470) (lf 14161240211)) (node (lf 417811) (lf 900814488574951468) (lf 417811) (lf 417811)) (node (lf 14430134419) (lf 1008916274808094792) (lf 14430134419) (lf 14430134419)) (node (lf 17249018081) (lf 1130514569895690302) (lf 17249018081) (lf 17249018081))) (node (node (lf 10805780617) (lf 9150359763266782461976) (lf 10805780617) (lf 10805780617)) (node (lf 106115288703129) (lf 8855301945472603127860) (lf 106115288703129) (lf 106115288703129)) (node (lf 1826911) (lf 9150593984532266614870) (lf 1826911) (lf 1826911)) (node (lf 3277089) (lf 7453367386077380771848) (lf 3277089) (lf 3277089))) (node (node (lf 2617548835) (lf 8486529178191163850776) (lf 2617548835) (lf 2617548835)) (node (lf 6644392003) (lf 8412616117599299239990) (lf 6644392003) (lf 6644392003)) (node (lf 135805726941383) (lf 1117019159881777254) (lf 135805726941383) (lf 135805726941383)) (node (lf 3178833) (lf 7453376395475658784780) (lf 3178833) (lf 3178833)))) (node (node (node (lf 221195) (lf 1116978477548142603) (lf 936849888569327652) (lf 221195)) (node (lf 26941055082509) (lf 8412697168098940895260) (lf 26941055082509) (lf 26941055082509)) (node (lf 14631395522) (lf 981890280339488832) (lf 14631395522) (lf 14631395522)) (node (lf 2023651) (lf 1130514567882424352) (lf 2023651) (lf 2023651))) (node (node (lf 10268876933) (lf 1080981565829988363) (lf 10268876933) (lf 10268876933)) (node (lf 99517816152213) (lf 94566456328236) (lf 99517816152213) (lf 99517816152213)) (node (lf 14430134423) (lf 9150666034429723279432) (lf 14430134423) (lf 14430134423)) (node (lf 3326211) (lf 1130534363252768862) (lf 3326211) (lf 3326211))) (node (node (lf 2214830107) (lf 8486322012608304431128) (lf 2214830107) (lf 2214830107)) (node (lf 12953559213) (lf 1035926877187440692) (lf 12953559213) (lf 12953559213)) (node (lf 14967070935) (lf 8486511200076538052698) (lf 14967070935) (lf 14967070935)) (node (lf 3522861) (lf 828743704692031500) (lf 3522861) (lf 3522861))) (node (node (lf 55528894275589) (lf 774704902915325980) (lf 55528894275589) (lf 55528894275589)) (node (lf 97926681079912863791333380) (lf 8412679167994082541622) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8121098341) (lf 1130511267736879112) (lf 8121098341) (lf 8121098341)) (node (lf 3375457) (lf 7010528441314304147476) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1335429) (lf 3457393) (lf 999900282413105174) (lf 1335429)) (node (lf 56628540203047) (lf 8043600157037493141532) (lf 56628540203047) (lf 56628540203047)) (node (lf 98531217821735768226848774) (lf 8855464076158700388406) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 62129856929871) (lf 1130485979774369812) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 385035) (lf 1080962874132037643) (lf 7231979454286396899370) (lf 385035)) (node (lf 3288719403) (lf 9150666010240467468316) (lf 3288719403) (lf 3288719403)) (node (lf 7449862223) (lf 1080969472141819968) (lf 7449862223) (lf 7449862223)) (node (lf 7986667575) (lf 1130514568285077542) (lf 7986667575) (lf 7986667575))) (node (node (lf 12282159251) (lf 1117019159478976523) (lf 12282159251) (lf 12282159251)) (node (lf 101717107957911) (lf 9150611975841031946284) (lf 101717107957911) (lf 101717107957911)) (node (lf 1646745) (lf 1080987063388209228) (lf 1646745) (lf 1646745)) (node (lf 3162383) (lf 5903651732698609958920) (lf 3162383) (lf 3162383))) (node (node (lf 1564833) (lf 8855337958876459368472) (lf 1564833) (lf 1564833)) (node (lf 35738356162593) (lf 1026919678201331764) (lf 35738356162593) (lf 35738356162593)) (node (lf 7181459523) (lf 8855464099248444571744) (lf 7181459523) (lf 7181459523)) (node (lf 3440955) (lf 828750301761896460) (lf 3440955) (lf 3440955)))) (node (node (node (lf 4630814725) (lf 3416479) (lf 909828290133966874) (lf 4630814725)) (node (lf 12416508041) (lf 8855301932278463594524) (lf 12416508041) (lf 12416508041)) (node (lf 4899528713) (lf 8265042170506912530496) (lf 4899528713) (lf 4899528713)) (node (lf 1966319) (lf 138001058545686) (lf 1966319) (lf 1966319))) (node (node (lf 1543675923) (lf 981890277923356679) (lf 891820490707484740) (lf 1543675923)) (node (lf 91882494649641645491191824) (lf 8486322023603420708908) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 16107962577) (lf 8855401035659521736776) (lf 16107962577) (lf 16107962577)) (node (lf 2056429) (lf 1130514568956166192) (lf 2056429) (lf 2056429))) (node (node (lf 10268893333) (lf 8486204919017992585240) (lf 10268893333) (lf 10268893333)) (node (lf 9076653868811560468630) (lf 8412535051706494795828) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1126021967331868874) (lf 136347898544204) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3408153) (lf 855785093397463048) (lf 3408153) (lf 3408153))) (node (node (lf 10625756950164750401552) (lf 963853891597418520) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 141300197630113) (lf 8043645207327418089526) (lf 141300197630113) (lf 141300197630113)) (node (lf 129757741613220) (lf 1035953267077333092) (lf 129757741613220) (lf 129757741613220)) (node (lf 3162439) (lf 7305703363693911605260) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13745036271621) (lf 1116976278524854283) (lf 1071957877122252832) (lf 13745036271621)) (node (lf 7181033515) (lf 1035913683047907356) (lf 7181033515) (lf 7181033515)) (node (lf 936859236700815496) (lf 8265105220901695832128) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1153054011731837104) (lf 1130512368456482842) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 29139004497941) (lf 117653516156939) (lf 8191246185913173721150) (lf 29139004497941)) (node (lf 12282388643) (lf 8486403088396713525292) (lf 12282388643) (lf 12282388643)) (node (lf 1728661) (lf 8486529204579442917448) (lf 1728661) (lf 1728661)) (node (lf 17248821441) (lf 1130514570298343492) (lf 17248821441) (lf 17248821441))) (node (node (lf 1269787) (lf 8264952076524132401176) (lf 1269787) (lf 1269787)) (node (lf 12953526425) (lf 8043681235024925491252) (lf 12953526425) (lf 12953526425)) (node (lf 69825498701911) (lf 8855464093750886432854) (lf 69825498701911) (lf 69825498701911)) (node (lf 3162407) (lf 7674737322161552801800) (lf 3162407) (lf 3162407))) (node (node (lf 11476967587) (lf 1026904286380720152) (lf 11476967587) (lf 11476967587)) (node (lf 15235326147) (lf 9150485880549023481910) (lf 15235326147) (lf 15235326147)) (node (lf 1108016365720846534) (lf 1117024657439916144) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3342673) (lf 828744804740546580) (lf 3342673) (lf 3342673)))) (node (node (node (lf 42333143965709) (lf 864785690750451723) (lf 828759099599880230) (lf 42333143965709)) (node (lf 1351106279510409228) (lf 8412724189696705167388) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 42336231399437) (lf 8855446067257749012544) (lf 42336231399437) (lf 42336231399437)) (node (lf 2056403) (lf 1130494776941264932) (lf 2056403) (lf 2056403))) (node (node (lf 12147990677) (lf 1008926169741606919) (lf 12147990677) (lf 12147990677)) (node (lf 103915996881045) (lf 963864885371519020) (lf 103915996881045) (lf 103915996881045)) (node (lf 14430036119) (lf 1008923970718318668) (lf 14430036119) (lf 14430036119)) (node (lf 3482023) (lf 6051162634893771505672) (lf 3482023) (lf 3482023))) (node (node (lf 2214830101) (lf 7379562404179991855128) (lf 2214830101) (lf 2214830101)) (node (lf 12684992669) (lf 98964502839348) (lf 12684992669) (lf 12684992669)) (node (lf 53332689952801) (lf 1008926171754922074) (lf 53332689952801) (lf 53332689952801)) (node (lf 3260721) (lf 7453151215494289850380) (lf 3260721) (lf 3260721))) (node (node (lf 15369281699) (lf 8412490002516081475612) (lf 15369281699) (lf 15369281699)) (node (lf 125907571876035) (lf 963870384271835190) (lf 125907571876035) (lf 125907571876035)) (node (lf 1621357445350457416) (lf 1130525561388253192) (lf 1621357445350457416) (lf 1621357445350457416)) (node (lf 3375461) (lf 936849887495585812) (lf 3375461) (lf 3375461)))))))
set_option maxRecDepth 524288 in
private def p42861 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x47666f98057054a02cc7388e5923b204b406291e98e4a448408651e78e4e0afc8f2c6f50f01478e004841a8ed70a9435d82bb231a1de4005805700b61b9471d8e450ed644d413186051c8d478603b80791ca947768ee8e84a3bf06348bf51dd84e23aa28ebc83b0e651ba636086bf239a0a5471881ad035206940cf91d500f20aac3748e831c6e39447348e8f016e127c8eb86f1025a3a1411f8deaa3af05c40b9808d00923892374ce31239a47541558079033e06a40d686e91cde38f4761849f23a2475c6f846f180ae1bc28ebc23f1d71474602b8031016204b48c3c063014e461c38346e99c6247348e891d503b20aac03c819f034a06a40d686c10d7e0a5435d867d0cea09c437491d706420e6c119839d0576177c3bc91350dca1dac13186051c8e015c8b946e98d76026405b86e923b711cc73b51d99c7e3b3c02b849f014d475e35d8e3f00ae1ba42398ecaa3ab067c0d281a9035a3a9c72a8e3b1d6a39b4152807700ae127c05b80a70e3e1b943bc8ea9054a0c841cd839d23a719241604b0b90321d22374c2ab00f21aec24c86051616098c3b686e90e42029c05b8e4f0a7239ea8e8c01f0d821afc8e691cb852a0242744ce891bd610e47455173855601e475f8e8d1cee3bbc13880b7093e4632718c6c10d7e38c48b9919d2396473e14a91cd83ca09b28e5d19d238a3b428e4c44b0815471e2e08420a38b0ebc8dec3210735467675291c51d8a471c71891bd05063adc153807900b206b477b917d014e1c8c3768763231e0c2c8ce51c7a38a3b140cf8e7d016238040d491c7233b46741cd51c78d0219d4123833aa38b45cc7488ea503ae38c413781a51cce01dc8e391c5016e067c73e51c7a2fa06b477b51c585420164053918d0e460e74376839b0ec60c2c1105173a37a38c4137828505123adc7628079053e06b40d4819f1dee393473e917d00ae02dc05387230dda1d8c8b98ea5231a463c8e1c39d06160e6a8b9d1bd1c620a1475b807905123b1414f81ad1dee45f40d48e4d00ae067c73e80b7014e1c7c372877904de0aec1ce91730735468e8d1875ea32346348be9190a38320ec3af51bd9c3a38c48dd819f1cfa02ac03a86c10d7e46f475b829b035a06a40d28ef71c9a399c0ba91c3025a47028e1c05722fa129405382a7046a3a928e0c2431c0146fe41e8744a37b387471891bb033e39f4055807504de1aec140826d1d22009c01b81a51cce05d404287130dca1d0c0d681a908ee3bdc7268ef1018a14e40b351bb8d821afc8dcc299236f0a748dac1df04d946ce41d87bea36320f43904e319c623b428d7c751037d12960628057094938c61348eb7033e39f47188ec5075e0e6c185832306423934752805703b60a9c120824704423a44700875f006202c40968ee38dca1c1c0314e3184d23adc71882711d2209cc70e804b1cfa09147008ee302e20232771c055016e0a7c03c81ad0352069477b8e4d1cce45f409686f1818a029c252c71f0e421c8c37286e90dda1d443a28737037e059c2ac810e882702dc02c81bd0ea21d543ab86e50dda1bc438f875f0e161dfc053822300d6018c16085c1082612940198eeb1dea444c77151ad844246ae39c91a990321d928d3c10d00c6469639991a390761c1a8cfc753228b20f43964e31a28a1aec33f8675035a06a40d2819f1dee39347188ef1226a467a8d0c041223d467e775850509d62be28cec3af1da1466e0208090a3331bd43b3519783a216528cac845102320fc40851938ece029c37a8726a323068477b518f83b608828c6c2bb2317029c8c4c779230f20ec38f518587b616da718ce671cfa38c436086bb0a7227ec8c1c1952303064c02480909c6305c40b981751c6238748bfc049011945f635d849b092e45ee77591351de145e635e8675103f0d4435c46ff8dfe207a8bbc67d0cea08bc2f05175841e44ca8b9c3211da145160d681a51dee14c473347998c86197a381c7030f3107a68a2879a83cf079c0f48688a2e3087418a516fa2a245868b08840a2db047419d516b8d1a1b428a0d1410f3545a616991678d620ba48b2c82f22c720fc3c351618e0a20b4358515f85660e8a8aec2d90605456e06d82e8a2b31b5435c51578d1a1ac28aac1e30051454e38287aaa2a31a64368514f83760e928a6c7050f560e928a5c3a522930c5c3c7c7ab0f13210c3c746fd8f120e9437e87aea28f21048a2c8430f09450e16882e8961f042418b4827961e153c5774741904e19ca380c7010e814506421882ca27f1bf43c983168fc3210c3f0513d90661e2289dc023004a16aa89cc10909dd44de34c838d062944d61f08476a2670d54898c375060144be0648102a25744ac896d12d0bd617dc699512d9a7617b4698512b9a5634a42f88d24a2530af4893c75f10761de2892c3770d91052e0a58072a2471f14890c8190e71078e0f081e30d11447e0ab911d88ba01ca88dc15708b601ca88cc83b0fad164e2c986c8a22f37ec29c8dfea22b083c2df446f87b611ba889c44b22230f64215510f88a610aa886c45900e5442e2298428a2130dfc364510786f21b22882c1e504c9200641f8800a207176c87a51018d9e20b487fc843108143f634886b0a1f71a4c35850f9899e134401446218d6219ac173461f8c3e188405350f785aa0e141b650f583ca08ca879c2b904f143c625484ad1a41) (q (ReplayFast.packedGroup 6 0x3a6411c8e86a50709d41398e8704863aea93ed27d1cb64a0c0cd8e72a507068c72080b1025a4a0402a826f00c61c1c384883b107a1d7c396918f1d32038c70a827504e63a1c11a8eba81c71aec93f8e2d01c605c40b7801d011949fe35d927ea5031aec016802f1c2a38b493fc0cb031205ba93ec05500f206940d481ad033e38cc7328e4f016204b4086873910321c94053927b892e472c730527986920d545a0527785aa0e4c1b74841908621048b552758e5a20f438452739caa18147305117a22e379a938c6670c7d0b0e16182b30d821af4938925f073549c616192610d0219d4937c1a9067549b633e867524d717943215269853e0a847495267a4223a4c75785c7044d4986159844f0d821af4917925f833e0f2a917c39b045e190a161c269056648bc227819f035206940d686430c7e4784322925f047e08bc2ed924d07360e74161877d10561c2c9338e3b1bca392c14f805524c2462a933d24d00ae498c7368e7b1cea0a7c24d918aa4c7015c932829f2316498477492631bfd499602b8def1d5e498e096843f00d5498624d849723963b9292fc6bb0cfa19d471c8e931cd63a8c2f28057053e02dc89a918b092e3a7a760c49b092e3b02917d24924c2495c0cf821d04d219f433a925f015a02ec05b86431c1239e491785e49c4b38940948e36a4c3495c0cf8269249a497e150821d00b219f433a81ad0c8618fc32281a50bca4784206925f2316496c24b8eb4a4bf0a8402c86430c7e170432291292409495e159844e8dd30b4c3745241a4ae4904707525d825a018a92dc6bb1d6244d4757525990561d8a92bc27704e63a02928c755248f20ac38552458d7637ec89a8df8a47b016491e522780ee4942912c6bb09321274760ce9f226a3a724f0c057014e47b408a46fb818a4942227c44f01461bec8e58e9e889f06a405192450df606a47188ec101461afc35e867d0cea492422782450cbe17848e58e471bf619242e289e1025a067c73b46e985ce07a41b746e590861e6a227c6fb1d82028c71886c10d7e1af433e86750cbe17842278e8d24aa19242e282951d02489c912444f8cfa1afc2dc824d24921b0422786e524aa0a5432486e904e209dc92352558d76493a372c1d700b20a9491d9255044619243af86e50ef2067c15e80b71ced113e35d913524aa19242e286e91b7646ec2d880411dbe113c039525584de09c4929c2691d6149460d28e52a49f09b40138476a49b02dc0598de8a497323c8f88623193549261af834f0735491e8cd8e0e8df71bec7188ec101461afc35e86bb0cfa19d432f85e10c9217146c48dcd08c634c28ecc76d23b20af2922c19f2419490e0b88166a48309c4705414b8086052a91fcc31185a188c61246fb81461bec74b523d805e018a37dce3101463b040d4923d1d2618141c1923f1cd60ec41cd835106861afc35e867d0cea197c2f086491b9a37645d691f10bda0b4c1d28dc10f5a16e437d81f10f0e0b9a91fce3101463b040d4923d1d26181471c8057093201ec15286bf0d7a02dc053871f0dca1de432f864923160b04138839d1cfe0e6c122834f1bda04b44f3523d9c72015c24c807b054a09a4137819f1cd6480e05b9202a4773a7c2e68ee4a47320f438a518ba3160af291bc5c31d3948d635d8e531cc2173489a8e5e8e0b1c1442086d0a467012c046523180f201640ed920504c61d8441e876ca45f01042298072a3d747ac3b1522d83a20f2a915c059240948a60258090a44f096c6e6522596462ca430e86e8a44705d4910c0a7010e487e38f883b0e254876020808c82831b0490d8073028204ec0c9521b8d8201040218196a433126424e8ee48df31f2405386f90e511bd63af87670dca1bd438387c723c5485e39180a68ddb029c38f87230dca1bb438387c323c7478c033521590561f0a909c7670fe61f1a908c05900b63a72907c22324130754136520583b6088a760c1a91d81472e35d84729d8338f490492051c6247540518e95055e19f433a81ad033e3b0c73780b901623b046f8920d048a17842e291caa41b1b0435e86810cea0cec1e5839aa397010402c86c10d7e3a0c0eb82230ece1bd43e3920d004e09b48e5520d8d7611dc8878ebf1d7a482e1e984eb0841482671891d501463a541578059034a395c03b80a70e461bb43b185c5044607540ed826d1d4d481671891d501463a541578059237638441348ea7240a076c15780590e461bb43b192078b8a088a902c075033e029c0558e6ea3ab1aec24c849d1d7e44d475e4b338c0a0f4c29c846c8dd32c945998b2a814738c48ea86e9033e028a599c6291665028e36086bd01460f2c1cd832f035a3ae415580791c2609cc0568ecf1c7e127c02b9203814e1c7c37287790c920af2051c2ab00f246ec1348237064208fc1cd839d035a06a4051920322e638247028e0b23a23782901ce6f1d0637c48e88e3ca2e701e413980ad0ed5028e35d80a30932127c24e9173240344d477451d58dd246ec13491d51c6147fe39b810ca3fb127c0d08eb4a3f703140d28e54a3f3018c002810ca3cf479c05351f78e2a476641e877a8dd31ba411b86e9239a38c436086bd035a06a40d2819f07960e6c18582391c7e476475c51f5a3da029a8ecd1e123b147a68f480a6a3e720ac39b51f1993e325c3148c90a3df1afc35e865ea3db1cdc8f5c82b0e45) (ReplayFast.packedGroup 6 0x2cae24f8b2a965f11dc76b4b2b853e01e49014b23846e3b1a568c26d1d5525e60d186c10d7a2b444bc928695a31b0434086750d7e0cfc19c91cd046e0d2414a8b2f07122b422b3c9d91cb6255407186c10d7a2cac729856707860f1c1a48b229657396c36086bd239a301c5958b2f07122b441a483c296571b0435f8b2a980f396c36086bf25122cae14a82371cb12c8e35d819d034207347198e65061e30c4603855d1825279e02c918f0442482472a456793b2279c2b3819d1c9d279e72d86810cea0cfc94345679ca601644aa8e5713b2396c15180e30d761a0433a839f016e23246388c9b250e463419f8567035639924ecc95501c6113c0d28e5713b2394c02c82a113ce0e6c321830b033e170431f8e4f044e191405b912893cf255407181a51cae2764227839d13cd2b063b1822093cf394c15080590d76067c0d68e4f24da399405b91351cc201ec24b918c93b30b0c36086bf239a498411b829492ab038c56081a501c62b044aa839b075e39624aac0e3191e2b0433a86bd12aa0b141d782cb04d22cac72a89d9045e1ae459185f11659276672982a724621704311863b233925560718ac1033e393c340867d0cea1afc0d48e331bb60cec9248241048e0d446f385b9025a27644aa89e9058e17dc4f34ddb835a39940d48e33033e393c11a823d245e47347288de71c6239548f0849f05564742647cac10d0219f433a86bf165e0b1c1628ddb073606a4941928d06752b06340867d0cea1afc93e8e5b15820b1c1629287191e0e246ed9283066e4a3611a822f0b7237442f58dc4a50719f435f824106a216e49498ddc991f49f472d8ac1058a4a1c16386810cea4a0c1178c8f066d4a0e31d924b1ccd2b0693e8e5b0d0219f433a86bf165e0e241c98ad115820b2c1a48b2b066e08d411785b9164617ac58d527d8d0219d40d1927d04760cfc9419287058a4a26597839315814a1e94383850726326a943cc3107122f1a941c67d24fa090435f85b903461a0433a823b067e323c9418ac1183a0b1c61685f90bee2f6c28e8c2ea5070acc16a928506dd323e33e82410d7e16e4941823b0cea2b4464382c7192e17ac8b28c8ea50b0e8c8a9d1530f354a0e162836105962cac58d85f7165949f60d186810cea0ce493e82c5165e4a0c560527d8d0219d419c927d178e326c941c3931d8d49f6340867506723b1c93cc389070a30c28b2c63f0bc125e60cd83c686cf459417340e386ce06940718e5892cb1a5c2af86d085af190c22740e386ce09bc13480e305ae1e6c42187850d7649240cf81a9034a06b47278e331caa47847328257250a379c09689eb12f2270c1a1856712ca47445a0436781c60d9c16b879b10861eac93c8ebb24fa090474383a3253149f61b38ec6a4f3038c1b38e5b0346390413782691d56095c16b879b10861e1413882731c2a49fc71680bf24fa2d0616982e681c70d9c16b879b10861e1413782d5168206941348eab04ae038c74c92759d8e08dc11d8e8704e23aea071c1a504de09a475580790346390476380e304e23aec1238df5034e066c76d8e7323a248f624b9133a3963b5a5d8ced709323b72071cec704de3a1c1738245048237d475d80e31c2a09cc7558b5583be09aa071c0b32502068c720927f1c5a02fc095923d24ea038a5a0c2d506160d9c16b879b10861e141378e5b04d20e6c72a81a9033e38cc7278e5924920d541d792851cae379c138812d05ce25921b3c26f06ce2d0416a8393070a326c914838304de1a049449133176209a433e86bf250e3a025a0c36705ae1e6c421878504de2d0493c838916aa09a4754527986ce0e0c94181a325292d5633e86bf24f20d241a18b5505ce07c42dc928ea4f319f435f8bc724f20b9c0f8928c96830d9c1c186810cea2d0216bc6810cea0b5c1c1836706e60b545a0c2d3252a068c941838916824a4411b9279067e2f1a5a0c6810cea4a5c93c913306722d0294bc6c10d022d545e3834306014a56137922984d239521b3c26f06ce4a549148389252e394472c92998cfa1afc2dc928f178e30740fa9278a51f0d241a18b5503ea321a914c67d0d7e30c49148e5125320d0c94752998d821a0433e86bf06024a3a914ce5904de48a294ac36704de0e4c1c28c9b252a4a5e72c92298482395c13992291c0d4a56340867d0d7e3944899928f97624a1e0fa85b91b890d9e1b383830d8219f435e86bf250e0e4c1c28c9b25124a3c1b08ddd03360f1c1658ddb0b724a4e2fb8dc4a51f1b0435e928ea5131b0435e928f03e20d841aa8ddd17620b9c3c687b5107243ea943c1a306ce0e0c340867525060e2494381f1252208dc19f8bc724f20d8461782e70d1a4a22948c1a30d821a0433a86bd25214a1e0d186c10d0219d435e928725230ce45e3928f83360f12943c681250e0d0c8998bc6a50f068c941867d0d7e4a1c5a08bc706c230bc346928b251b07d42dc8c1ca5170b9c944c78d0f6a20e435852878d0219f433a86bf067e0d241a8822f193216e464785ed190d4a0e340867d0cea1afc6188339067e0d4411b822f1bba16e46e885ed1b890b5e1b7837105ae0b54169825724fb49f494181a51bce3964942c247048a395c1388e50a50709bc72d8df5034639049418e15243a49fc0c28e2d1ce604a40d18e4124fe38b402b810d0e661ce441d88190e561d94071918f0076))) (q (ReplayFast.packedGroup 6 0x69c02e81dd046608d48e58ecb00f61814968863f0bb6191496b8e7325563aec058825924c54b5e02a82a91ce24b4e05880a6a56f473435e86bf0c8a197c2ed8eaf1d7a39d476a82a901663a2e1cf82c09d130c2c3d380550d764adc9698e8903ba08dc1198ecb0b8244d423b8ec9079a10fc20d4e8980aa017435d8e8d226a11dc74583cd07b613ac7448418a5ab473475482371d014b4e3d38055034a0c2c95b91c7239a1aec96a8eb124b64b4c23b51c78d763b5c89a84771daa009c1e684eb238e08ca96ac079256e1e9c0cd80550d760aa48e88e77226a11dc73a92d3879a13ac21f8418a56f47343d3815f01c6066c0d2807b256e18147558e6d05623aa411b92c7a3a23a0295bc30b0f4e015495b92c70b82482c96885db1d1608dc76452d19d2208dc76852c78466190c0ee8e90a56f01ec8e687a703360694963864300f6473402a85c12416176c76a8e75256e3aba963cedd1cfa3adc95bc2a923a11e9e70f815f01c6066c0d381a50346015471c8e351c82392c8e680b1256238ec03c82a9014e1c7c391883b10561c1c3e187a706164adc723860523c6393295bc0550d7644d423b8e45004e0f341ed82331c86170495ac43908351e9e0d181a71c964ac40d28e411c3e38e48e68e3b0552066c71a80b100aa01e4053872510321e9c391882b0f861c7c41d870723c639343658397073e38fc11d8e3ca3c7015432185db0b82391421f91e2a50715fc25a4e1f8336069c0d281a300aa387c9418e351c82392c05882ad25624adc95a80a70e4620ac3b19209a31e08849048e3aa56f068c0d292831c820ab40cd8e350162387c3408675043a0cfc0af80e300aa1b0435e83c71c7a0e7c45292b6a507066c02e92c725064afe058924d1cdd4a0e70f819b034e068c02a92bf055a469c917812d1c4639ec93f8e0900ea4b3c3b387f325054b3e8c782212597482473651a780aa47e43f987670442005400391a6a58f387c0cd81a700aa4afc15692cb258e39ec09691f90fe61d9c8c78221259b482475a51f980aa1c3c39d91f8a5974afc1568e1f0336015405880a91c1249fc9508e231cda04ac05f918f23560432963d2bf055a387c02a92c710321c943b28221044e00442e080a70c864b2624f917ca58f4afc1568e1f034606943408675043a0cfc0af80e30336015496392c1259222e496582c70c7e30d473e861b0c3e47ae8f58226a59709a4563825b1cd94b2670f81a3034a1a0433a821d067e066c0d3867d0d7a1b2c2b2855d1cfa190c31f86570bca39e42ca844717ea10945ea52c78eae1ce495f8e1f034606943408675043a0cfc0cd86bb181a4b143658bbf255a0b2c31f8e7ca57f387c0d181a50d0219d410e833f0336069c02a86bb250239cc76d80b1025a018c383870b0e1a20ec41588190e661d54960810d0226303405e855f257d4b1635d838918194b0e73b91351ce94b063ab873900aa1aec096810d022602f42ac92bf82de4af60b881bea573029c1cb872510321e9a957ce6d050239a2956c0550d7604b408681bd017a4ab270fd2af02be038c0cd81a50346015436086bd1c6a390405882ad1c3e0f1c954839f256e0e4c46752b78346066c71a81a51c820e7c0d38e4b25624634137826904b638ea70fc1a3034e392c95881a51c820ab40cd8e350162057c07180550d764ad4053871f10761c4c95b8e05005a4ae49178e1f019605bc0b88087010a09bc23982691c8e38ec23e8605257739246478e4ca573068c95b8e05005a069c72592b1034a3904156819b1c6a02c402a92b5230d3b8e771871ea56f068c0d38e4b2562069472082ad033638d40588055256a029c38f883b0e0e49fc70f802f025e018a95ac07900ea38ec959d2a11c094ac635d84970936391c89a8e44a55f066c0d280550d760c3c9408e73016204b403187070e1220ec41e871f0e661c54955809f05420a9c75d8eab04d24a84136826f1c2a008c04292ad82e205ba955c1a5033639cc09680b1034e3b6c02a86bb255638b405f810f09d63b5489a8ed700f6125c05352ab834a066c73980b1034e3b6c02a927f1c2a01d491e80a6a5533aec1878e3ca54f47cc3a351b18036029c8d886e6a36b3a0c8da8ea686470c8c61852a5a54a399a140c1df05014a961b48eb68f7720ac3dd52a38e52107c3e4c7a90f914a861418268a43f487c053529f8e42029a88cc0a7096a446438f529d8162066c735529b818202fc72981a31c714a6675383691d754a5e89483a89c2705c40ba914d1c250a06140826aa45f04ac9175295984e0e4c6ea5293816202a47378e69229a3822948d2470e2d4a3e062810ca51b066c0cc528987120e8a941c727014e125c8e58e76a4fb21143cec83f0f39498602a80b1037a0434918d1f30ea91dbe40c876ea45f04bc71a52038fbe1ea438e519d8fe61c6a8a6c289246544a641887ae9bb710e472e4c9b8fe61bca09ec8190e4904e636086bd027a04e41e24c8f8cae18fa618c3af07351e6e8a6879a906320cc4184b2b8e4e029a4ecce5b034639024bcc7e70ffa212a4aac12905d1159e16982e881c71aec071895513b2159c0d189791d76390402b819b1ce602dc0d38edb16563aac13691cd004e3a6423b82a11dae01ec24b918b0c8a18fc603c6491db92cae05b8079053e2cac76e863f0c8619142e0918b2462126c74c85db1da9) (q (ReplayFast.packedGroup 6 0x4b405892811ca63a649568e0d25a64bb60b881731c4e45fc97692ef86d23a4a976c26f00aa4a841428e951cfe0a8c01882bb00c64bae923877ca5a74ab470682591ca60e5409680b1037a1d5c1c8836910323a4c3bf8269254209bc15d8e94a55b09647298077072a04b40588175037a1d5c1b488191d261c64134826f005a0212940c1b104b204b405880550d821af41878e5b1d8e2b4403b80c5250205c40ca92ad037a0f1c3aa8757254220ac40c8eab0dd61c2c39b8725054e043c05384e525a6019400d843308220f342148ed4a5a700c41208e86a5030c3c9694395873a0e54185839b25020c3c95692d2a5d3096472d80c500ee04b405880550d760194383883b0dc61ccc00d810f079a139423b8ed707a20f4c7698ed525cf113421452d3a57e096472d80c5036204140d7812d0162015435d92e500ca1c1c41d8733021e13942bc857b25a54b96015802d011e3852969c2591cb602c402a80650e1620ac3aa92df037d2b460ea81db15a14afe0d8810504b206bc21992d3257e3b62969c43d25a613e476a52bf84b2396c06281b1020a06bc09680b100aa4afc087873310761d4496f92e3837e4b862bd84baa5bf05cc0ba8e2d0f4e385295fc6bb09ca16142bc52ad84b20c2c1cd830f1cb603140d88105035e04b405880550d7605c495f81bf0eaa20ac3858737255a043c272857925a64b662c28ed8a5a710cc21e84431daa3b4c960c3d908514afe0d8825906160e6c1878e5b018a04140d7812d00aa1aec2bd857909ca043c399883b0e0e4ab421984f91daa10f425d8ed8a55b04b405892ab80aa01aa94ec1bf253713942bd8578a5030e741ca830b07360e1474c51f982a6064a3d3c049011d0e5609680b1020a096402a8395083a394c03b928f0e661ce441d88190e0e1c943d380a723f239fc8ffc03100c547e6058805500c600ac0168e0d229a023474a828524d1387e01691fe8f4f1aec340867d0cea48947608ea51d46190c0d6833f1d324b1493c84651d3e44d42f2441d825a02c412c91d1083a395c70f8e5105021e9c72a4e1f825a02c412c805503ae469c8fc82af0fe6399c3b39280883b474420e812d01620154947873310761c1c70f8e11005a018a8e8c12d01620a848d34e1f80aa04b4947873910321d94399883b0e0e02c470f91a700c60abc003803123a24a06112922f8b82190a8ffc1750109474675b82811d21387e09680b10f4f0a9c8d34395872a1b040d88259032a107602a812d083a4a3c399883b0e0e1ce440c8765025a02c402a91a700c60a8415382af000e00c48da8225254217043218eb6883b04b40588259234e0a841538e57254239521cac25902e204b4058810500aa1aec7298077018a4a3c39c8737103220ac392874702ce0e542398e9e872b01dc34086750a723a8c0d6833f1d3249e41c38465014d096635d86810cea068c0d281a70336387c3d38259072a0cfc94e8e991d4639ac96992d91d2609a4136826f0046009c0b7847702e23a7c03d841d073e4b1474a92c12542206470687190109107609692d3253a06f4930875725362064713871924fe021470643958d76473420e8ee31dca0e52771c07900f6388e8e58eb0872b10748e682590f4e066c0d381a5034601547118eab1cda02c40968395014e1c8c771882b000a47fa1cad1cd1cda19d435e867f05620a8c75b8ea70c8618fc32b85db0b2a3acc2828eaf0afe13ac1ca8d589dc71e9c0cd91cd1cda04b40588ee29c471e9c0cd81a50346015435d91d1250248bc0968e711ce6498c71182a9005a032c053816f0e3e05c441d8713010a09cc9555281a3a209643d381a500aa4ab40029281021a0aa48fa51d183360174058924d23a239ba956c19b00ba4ab495f81a5255a4b6c96ec055230d4b6e154829f1d754ab60af80e300aa4744771825f014d3b8e02a8ee2a4c7382493f8e22a3a3057c071819b016202d473c91cb24c639da20ed1cd04b21e9c0cd81a7034a015476d8e7b1d6a02c403c82a9083a029c38f8723107620ac3a88737255a0e7c767823b1d8510760d3871523963bba12cc7a71c3e066c0d381a500aa1aec18582591d463b6c73d91cd016204b475a8ecf00f20aa411b8e8f006207648e880630e0e20ec3df86e30e2a3bbc89a84771dd2009c1e683db0466006c77085c1021610e420e4715892a12647748ef70717176c32142598f4e387c0cd81a500aa1aec12c929d1d3239ac0968ec125a64b64749826904da09bc011802702de11dc0b88e9f00f60e2c41e8715010a38349508e95073e0a8c8c6438b8e421d4c053838b03794b6670f92d31d821e9c0cd8e6b025a069474c929d00aa01e41549186a5a700b40178e0d24fe389a92ec055006611140324ec18d763b0212cc6bb04b23b9624b849f093645f432185db1d1311cc77242598f4e066c0d280551d121efc41d870704b200c4969925d1ce54b4e12c80311d121efc41d8707239a1e9c0cd805525a639b492ec0b124b94b5e1588eb6a5a73a243e1882b0e46066c02a805d00f20aa496b80a701624934955c23b1cdd498e3028c8f1cf9096674487c310561c8c0cd81a500aa096411b92d51d0e39a403c82a925a5096674487c310561c8c8e6819b034a3aa412c807925ae3a1a12cc1a50f4e47347548e890f8a206439c87c310561c8c3df883b0e0e0c2c0af80e30336) (ReplayFast.packedGroup 6 0x384a74dc63f0c861aec33e86750bca44d476b853918e20b1c1348acd04b63aaa3a5c2591cb601dc568810500aa1aec157849f1c5e4aa42e282230ece1fcc39387c7014e1d2c0548ed71c2a14e49508c710c0a3aaa717c2af00aa02cc053871f0e4620ec41587790ec60b0411186450c3617049254e2784b2396c03b8ad100aa071c1dd92a901660a847098edd093e463413782691d5645cc1388e1524663a1a709c2a10c8618fc2e0864504462b0689382c087af0bf41d08733061a0e5412c819f1c9e384c1eb82a1054e0abc7378e6d1cfa09a4164863e87af015473883af1cde02cc1eb8e7d0c8618fc2e0864505821df4415876304464814965455b84da39b21ebc619089d0c3617e82590ab60e841868e5b033e393a1d0c1a1035a39ca186c10505fa156c399839d072a1a0433a8e13067e39cc70d830d05420a9c1578ac125510c46215843300cd0c367398e1b06220c3456880c500aa0f5c11187670fe61f1c3a58ed7092e14e41d0474b8d7644d423b8ed5079a13ac24d842087af170432185c51db90f5607f84e2874301dc02a87270de61d2c0538167016605c497283a100361eb41ea83d7104b20fc41286729c372b44062807700aa1aec70d82210ece1fcc393873b022a13ac76a91351dae125c29c80a7181a02d42af8ed90b1e300270dc2a1054e0abc75d8ac19d562b0476e4e13872a0bf40cf839b0616017c15082a7055e39bc7368e7d158309a4163863e80bf01540628ac11cee14e424b807700ba4b3c3b387f30e4e1bcc39d874b014e4a3c08a8167249a02d402f84e509d605c473c8e75252611440eb8429079a006a560c6bb226a11dc73a802709d609b408a8e6d0e720a9c8d4918e8e673b6c0cf8e7a8ab70e5417e810504b2015436086810cea1afc1c182ad061e0cfc96292790ab6158c03b8625035e2b0476180b3234e04ac717873306d2058c75a8a2d04da09a40c681df05391cce35d8733044e1d9c3f98727014e11943168eef1dee44d49364ac1861e1bea399c5c10c52190c77b46fb80ee0ab402a836902c63ad41368269254207541378e1b044202a40168085233a1d9a312c30f055a0684062807700aa1aec37d8e750c4a39e42c2857909ca045439c88190eca4b3a312c1a100aa02d424786248df7068403b80550d7644d427c8e770af211942c28e79016a1896053872310561d8c96745639cca0684727455ba4f20c3c96282ad0706041412c8557035e156c1c4825900aa22e437d84eb0ac6397c31280a70e4620ac3b189e68df722e42ab810504b2015435d86750cfe2ffc28291351cc2125c31280a713c21c8c00a882b1581189635d913504b202cc05480b51cae381c73192a10b1e114493984c10cae399a2adc383020a09642ab81af258a1aec33a867f00ee031429c838902c628b40e281c912fa30642ac855b17fe278428280b500c244d45f084511dd90e5617e810504b21aec34086751ca639ac0cf81a1067e3a647518395083a14e474f8477004e09b4977441d870a4b121cac2fd1cd606847518ec1020a067c74c86810cea0cfc12c8e5300ee015435d83951d4a18fc322841d1d2609b4134802704de11dc74f8539094a0b2474a80b30546479a252c6bb177e0e4c63b441d85fa39ac0cf8e9904b20da4729439585fa39ac0cf8e9904b2394c97782fd1cd60684751819f1d321b2c1588ec104b2394c03b80550d7609b4134802704de11dc74f853918ee3a5c1dd8e950166463217ec39523a20bf420e84a5061630c474b44a5883a0e548e882fd035a3a8c76086fb244e0964729812d0162015494792610e661ce40ba883b103238343a887252542070c0538e930afe0aac7508c8f1d4910768e881ad072a0bf475186fb025a02c40d8810500aa4834209806324ba00bc74d84e11c4d104e383870b107620ac3998755021e384c0e142fd835a04b40588055094a48a417e87550eae20ac40c870b0e6e1d8c392877f00c604b402a8005021e139409680b100aa01ac2198413236a3b0c153920509d617042178ebc882700b40038003005602c402a82a125020b04053822302e21914312863f08250bf6252812d016201540de817105fa1ccc39c883b10321c1c3bc87250eca018c0158003000e00b420e928185420aec16080a7044609bc3228625011a18fc70e441d811e384217ec0b1025a06f40b881c324521af420e830b07361b040d884a5079606b412c805505fa03140ba810f1c26386c7478e218096023a17ece511cca384c08780bd017e388402782fd02a6040a914c6bd083a0c2c1cd86c1036212941e5812d0162096402a91ff0e0e1c2c41d882b0e661d543be81c3037a4a0472b82a1057609bc1389228a50305c40d680c502e605d40878e131d86386c71782a1057609bc8bf4e138d7615642af92491391129620e830b035a04b4058825900aa30c472c8ecf00ee03142528e850062075c8ff87070e1620ec41586e30e661d5400d810f03860f3427284eb0afe3b2476684510851129612c8e5900ee04b405880550502384c75484a5054e029c24b91cb1d9547fe02a91fea3a30e5409680b104b2015494092ad23a24b4c72d8ebb018a4a3c930873302e205d441d92bf1c2a1c1c032914d00623a1a969d281255a04b405882ad234d4ab69408259072a04b40588e531d320314956926125da3832940c259072a)))) (q (q (ReplayFast.packedGroup 6 0x4ad4770431184b2399403b80550d7609b401381d503be11dc7478eef0062126431580a70b82173438f8ee910760c42186c61f07ae06740d480550d821aec35e849f0e960f1c1868e0900ee029c391882b0f861bec70f8e6b1d323a7c74a86cb1c4d387e70f86bd0d8206a40ce83c70d7607540eb8ad104da46d43658e6d1d62389e1cf853918ed387e24f805500ee029c39288190fe21c8c41587630e3e20ec3bc86bd0d8206a40ce83c70c5608842e6830b1c5e1b2c70f8e271cee14e420e4e2f8b82127c76b8ed51d563aec29c826d04d2009c1378431057a1394311856e9c3f1b2c713839f1c3e1072713c077093e1aec63b8e2f1c3f14e475f4e098d7a1b041eb81a9033a0f1c24f82591ca6396c7278e571caa1b2c1cf826d119e0754717430d8d7a1b041eb81a9033a1d2c1e3849f04b201e41868e531cb6393c72b81db073e38ba3a5c49f0c3e096402a86bb0e96038c7298e0923c2395493980a70c0a44d423b8723246a397c1e683db105639743e192b49c13096402a826d2542009c0ea8e0700ea00b4053862b0e3e17042e6883b1cbe0c4638383108e97127c30f83d7033a06a402a8077014e1c7c3918725107620ac40c87070f861d8c3f8830d0df61d2c7358e731cee39b495786cb0a7209b48ff856f00464b3c09384e5061604923a5c49f0c3e015403b80a70e4620ac3e1830d0df61c9440c87f10e3e20ec383871307ae06a43a58e270d96382429c8eb104d24a841378e1f1c31389e03b8eab04d24a841378e1f1c29382630f83d7033a19f433a856f0ada13942bf8e091d5e3acc2288e0b8bc210ba704c2590d821aec9508281032a29f40da817523fe382a3a5c49f0c3e015403b80a70e4620ac3e1830d0df61c9440c87f107ae06a433e8675081a17a43a58e991d3e279e36585390afa15b23a5c49f00aa01dc053872310561d8c2e6920f0e371aec7558eb10d9614e46c646fb80aa1aec2308477004e0f341ed826d1d5a3a4c37d925a861b127c30f805500ee029c390883d0f9e1d141eb819d03521aec239830c8df7173495a430d80ee127c31283691dae14e4302830c8c4b0da4739461f87ae06740d48259016202cc0548e4f1ce6382473743d785fa017c12c80551c6638e4725807707ae4ac430f8e3b0c4a393415785c50c5602cc05492b31c79189602f82591c660bf4725861f1c7638e413492b107ae01dc02a86430c7e1704312862b05420b1c71e462ba326088a30fc05f05fa392c9588e3907ae0964719807700aa0a9c30f8e4d0c8618fc2e082230ece1fcc39380a70c4b02cc05a8e3d0cae392230fc05f1c720a9c17e8e4b25620964719807700aa1aec8e58e470a7218146c986cb1c82067c71a80b1014e1c8441e87450f9e0c36236801702ee059a17ec05f035638e41eb82591c6601dc0d68e41055a068471a80b10d0219d419f80550d7619f417e839f24f2107471e830d1c9a190c31f85c10cae088c2f28e490ece44d43f98e470e4e1234053430d87ae09647198077055a02c402a830d0ece1fcc39380a708ca472c723430d855a481a17ec05f035638e41eb82591c6601dc0d68e41055a068471a80b10d0219d419f80550d760bf411185c10c3e190c71e8e4d0b9a391489a8e470932029c38f883b0e260c3230fc3d704b238cc03b8e350162390402a86c10d7a0acc1e392871c2639343158e2e87af07540ed826d1c750bf602a805f035606b472082591c6638e40d08e3501620bf403b82ad0d0219d419f86c10d7a1d9c3af87f310761c9c3bc83d725520f1c16092870c8a187c31f8e4c87af06ac02f82591c6606b472087670fe61c6c186c30d072b0da471d430d84b206ac7198077034238d40588269254209bc70f8e0485fb01dc15686bb24121d9c3af87f310761c9c3bc80a706d238ec1368269004e09bc23b82bb1c8e38f424c848d2575017e3408675020a0bf41ca830d07ae0e0c187833f13ce017c3a580a90df606843128e099c124a843d2c3691cd91bee1878383020a09640d786fb018a0c3c156805506d20e5c11382210b8207540eb864304da46d47408eb71c1e1b2c8a681c717990e5e35d87670ec61fcc415873b0f4a04541cb855f0aca12940e68c008e970c3c4f380c500ee0ab41c1810504b2015471381af0df61d2c0eb82210ece1d8c3f9882b0e4e1cec3d280a7022a15a41cb4e27861e0ab44f380c500aa1aec0d08625259e1d9c3f9870f0e76045427283690af24abc2c280311cf2111c0334bc78d76126424e92c28df70e0c12c81af1d9e3b0c1dd86fb0949017e17e8395061a0f5c18781050d0219d41c1833f13ce0ab402a82b301662b0402f86251c4e3bda312c30f13ce0e0c36086bd03420f1c2528625178d389e03b82ad1c4e3a6e1b48eb49c4f1aec1368269004e09bc23b918d09323bba02fc055055a0c3c0598ac113ce01dc12c805f1c4e1b2c24f92b89c4f46449528e1b84de09a2560c6430c7e17043228ac1044d279e15682590ac6279c3b3875f0ec61fcc41d882b0e4e1c3c3bc87a5072e1b2c733863f0c8a386c72b80b30581386e31f825900aa195c73180b50922111c053800300cd1d2e1b491b50e960eec2528bcd02c6157450c81c917811d2e75482811d090f5e12c83d71cb60bf4739839515a204143408675067e0e84399830d00aa386c7638e270e963b7474d92a90166) (q (ReplayFast.packedGroup 6 0x1d2e35d849b092a11cc777406b8df20a8c2b1805f0c86176c2e0806b04b247348f086bb1cea10fc376849523b51bb602a86ec8df3158c02f86430bb617040358259239a478402a83a10df239b47398e751cf60a7c0d4843f093638d405384eb25451be603583a10ac6017c32185db0b8209648e691e100aa06740cf8e4107ae3b5476d843f09d6126c37c841e8ac701ac12c805f239a478402a80a307ae1e042b1805f239a028c1eb806b04b22c8c3a5876b0f4a393a3a5c4990e951dae12c805f239a06743b58e3b06d238ca3b5c25900be47348f080a307ae015405385630e3e20ec3bc8707033a01ac59186c10d7e1dac75492d5046e00c414a82bb00c6490409591df1c511dae12c805f239a47841b480e304b61daa591c25900be47348f080551cfa3adc0d08ef722fa029c38f883b0ef24b4413882ba8ac7017c8e680a307ae01ac12c805516464a9402a825900be01ac05191cd07ae2c8c8f086bb193e389c302874b014e1c8c41587c306d2393c2b18e61033a44d423b8e331cbe0f341ed84eb1bb6106237dc0550d763bbc89a84771dd20f341ed86fa8e971aec5e3849f0e95389e8f08e6d1caa47f40ce81a1014e38ec75a87210e461c94062883d105620643a287370fe2385c92d84eb070a045270bc6cb018a14e40b385510ad9327e8f086bb01c649e418583691cda47f40ce81a11c763ad406289e10d9613ac6c9853924b51d2e24e81a10e95301e89a8eee964747348f08781874239cc72d8edd1d563b6c0ce923d1c82029c0628721107a1d143e787590c0a14e40b3846b8aa611aa3acd23d014e1c8c41587c30d763b5c8e3913506163b5427589e08e17017c8e68eab04b2478402a86bb0062076400d8263079a1814597406b80d6017c31f80a30e1618fc603863f04b2017c8e6864925491c2e35e86c10362017c035863f01460f1c8e682590d761c2c3ac8c9f18e6325c12d8eb71caa3aac365816502c60e4c75a81ab1c7604b49304759a39a0e7c93a8eaa8e17017c8e6806b0c7e028c1eb86bd0d8206c41e3825900aa1c2c8f091e7193e325c31692a51db91c2e1cf8edd0e161264899470b84b2017c8e691e100aa462a035c6bd0d7e01ac32f4413a4323bac24a8ef085fb3b6c0d58e4080d70bf412c805f239a478402a86430bb6104c1378759053e09c413987810e1606b403591cb0e0e3bbc41d871513b31c7c053478180be1e040d58e8f046e3b3a385c4130eb209cc137805f0c86176c0358759053e017c3218645036209648e691e100aa1c1c385883b10561c7c3be80a7256e3a2c24a91328f0304b471b82371c7d01ae02a806b00c610fc01580911c2d1d6602f86430bb60bf432291cd00ba3ad40d681ab07ae3aac71d8e8b25d64992209c05f0c86176c17e864504b247348f080552396104c75a8eaf1d6206b424a83d72315104e02f91cd2396190c2ed82fd0c8a09648f08055053e1e040d684130eb20e7c72f8e61092a479a3c0c05f0c86176c12c91cd23c201547748eef092a462a3acc29f05fa19141b4841380be190c2ed80551db63b540d5843f1c820af4096878100d61fcc38742fd80be1aec77286450d7a1afc32f825900be47348f0805505fa0f5c053830d0e3e20ec3bc8e8b16450f5e96d82a31d550c36053918b0e3e20ec3bc8e8b1d5609c474342fd80be190c2ed8259239a478402a82fd237a0e74186829f13b2029a186c05f237a0e740d491cd00aa017471d91fb025a104c93242fd80be06a40d891cd0d821af41e5839b06160bf414f8ea885fb096402f91cd23c20154053871f0e4620ec41587070f861cdc8f1812d251e396202fc25900aa0bf41eb81a9033a0c3431f86450eb2017c7298e6b1d323a8c76080770162029c38f883b0ef2389c7458e949c4f0f5c0ce805f1cd602c412c8e5300ee1d6402a82fd1d463b04053871f10761f5c186863f0c8a195c7508e098afe111c25a405f8eb20c3432185c107ae067417e825900aa017c7048e651cf601dc0588e2f1d023b0c1cf8e1303aa076c7134e818c7e190c35d867d0cea195c2f28ef3226a12347774e2f814e1c8c41587630c5648149664e2784da3ad2704c759061a190c2e083d7033a096402a86bb1c12393c058927b1c3e09b401381d508ee18ac03d8e609c3f478472a81db0c5538263ac830d0c86170431f83d7033a015435d80771c12156c70f862b092e126c9614e1f816602d473786571cf1156e0ea81db0ab5382603b805f0eb20c3432185c10c7e015435d867d0cea02c42f2840d226a38240ea8015000e076c136925b092e14e4053871f0e421c8c392883b107a20ac40c87070e8a1d8c3f8806302ce089c1c981b50ad93826322862b0446124424b875f1dda20ec32b87791d163afa568c0a7073e27668c482c080bf1d6418686430b820f5c0ce81a905fa017c02a89d91ce62b4476d8077016248f43154759861a18fc1eb81a90eb20ab415082a71d56187c75d4759861a18fc1eb81a91d320aa41518e931d2a187e1638268861b0f5c0d4830d06230c4415782b11d310c4675282ad1db90c3630f83d703520bf412c8055061a3a947338edd1dee45f403b80a70e3e20ec383875906223adc136826903aa077c1378e91006218ac03385ef03f10c4612c83691ccd0c3630f83d703520bf412c830d1d463b6c73283111d351d2e9008eee8df7) (ReplayFast.packedGroup 6 0x6b42ab86bb02ca0da417e8e728f871c8c41587370e3e20ec3a881ad00be473475587c31cd92cce7578b2386d23b523c0c82b0dd51db692d84991d6d1d6612c805f239a478402a80a70e4620ac39b871f10761d44051806b1d56496c7368e3b1d6e2c8c8a692c68e73028c035825900be47348f0805502c21c5439c81af0e9638c415580a70e3e1c8c41d882b0ea21cdc0b187591c961db473d475982c6017c8e680a302c2096439c81af0e9638c4155806b0e2a478435d85390f0244d473b87591c8d1e06051825900be47348f08e751c8a1d6609686f08e9701ac02f8259035e4714051838b1d911ce602f80a3239a05840d4836907411c5635d873925923ba438a8c068e7318fc1c586571dd2124477347338d7645ea37dc0a300d6017c31f838b0c8a195c7748e751c123b9a1d0c6bb1daa3b6c89a85391dad058692d85391d69028e12c805f239a478402a80a30df605847338e551c4e0aac053416187420582385c6051dad1be60628e3a87431d643c080a3081a017c8e686bb0cea19fc0d8819f03421ccc7558edd0e16390428284eb1dae181429c8d4682c305843ac87810df6028c12c805f239a478402a83a10df2029c3a5840d0d7619d433f8505035e385471846f98eb21e04035825900be47348f08721107a1d140b380c50df239021d0c1610eb21e0437d80a304b2017c8e691e100aa05941d080a70e721d2e0d68eab05563b7239cc05f239a096402a86bb035e38c41558e6d1c763ad4275853913ce3ac439c847710320f341ed87c5083210e475643a18f021aec38f8723107620ac3a887370e96155c0d683a105fb0bf4096929d13cd1d2e391882b0e6e1c7c41d87510eb201ac02f825900aa06bc8e28e710e961db609681bd23864a3a3a5c7590d76392c29c8e4708ee1d2c1ed8e428eb31e0437d80a304b2017c8e691e100aa04140d482fd1d563b7415580a70e4220f43e7870b16663b5a385c25900be47348f086fb00aa1e040518edd1d560aac05386bb08ee1d2c1ed8ed282c31e04051840d04b2017c8e691e100aa1aec33a867f02c6058438581b1033a067c0d087331c8214147558edd09d60aac6a386050eb11c2e38581ad01461c2c71881a9081a017c8e686bb0cea19fc282876d1c2b0aac71d8eb509d6351c3178d4c8edb1c2c0d4806b00be471437d8259239a478402a80a70e4620ac39b8e711c7e279c2758ece8e1705c43c086fb014601ac12c805f239a478402a8eab1dba39cc155817302ea029c7168e150e4245348bf883d1d0e09bc373876d0e1538be053871f10761c1c0334e278146096435d8c9f08ee1d2c1ed8e5c9bb739b40b98e2893cf0154096810e8f03096402f91cd23c21bec02a80a30ed6029c39288190fe21c8c41587370e3e20ec3a891cb193e376c75b8eb10f0239b459189e700be47340b881730f4e38a26edc0a323960da464fc05f239a09645e3c0e324e6399a597c60508d9279e3e189e71d691f0e12c805f239a395402a87c29647017c8e68e6d04b2395402a86c11c1e06540ba87a51d6a1f0e0d58e3b025a4a3c3dfc38503791e9635d86cb0a7229f23c0c19d034238ec75a84eb0d9614e42b7476b85524b5a3a5c71f10761c1c02a80330872019a37dc0a3081a0eee8e58412814701ac35d863f0cae028c24a848f08e63bb2051c0a30c86170412c805f239a015435d843f0e960eec37d841f083613ac1e683d308ee391c0ce8e768df747843e187c5105620643918739014e0aa47368e55033a38ec06284eb072204521ddc05500be473412c91e10c861704051843f077601ac31f86570c8a1dac0d08eb50df63bca3b5c74b00aa017c8e6825923c2190c2e080a3087e0eec035863f0cae19147368e790df70aa425a80a70af61ca43e486fa8e97015402f91cd04b2478432185c1014610fc1dd863f0c8a1aec3b5874b096a15ec37d87c30f8a20ac40c87230e72029c1548e551d6a06ac2bc8e3b09ca04b4062810e8df7015435d841f083613941e985790df51d2e21f80a300d618fc32b86430b82096402f91cd23c21d2a3b5c05500be473412c91e10c861704051843f077601ac31f86570c8a4a0c3a5ceb305521bb21ddc6bb0fb61f7c41587a90f861ca420d80a7079a0f4c15484771d61028e035805f04b2028c72d91c51cb1028e035863f0cae191432185c104b2017c8e691e100aa1aec21f80a30e661d2c7398ed9033a390406284eb083e1efc3e087c5107620f440c87d70e8a1ce425a810f0af6049c2398ec71dae0eec29c924303a51d2e035805f238a067c738473387421cca051c43f00d618fc32b86450c86170402a86bb0146155c0d682fd1db204b4062874b08361efc3e2883b10321f5c39c84b52536043a3a5c00900324ba2051c06b00be028c76d91c51d9d028e21f806b0c7e195c32286430b8201543b581a90e960314051476b8d763b642bf84b50fb620ac3e1841b079a0f4c597474b836201ac02f8259035e1be68e28e3e8ac7491c3ed40a380aa04b437c406b80be096402a806b1cae158c75d819f035206b40518e6f1c7a3b0c321838b025a03142e08ebd087e126c37cc4eb021e448c20f456380be47340358ea704b20da472b406b84b2017c8e691e10ac6190c2e085db0df20a8c03581a10e961dac21f86ec8ed7096402f91cd1cbe0da4757474b8d761d2c77484971d11))) (q (ReplayFast.packedGroup 6 0x2c8c19f846b03421c6c1ca825505024a84134826d032a09bc0ea8bf30b9a3a7471c8e6b0e2a39fc1e980c502ea00dc055801b0f0202122e6c30f1c8a38d470285cd015618aa5f9cbf3246e17145f9c6bb180a058c512439597e60e54977471b8cea19f42f486c10d763a947268eeb061e171c60292a502c64a840ca8a2488d71a0433a8b23067e49b41b4871b08d609a2591c67524da1b0434086bd033a06ac5918247066e0f1471384a48eb30cfc723830f184a30ac1b483890c3a3ac45e28759184d0e56187839497e70da470a473380be0da46f7471b8e363ad237dc6bd0d7e197439c86fb0e663a0418787cf0c8e3a82399cbf3247e18a430d8c348df73a9418786bb1dea1bec399847d17c93a3e02f8e01093237b402c8e8e97e71aec6028c2508c62faa235c46b1d023a6a235c6750cfa17a435d846b1d4a3a7475185390b863012235c67f0cea141435d8535180a2fcc2e2846b1dd537e6516838914312c8e33a867d0bd2017c35d8ded1c0237e488b8b231bfd3a6e16284a48f031e0438b47398d761ce47248e0508fa345c1c98be49d1f017c6f68dfd1bd63784156803708fa02bc744d21f01113a0629c8739061e3a8a725ce4b1be939d635d8eb502c2397e3658c0c9c2b1aec33e86751d5e17a470a85351809392e1238ec69c87017c1b48df49c83091c19b4e3380be37a405c8dfc8e373adc33e86751d5e17a470a871a9c1b383415482a71d3138367068eaa9c5b0c2c02f84a5222e091c7658e278a723b3a398c8190e61388e1cf81bc9c2f385c7264e1d896e199a1ebd2db07ae3a9a70bc6051c75385675b85cd1d2538361568e929c1346cc38344a5883a12926edc39f0949351e1a78336993f47547624c078c92365a5d8c5e11b192cce1348eaa965f1aec32586cb1b2d2c8e36585cd1b191fbe35e86bf24e11f3e35d8d971b1e18a46c447c38cce18ea3d2d23103851db68f580a68eb30b24134474b82ea1e923a2c7c10e5320f43e7472180aa029c38f883b0e0e019c003862a8e2b3a4c9508e0c8e17029c8f6810e8df73adc9508e1c8df3110c257413980ee04e2312c1d50c5515be27289e085fb0c3c8d3425985460ab474a4139818a0c3c4f040a39c623b72035c6bb08ed018633e8675239a49aa02fc25900d602cc05a805f1cae398c8e58c8f193d017e051819f00d602d409c805f06d23b641dd8ed480bf017c03580b3016a04e431282fd014606840cf91cd0d763aac7578eb51d6e3acc365806108a2334421483d9088a3ab2030c05f00d602cc05a81390c4a473475b80a3033e3aac0d08eb50d96067471d80c51d663abc17e809d00aa1aec272856f08a21fbc668882b00c21cdc08746258c7e0e2c75e86571dcd0eee22883a18b1e12ea09cc0a30342067c0ce805f239a04e417e83a106d20eea235cef709d639321ddc67f0cea103428286bb1db6390476e84eb23961c2c6a343a18cfe19d420685050d763aac71d8eb51d6e13ac3658d4c85fb028c0d0819f00be47340b283691db614e489941659d6a14e471141398146067c03580b50166017c8e6863f0272059432b929882cb0da476c41399d4e195c75940a380d602cc058805f1cde028c8e28e70814701ac058805f239a1894736406b80be096435d80a300d6397c89a838b193d01ae051806b04b2017c8e691e100aa059409c819d033e068417e8715014e1c84392883d10321d143e787f116660e2c1d081670e961be21d0c6bb166644d41d086fb06d23b5c302846a87433aac92d8e3b1d6a385c75b413982ca028c12c805f239a478402a86bb027206b40d582fd07420eec60391350e521d2c3a2883d0e422ec4053474b82ce03143a5472980be028c0d682fd04b247348f080550eda1f0c05343bb874204e40d686bb02e21ca43ac83bb226a2ec23acc1710e520e8402f80a3027206b417e81ab02ca09648e691e100aa1aec053871f0e4220ec41e87070f9e1bec59191350e960da47398ed7257e04b4597800900c91d2e1b48e408e530e8402f80a3027206b417e81ab239a1db43ac43a180be04e41c58c068273017c8e681390742028c17e8e31055601ac8e28ea882730e8402f806b01461c540b28259239a478402a80a7027247140d48e3104b2017c8e691e100aa029c390883d0f9e059435d87290e9644d46ed8017018a2cbc7234ddb8e961ca473886bb226a096402f91cd23c20154053872310561cdc390883d0f9e1c7c41d870702ca38fc4f3812d09ca376c5978eca9bb701541e68009085210cc032474b81463b22394c05f239a3aa209cc72510321fc4390883d0f9e1d148f086bb035e04e40b380170e520da476a8edd226a2cbc76b47298e4a20643f88eab1d5e39b475a8eb70d9615b42bd857f1d66114425d413982e204e41b492df1ce51bee1b48edc82731aec7558e6d1bb63ad475b86cb0ada06dc0da8c77027227221d0c05f00d6028c38a8259239a478402a86fb0e961f7c0d487a905fa1ca405341658146017c8e68165033e06841d0876b86d2058239cce4b0a72391a399cef70a721cca0b2c0a300be1aec39c81ad05fa05943b58c07226a0e2c5d8c3691761301e0d680a300be4734599476ba39a3abc1c5876c85fb0bf415482ab1daa0e2c76e42fda39a3aac757838b0ed5059612c805f239a478402a80a70e7215343e1872310561cdc38f883b0ea2) (q (ReplayFast.packedGroup 6 0x197c2f086490b8a37521cbc6bd02821b041e1813d022219f433a86bf072e11ac751841d8cbe178420e446b872e0c4433e86750d7a1afc1a4865f0bc219242e29294883b1aec29c86cb0f9e364c209c61b1b190e5e02f86bb0cfa19d435e86bf1c023a9477b82450a720d2432f85e10b720e5c187819d1c990e5e6028c090bd6300a188cec51d8614e43658ec51d2a1aec33e86750b8a2ec209ec1110282096403b86c10d0219d435e83c7027a3a7c75f8ef11cee01641cf80b708263bbc0d5833f1c8e4a1c1878bcd06d218b430e8eb11c36479a09ec141027a06ac3408675067e1af436083c7072d04f635e86c102820f1c088805f062237c474a8e6f193e3b1476180590279104e02f8dfb1cee3bc403b86bb25921b2c0538c770e3e058c41d8a430ea2486c0e081bd0afe049c88e8eec872f14d425243118d7a1b040a083c702221aec1cb8413073e0c4475292251d4614e445f813c88271af435d86bf1cfa39ec29c86cb0cbe301a188c6bd0d820f1c35d839f062214d46388c770c3a47bc6394311816e016412c80771dee4b2429c80a70622376c391830b10561d8c122822103ae3a421cbc05f0d7638046f491171bfe0e7c3658c7682cb016411141618d821afc8db8268827b096403b86bb0d0219d429c86cb0622129463b833f028a27240dd81b90ada029c09e87f082231afc0a0816104da04440ea801f04b21a0433a86bd033a190c31f833f0b8217340d0819d00be37b488b8dff1bca016420e8223018a0c3c1cb411182c209b40ea81410222059474f41118d7a050435f816104d209b40ea802704de19f433a86430c7e104c0d5811108d6199c2f28453221615d425d446b80be37b46f4924d00b20e7c70941118b820754013801f04b2017c33e86750d7a1afc6f88e951c7a4aa402c80c50452199c2f2876708a6442c3f9807309ca1cec093811088271af436083c7004e007c12c80770cfa19d435f81af08d6104c33385e508a6442c08d80728827017c6ff8497082511ae013805f0cfa19d435e86bf1be23b0c29c86670bca1294091910a8827017c6f68de9249a01641cf918c82c30584209416580b23afc73b839f016e384a0b0c63f0c86050434086750d7a1afc0b0819d03420cfc0b2846b1c8601042e6d11f0ccd11ae0d0819d0b8209647498eb51c76016429c80c5061e10741cb822682cb05041b486c10d7e0a643408675067e017c35d8def1d4e3a4c75a8e3b0a720c3c1888ab9048a49020b0c14102c206ac1b482591d4e3a4c7368e3b00b20e7c05b830f158105861b486bd0d8205041e38e9302ca0582209c3691d610e5639280a682cb016435e86c102820f1c399839506d2010435e86c1078e096403b86810cea3a9c7368eb502ca02dc6ed84970622029c185833f0e46051441580730ec6114c93343958d8206541b486bb1d4e383c7368eb502ea0e7c29c8a3486231b0434086750d7a0cdc1e184a4838b09bc8cd41618d7a165435d8ea71cda3ad4759839f0a7215fc635414180be050472d8e611bce394c03d8059055a05845e38e6705024a84134826d09323944703826f003e00dc0e28e89015e02ac731911f1c9d071602f8de708fe11f472e8e6308b20b1c25e41619ca60ab402c8e6100f6323c3218e630b8212340e292a104da381c0ea8160838b39846478e63091a190c2e0926d1ca6017c6f386810cfa19fc1ca80af0172381c7278041062206740e24395855a016470f41418282104a0e2c1c5031a01cc12180d9084607bc01443118e3618fa0b0c0af0c5505060a0805f1bf6091c765414182c20c441ca86c10d0219f433a8141067e11ac0d085cd05024a841368195004e1c5437d807700be1aec6f68de51c0237a46f58de100b20c3c24c803702ea02ac513922308c6287a38ac5cd04da009c134826f25420a0433a8161072a01dc33e8e8f0bc2115421545cd88d619d40a0816106220e5433e87330b9a114c2f0861f89f210ba2e6c3691d6e3a4c2e2871488d71a0433a8141067e05841ca840d0cfa11ac12a92a104da009c2e6861f0df71784887461f80be1aec6f68de51c02445c6ff830f1cbd1736206867d0cea178437d446b86d23adc7498e3b061e39d20a0c161072a06740d5846b0b9a114c0a0874b003e0104136861e8e9719f433a80730236382a30fc3691d6e383c736874b1d69173602f86c11c0237fc6f483691bde4a840ca874b1bc111ae0d5819d02c20e5420686c10d7a187c3ac85cd2542065412383c51c5a11aa3acc6810cea390230fc6bd0b2a017c35d8e01222e37fc6fe8de90d9615fc6bf41618c7e05841b4861f1d611ce61ec84ff0851058631f861f02c111ae25281631bf1058623586430b82323c706816106d21c5238dc2c701251c560d080771d6639b47498e3b091a02e42f4c059061e1db20b0c6810cea11ac19f8c8f072a10340d781610bd21dac25245e98c7e071c164809282c31ce41b486bb1d663a4c707816108fa0c3c5f2446b8c7e187c0d58c8f033a0e54206846b0b9b0da435e85950d763acc73681611d6a15fc60083931afd11ae3408675066e091c3994395872a104e02f8e4a872b19d4936867d0bd21a041ca8e9f1de248ec3ac926d1de248ec33a867d0bd21b0435d819d03563bbc3658d8d06d2058c7588a9b254206521cad26d062219d433e85e90826484403b86c10d02) (ReplayFast.packedGroup 6 0x173602f8de48adb017c6f0446780be379a232c05f1be9104e0c6808e87af20f439680e487931e2c1e0c8210ee90e5e1bb829487170a8c05b839f05750c8e02c830f251d0966020808e84471144260413d8ede1d22088c3c90d8a0f02071c0a7034a029c088839b0d7619f433a813d01c6364c165863f1b1e17841118e3081c704f407180a70222096209ec0a7022230c472c80a702220e6c35d867d0cea0c8c165863f02790c8e0538259835a30c47134111814e1a0433a811124dd088e3118d8682c31ea43e9413d8bc238c43e7861d08250446053819f00f606b40888161048e0c2c09e80e30222029c1d781ad033e0acc1c1805f0d7637a488b8def18e20dac1d187ad107e1e1c9248343138625545c5413d8222029c0d6819f00f604f40b0c281254209a4137824700be379c6f491171bd63784062803702ea02ac04281670e26055641d8742827b029c0cf824700be37b46f782a70c0a05547004111814e0c8c02f82471bc9029e0538ecb027a066c088413d814e3b1c0888223014e12d403d815f0d0219d40d1833901c61af436083c3094a119409e91cd04720f5c0b083d71d7239c402b80b7073e47748c6416180f6068c71a8e3d0c760e7c1c5413d8222057c34086750346029c19c80e30d7a088c36083c3072d029e088819b0222088c053805f1bf608fc74f82451d1a075c76b82590346391c02b830f04421d7c41d87791d7e057c0718e77016e0e7c15d825b04de494a053c625047e09140cd81a3083a01ec0538e991ce63aec74382a1016e075c0d38edb247a18ac2e085c50c86028a053c6bd0d820f1c0d1841d0d0219d419f862500f6057c0718259094a119423384630c7604f47378e6b1cd20c3c2ad92cf0ece1fcc39386f3014e02b493180bf0ad904f612c81a3083a04f493f85cd016e0e7c053918d0e3e09bc41d8269243a1d440b88662827b04f40b08715073e49048c647159c223a0c7538275006e3a2237dc01b19361d9a331c1bd025238941388e288b9b107474a8e2b1d064aa40eb91ad0b9918ee0d18e351c7a38dc05b839f231a09bc13882691c75189603d815f01c6068c02f86c10d0219d435e8df51be237940cd82a300ae0f1c9268de90c4a0e7c13491cd04de0cfc8c684651bb50e2e8e6805b118e39141c58e168c4b01ec0d1805f1be249346f28de900ae0e7c3128de3017e04a40d38dff092e029c38f8723107620ac3a8873703860434087830b0ab21292312c05f1bde37c436086bb0d7e49fc6f0829904e62b340d3852f1bfd173605f81290219088e02f8223047608f46f9456d8076006a111c1110336088a25ac05f1be5088e02f82231c950e5e1cb84a4844704440d186810cea0cfc11182470d821af41e2811103461a0433a833f1d9612940d1815f01c60e5e2318e3f072e0c3c74b4397872e2eea20ec05700b238e2111c15f01c6068c02f86bb1bda37ec6f48de500b20ab403d830f02aa380424c86051bde09a414092a104de37ac6f080ab006e3a2423181a7181a1b2c6ff415580f6016402f8c8f1bfa38cc24680a70e4620ac3b1922f045207540ed826d1bdd044602f811102aa379c11f8e5882ab044402f815506d204448e6805f1bde08fc75441559bea08fc7634141822e036209ec0b701563842088c13d034204f40888e6100f6050472d8e650446399c365841d1cb2399c72b805f1bce19f435e86bf02aa09141868e510cbe16e472e86490b62372220ece670d96398472b80e30d7a1afc3318e63165e192c2318d3c8447396c1118e591ca6395c732927b00be379c12c8155048a394420e80ad1c0e0104039845324d910760eb841c8447399493d8e5b1ca6016412c8e5700be379c35e86bf1cc602ec72c82451ca2199c0eb862b0b8218ea09ec1111ca60164730807b0282396c12c8e5701c61b0435e83c71c9e0e7c05b813d178e399c24c80a70e3e20ec3bc918d1d1609bc30d862504d504f605b8e5b073e394c02c80e3027a11946ed830b158104f603d813d028b191431f413d816e016456841118282044476b813d0342088c0d08144883b0164917862a828b3a6403b8edb092e14e4763805f1bea19f435f8155048a05141868ed30b7a1074030826d08a611ae00f8072883b3a1c75d86c10d761afc755829504e216c4584430d808e44320a2cebb00be37d41228e8703ae0a8402c86bd0d7e3b6405d862b0b821f0a09ec11102823b5c09e85350289088e76d8539028b028c75d867d0cea1af435f865f0bc219243e7413d9d8e3aec73980b71d320a8402c805f1bea04f43f7845d048a3a1c0eb81450c8a190c2e082230ebe20ec3bc82bd04de09c4599414589424b64260413d9ce6017c6fa80771db6125c09e830d00c209b4229801f035e0514039430d80be37d475d80b700b20a84053872310561d8c755841d048a0c3220ec2a100b2191431c85c1240904f673980771d7602dc02c82a11db6125c053871f10761fa429c8ed90afe05dc23d8554822304f40d08110872f0e245f84311886612d2088c11102820c447788eef0d963bc475f8e9f0cfa19d435e86bf08d50c461cb813d022205042b68311083a3a8c33e86750d7a1afc32f85e10c9217148f883891ba9107633e86750d7a1afc20e456d8d0219d477b8539094a067419f43978222050433e86750d7a1afc1cb8e9f1d7e3bc477786cb08d7))))) (q (q (q (ReplayFast.packedGroup 6 0x1a8476249219242201a76cc20705253b5e1038308877f0efc0334ed584ee3ec2769ced31f2211e47c64ed388fa11fc8134ec98d421ae2762c6d90d713b0e30886c89d833fac7f181751eed3af63ba878a9d770b4406f82e89d7344f45a04eb7905e3ace8b18b409d631a7c5874eaf8b36096c231860c9d5b096c1b986091d331ea43d04e959d2a3a62753c6931d4d3a5674a8fed02f23e82755c79d0f213aa689f88469d333a648184ea39d460c5a753c3171d4b1ac4751c70310713a8634982d505d21fac18b4e9f8d260b541c2914a9d3b05f40b98f9c9d371d044234e4586ee391274ccfe502fa3e5a74ac17302ea3de2749d25d234a0432748c6690cda13b2747c1eb03da1a223a2c09106fe023a210c49507a610843a2846c9d1b03143854e8b9c0e11da744c07b092e1f0a743c2ad242d3a0e0248e818506024273fc6950d9d0dae1b588248c431eb43d791631062188273ec04500e539ee2fd85f719d5338e2f885f50bda338a73ac62319ed2106420882c9ce7166c2d94e0188fa11e47bd4ddb9c0243ea63bcc7708310c6e247843d1bb6107a189c3130cd60c6a738c02d08fa021a737c53908d139b62ed82328ff71fec38b4e698166018a733c0bf018a3daa732c6e70e111c2e02b870a9cc7014c0144e5f82ae01ca72ec5a71cb71aa43444e59893a170c20d4e57a3ee0af2089d1f50225394e16c837d0605394636381931c9b16242a04e4ba27a1eba723c39322dd391616283ca9c8703cc1814e41840e0c02703c4d30a81247e30e86ce90df381c4378519123d38fe1f0842a9c7b1b543644df38c22199a490c78d05cd23a634285bc90df21bc474490d899a138a44ec38906e121be490882f1be624343ce8553113a21ba71dc357061138e635585049c6f1b74165865e9c670dd410783089c631b6c3644e2d85a20e3418b4921a2ae2482715c3750d9138a616c83049c4f0dd41814e258f3e44f42b348c58aae1502459c61d0c152276490807700f20dcc93b837105a622cc1c18389113a23141a0837d0dbe387e0e883c49c371b1c362865c9c2f1b7416583ca9c2b20bc3584e0d9c1a0ba2709c0fd09c538462d285a30051383633586b09c17133429f4e079be62432702c1c90b29380689483a49bff03fc1834dfd857209ea6fdc3c10f4137e610783009bef0b4c1b94df580f601e46f54df38a9e23a26f8c355061137be16283c29bdb20c43584deb8b3618326f4c0590f8e48548cc9217002205926f3c3d925cd3796026808e9bc748e43e04de18836376e70480669b27015c27587d52246045264fd1d70e25326e01980b3088a019a647c0330872106c63bce0900c931c6269853e917f021445f81be98630c3c0864c0d89a615c429f4c07815e00e42428088900b09c40ec88048baf0134048432789fe11440928327085117462e885d70d112fce2d58688978f0b140484327863e0c9c5d8c3e507c61a221dfd1a302c90c8e1878323235608821dcc3bf07721b225c5c451085d2cce1468090965f15640df4b2389fe0492584c6770d71210e421822495a30b641804ac188aa01ca54dc02d088612140328a27a522021a32dc78f0745196632d86590d912766054802d00c5270e1e78418918f06fc04388bfa4721d4a421d213083d20fe3978716907b49440df483b85a60db2419c485010d20ae0bc80e490530b9c8b187ad07451bbe08791210ddd0a3e148828f0d91208e27c84289043009c205472b81ca043c8eb872a903b13ac08a481b8f8646ba40cc0230435205608792a702cd203e1ec8430901b078c10d4809a48e019a14bc5c7079e106a149c2970d8e0a4a402c29f23b2098a401c02301a20c0c10d47fda48e4aaa3fdd24700c51fd638186728fe71ecc1d243dd87be0f7434447f180c6469439b47eb8f121e12209c12d0e6d0cf60248412866b0cd433d833c8fd3089c909841a8c57016431547e780b2384a3b6c0590ed91f96021911c8deb016c37a46f9816a1be23efc2a31d1504e615681388fab125c90547d380be445a033c05500cd018e02a806280d30154034406580aa0192110c0590441022603a808884c701e4131416780ee059a20dc05b0835021603a80848833016c20c442180b6108220fc05b083d089602c822484530164114422780b2089a08ac0570229043e02b810e8227015c089446980f611a2043c075010d11b603d846c8e8320cc3a047cf90661f923c9c8330f251f3641988028f9720fc3ea46eb90561baa3aec82b0eb91cbe415872e8f8720ec4ec46e390761b8a3dac83b0f991ece3da87b28f471ed43d1478d8f6a1e323bbc7b50eed1ef63fe87fa8f731ff43f347a9904220523c3c82110111e0641087ca8eeb208440246f790861bda3b7c843101d1dae3d4881c8ecf1ea43fa47638f521f7a3afc7a90f791d6e3f9881a8eb31fcc406475790321fc23a5c8190ead1b9e41e86e68e9320f43dc4743907a1d6a339c8290ce51bde41186728aab1fac2aa401b8dee006a377c6ef00351bae375801a8dcf1b9c00d46e38dc6006a39bc0c5021b015c08645418d7615022a1c6bb0a85151635d85448a7f1aec29f45478d76151a071c46101c51cce02f92448e5b0f842144727808e446a392c05f1bfd1c8e02f8dfc8e3f017c6fd471b80be37da38ac05f1be11bce02f8dee8cc7017c6f6463b80be37aa312c05f1bd1) (q (ReplayFast.packedGroup 6 0x348c2a98a8894cf153c2a88a66a61f368c986c54f1a59281e5038b730aa6282a503c54f0aa2281a506cb750aa62832985c4cd2613014c983c04f09c546163089184a60b0d84165824aa32b18a496d91951cfd4c0e89e866490530e344145301a5b6465497f5249a49211d297fc6290d2a1b3270ac2d1104a385297ec4eb1f054bee2af86cca5f30b2c1e152f78c324ba275ecebd05d94bd688d9298a5e71aa419d52d38d524b4a978c1f506cf0d9c87d528b85a24a2a977c6d5103f1a9440f52ed83ea2ada974c2b30cc14b9e0fa866585a20b9a1f3c3e70cc94b962f182350cc14b7e0f8917aa5b716743148606a5b30b4496652d7858e0a5296ac2b305294b4e11785e4a5a3008404752cf858e4b12947c38d251d4b360f882e6a597096414e52c9858e199a963c3e108e149261f492488fe71fcc42652c584160a52924c3db24910d9e1688366a58706dc0d989caa57f0b14125824d06be01ca932c37724c94aee0b18a4c8bcf179c35852b98bee17ec5b452b78f9a39ca95ac5f70bf6294a91ed23d147125060db8940a567157c6a152b183664a9a957c5f70bf233ca956c79f1bdb1a346f652a986920cd26edc3851bb54a9e1c68ddaa54b0a141418248a5470b4417552a18dae1b2294ec2b307514a5e94b86b0a5370b1c14e52998d320e343675295845e178a949c1e9107546161f4918483db07b40ef85b8a523451c367528f8dfa450a943c5a124f54a0e162923ea5031a5431186cca4f71a842ef4ceb8c3a18a467552798212408293ac61d0c52369a2f3c5e7105d49ce2b28d50a4e31b6c2ca526b9bee07a45a0484190821ac2307c59d0c52183a933c8130c194996162829ca41f483c6785189a31243ea931c7a910921b3a930c1b71bb5496e10b85bca4a7188c73f524b8bea366a089c0570225492610585bca48b0e243745243841616fa920ca550bee294a91fc20b053948f60da8984a47711442f15237872649dc91ad27d0d9d391e1c183c6901302d440448bf8d32391a193c0ab117d05260a483269007032440148c78156231a004c0b500113a1e02c8e86863702d418d4323855a0c8a415c0c1105545f621f917c9cf717b473d4833815e20ca70ec6db1c392a6e0578a9a8fbf02dc3ef47d580b61f52902c48d2409390e1be8e42a3c700d48f14e61871a4542719c3551c65395603b807b1cc201e492a8e54868b1aec0b7802508ee069405340f381e60d12919c5490a9e2382915c28724560242025c04b043548c62398471245f13341ed84e2a457007c133522980ee01e46fb522789f2379a44ac1f504f9224e9148893244e227c44a85fd1141225644a8519113148a628b8899112b153c44a52278c22226c44a854f1132145c44985fb0a322282912c6850bc90bf609682fca4471a1c19d521fa34a01926f0c27107151bd66f086f4a4371a6c34886971bad48662fc85f30bfa36f2909c289059948469078cef0c3633d2907c6230c3a33a2671c5eb0bf217dc6764cdf99ca338c66f520d88ba3f92905c1d7055a0882904c4cd0a81481e2d48028a15b4b04856520587a211e423443f7807e11042d883f691d30dec474520186fe463e36d918e9cd300bc73441dd83ba08ca88cc2a30176193488c51fd8a8211da8b0d1610d99231e01a88c6a3f705fc0df51f7816e1c2a8fac4eb021d0f5e05f83d70e6947c62988166a3df0ae41d451c3888a470a8f6c2410b71063e0c786c8a3d7163436451e382fa02ac04351e18d560cfa415c0351055477607291db8e5e1d1a463c17d118d20fe01a80ab107d476634184e2a3ab14a48e8c4cb09c5471e15091c6a2fb10ec8be51c7854e3cda8e2c70700c5470e22390e6a37b184477647678ad61d9c39e51b58a0e12ea8d7c1d7044146b60c2808ea353096c87b51a78c460e3473f51a38d0e19ec282519d83b618aa8c9c2a7245546463a1877aa31f184c364518d81c61c7a784cf6308fe3c228c4c82f22c6450a8bec4371eb145ee2d085b885fb0ab417e45e7a2c60bb22f1c5e70cee178a819d019025a415a7d1d09704e642b241fc17d107d3e667cc903302f23e8a7ccc17d02e63e628b5c68d0d993c7e18782ad02253c360eb90269e170e248b54efd87a611a277dcefb1e1a3be40ba8f0a9df73bec77e81791e3d3bee0be81731df520fe043883f01c945ce37e85669bc300640038de0a2df18442db514b806601941fb87490e1144fe08391b0869b1a941a68ec4a2671854364482985a220a2647c3cf191d449e97582bca0170e0c19f4feb8e920fd278ac1291e293f7e7f5812d025e3f7a7f5cfeb0256402a892c2292356045278ecf1d02523c4a88fc12d20b940067a3901f0256400288ec38d22a2446e1d191178f662132886c1f1056609327f0c12d025e3f823cbc7b90f2d23a630a821511d20c02885c5a10bc9002638687c5087a10640048064a04f0a8431546f58dea05927f6c78f0749202625788090fb53f9602080729fc7031408a4fa180ae2caa332c3e90d11198633086c30cc920560628173025220527cec409009e16f27c8c3e908e13e363b787849def057c1b74ef589963bce35586889de31b7c8924345868a394a777c3611d893bb62d085b69dd70b7407783069dd3186c2ce860687ff0ffc20380289dcf0e341d24ee5809a0252770d0c71e9210e48654edd9e6a420c21c90849db7) (ReplayFast.packedGroup 6 0x694035c06b014d1bf637e82e6a93b1e74412853706dd509e90d9426a8fb51f459a4e2d8d3238b2a4dc4eb1d1952661c28c36a92f0e241d24bbf977e15745e0549589b605b4a49c4710a895246238853e8fd719943f58e2ca91f05ac2a0548d8976199a751c68d1d46455aa22c25b2889522e358882d21fe4cdca2b8c50a9131aa4a3b8688a8df0e24a3754878d1a1ac441690ff28ad52160178064a9070f64a3c54818676034c344547f84b62ebaa3ec25b1bb951ee21d84471e8503ae2dc86850b46169418380eb005151e616d82dd005151c61be840128e151de16f82e1005151d63218660a8e71b6c3cc51018d1a44028b0c68d22c151c607f9462a8df0e4c5e5546d8abe352a937d26f066d51ae0cf9469834a064aa33cc5b0a9e320aa32c3890da249f41b854639dd60c1c16d802883db07b4136546182d20642a2fc6ab09ae0b8434451e1835a15e40d591e0a2db1aac8b6545d823a0cd2a2dc687066d51661c4923506e1515e1c486cea8ab0e241b649b5936a27042b289b693932724a29c559137d51460918e38a89f33e42538d3ca89b1e4c42340cf819a033c344540f8d1a503aa25c159033151261708336a88f06840c9544596820e2494954438712494aa20c4db0a8150fe3478d68a87b2dec2538b68a877136423854398d4e1782a1bcc3b177204244bf543595ae152c56c5433995a152c665543196be152c5ad542f8d1a1a446b8542d8d1a1a4c61a542b971e152c5bf54298bae06624e3c9c70a9626c2a13c6951acd509659381f51751508e6c8854b1a7150861ec842ca83f2ecc2fc8b6aa83b166c303541b84a239f412554198bde374a277c69709dd44e62b29138a82f0d5470b5415a7f20c02a09c38d074544e62629138a8232cc40fa8bb2a81f1a5c34c8bfca81b0d641e2540ba22e1b3a3f9c38d0fe64a62a04c7290fb11c162ab8704a80f153c5ba54058a9e34aaa01c54f17c950062fd8b48a7ff1a0c267935ca75f1a9c34492078b4e481a805c5a9275d13be3f090ff098a159427786d1020a402a9fec97909dd21063468840a5f31b7497c53fb92ca37b66f688469243248473947cd8f9a44f417682e701b619bc9eed3dd09c54fe60fe820d00514fde354822f0b4e4fd621185e4a7e70d7c70b44d589aa39729f8c54b1a554fbe90184aea7db1ed4389464b8176192c152918a9c2b1a4c70a53eb8d321a7c6ac53e1868e4f8297ac38d0c3a4bd23abc3950eae15aa67fc54b19fd4fa628e8b60a7cf159467f53b398020e346bf5275a4ea4ecc6da530383ea4c0a9f2c15f03254f8e1b08edaa7c303fc18153df8a9e2baa9eec3ed0b654f6e2ae855f1a914f662a48d96a7af39848a38664936b15742af89b498bb157462e5263a4c64f562cd8608a7a7453c9e8ce4b05d14f3e8b1873ea79b153c69353cb8a9e32a29e4cbb108614f1e30b86c8863713ac18d5101a2021ac29e2c1bb129d4f0e06981249c870d6c7214df986ba37e29e0c20f0b7503ee07d8219060d4efe1b08e16a77b157c94053bb809a065a9dcc3630d714ede30e9298a76b101c2dd51f982b247e29d9c61b1b554ec6269935ca6b3057c9ac53af845a17929d6c5a10b754eae308917aa75318442df53a783760ea29d2c61125bd4e8e0488196a743011c1264e5b8b42396a9cfc2110b7d4e7634c86cea73716743148608a7330b443498314a72f10a42f153958d1a1a4c3478c2aa72716940ff85bca72312ac2568b5aa71f175c0cb538d81da138a9c5c0ff041e0c1a9c4c59d0c3618229a5d34b09c54e1e31f85dea70b153c5bc53838a9e2dea5b8cb7126814e062fe8b64975b2eb42fe8b6696e3153c2a48b70a6ff153c62c537d8a9e26929bdc54f0a922f929bcc2110b75467e072919f037d4dde2a78d3ea6eb153c69d53738a9e34e29b8c3db08e14dbe3469166a6db18748b55185a30a11c29b5c2370d714da62a78cfca6cf153c68950cfa19e431423f8fcca6cb1aa411785a10bc1456e261867122b531762af8c5ca6c7184471e511ba2361b3a9b0c56522d54d7e118935d885217928add15b09c54d6e600854b17cd4d660d881929a3b04241b0901e99c334742fb85fd19c134766e085fb19e134462a785491a212846508855316f129865308d1ca6af153c6564a618aa2153c5304d1d9a3a154c54153558aa22a72959c55d25654d4e2a785491a19285e2a88a16a6a30e344b2528f81be06cc947534f971a152c5be534da69a152c2a48d20a69b35f42a78d14a69703d429453498d5216a434453479b0615246d053458aca15746ab5343a68635f42a68a86a68715242a88a7aa6832dcc99fc54b17114cf65c78549173528265048a0b0a9a2e22504c5490aa2282299bd3370a92345e2a78d16a6770b448b35339981e152460153379a46152c6bf4c51a66e31442a58c6aa66f15242a78c4e9a3334642a58d74a66b28d42a48a36a64b15946a742eba27a1f3417593250b654cce028840aa6633204997c55114814cb62d281ff0b714cae54885531a554ca60dd8944a64f1a9c3444ebd9d7a39ca992c3ed01b6138a991cb992643154450a531da63a4c7e532854f150d4c762a985511a414c6e4ee850d1ac13c3605b8f0ca6330e3487d92a7105a15f487f9150a6234c442a7855114b94c5e989931598a2154c51b53138a9e154451853119a32154c53f4a6794ce))) (q (ReplayFast.packedGroup 6 0x2a0c1c193d50726096c51089fd06920ddc1e15541950e3acc41791632a822a143cc81f1041e5522aa0c5f10bfa2a04a7b8a4a9d673accaa08a852a8a2a1c2f885f7150245ec53f5545a7c60d847628a810cee16e4aa555419d661e6453f82cb0dba199caa08a4b2a862a1c2f695451501550e1b0845d04a555062f785fb15024f8c543479985961b749d587989d67550caa28eb3150a5504856c2cb0dba2a040f889fd06c24bbc76286670cbe288433b86a309421864534954d14fe083c2db8a0b07da115c2eb911305a2292c17384150f1642b47e3878104e6112484b805d21ea0942aa6c6950b3254fc1ba8a0b05a60e4c369cb410f0a43fc3c486f70da613a418b4eb3aa8a2a042f88a871d66552e2f58a7eaa932d045054eb383e2083c505834d1d66288442295478726494aaa2d3e32a81550e1bb82c52a7e55068ab8a86aa7f0d8436c925fa4be0f0aa9ed3e306c20d3487a824aaa770d048ae553986822b42a9bc37705921b741e355358dca0dbaa99c05329491fae34c87eaaa6314e481b4ea98d323aa48a84e2f80aa38baa13c02f018205cc0588167284e0192a97c47907ed54b624a83d308310ede0608166875b0edc1d686c8aa571174a94c5850975549e047802108ed5496a8887acaa470b1412655218d2245a2a8fd16901b62432a8ec4032a37185477655198d2e3aa44b2551782be4942a89d513067d545688b9496a23f07c41264ef785aa3bda7a3d01f223e3d1aa89c383108154463ce9250aa1f0b44a71525185a60dba0dec0b1037a4944032550d82be49daa85c12907495426275908aaa0f0b4c37b5505a2c60b4c8ad86f69ccb3994033550385aa0e1418a55018c261b74164865ea9ff023c14e54fd880645baa7dd4cf0d0a0cfa8ecc61523b216f2a7cc61129ef100c77654f59d1e09b237dc1d70df6482a941c377250500262478008a9e704a4a51541786ea505a07dc37d01f5465e36f9196a9e3185492154cd8c2a533289fc057227d3c7e02c8f1ea3d3015c8f446f180ee1bc263bc44300660192002c12d001210f489089e7002e001463b4e8d80ee3a32a77c2c7040e094aa76c04300e539061bd8e40a9d716dc99683fea9d30dec36454e78c2216e2a72c2d329c7037c8b353d1a7a2525a9bcc2e105be16849fb83ff26f251daa6fc55d22a1537602680510321536e308814306fa083c2dc86851bfd52ae1c4911aa9171b143335475867208dc19f54618482536a0f6c2d307121bf20a1c61102860dfc0f692cea89716849cbc6a9045e4d725dfc5a3080216da4acc37903a2385a0b4c25b1075050e308932d028619544ac91bd08022efc36d8667012213842c7819102d200a25dfc959237a100432a8611265a532c4ac9397230a18648de84e109ba18440a194d3080219549968bbf0b424e8c0d280a700520354344868b29164d329cbc143287d25660a189590c2251ca5dfc6c5291925660a1946c8cab18440c3c409273d050e308944b22f6090411a824303e246f42eb84010b420b2c15984e10286146c283935d0d5253720a1d44b237a138426e86550c2245ec1208235048607fc2eb8409080216844ac935d0a5219ec5df8187028603640144bbf8322068c0ae49598596512c8de84e10c2245ec1208235048607fc0f885d7081210042d082b30a1a1a9ca1c94cb0bca186427f8959033e536c9a6933722c24404a438393177d25660c88959034a0cd232ac611289645ec1218241096a08d48de84010b421b2432a9396a89709a4a2594610b4a07fc11582df03dd5186308944b28ea1384308944b28ea52ac2eb8409080200a40e49460a8eb16fc2db8235048251d2a55d4df09c252aaa70c23b067d537e32184bb1c35536e19a82350b72535e3428677067152ae20494aaa8971844a25821103fe536ca2582430482535c10881f105960acc27080910a3653760e48958a9af512c0ff82110c22535ca6dc5b70d06168c27194d981da00a2a6bd44b04221384048864329ad52ae048928d2745512e16586110b7e16e420485a5046652ac28d944aa9570d94a54c073049d512e30885b90b4a08cc2df85d728961b14a64544b81ea512c0cc8727049d509e8df870892b306440d18958966f1a34a1349eb8bb21a224b5c37903a206624acc1911e2a057ca558b3713d62564a54896a966f455c4178839166e1ecc94454d78976386ca6ad28d032d534e36e948ca9a314fc0d38544a99f1aa42f25471881251c2a66c5a5040616e2a3ac6850cee49baa36c4bb28e935f69a2946d1af9532ea4a8028a99312eca63c6430cb95266a4c8ca0a98b067c0c8543f8976198290dd21b287d0e9e89483a6a98709b414d54c185b23972948c38925222d027efc25b113909e612d82788ae315c47034f159fbe3c9c78a8f0e9f1b3e34304456d88c64652161c715058615b2a5fc473014d52f620a8d72a97709c41d154b98802133c271508f84e220ea836c6c503313b568478ed520d952de85990c50d96431aa5ac6c50cbd52c635d94b0a9670e241b754b1a8ee3bca59bc79d22c649dc5a08b36a95f0e145a353b18cf24ec2a56c5e328721cb2a20c16d28813bce2698ef2a72f50e49cb42c384d20b0c13986f2906700e441954ab93d225a44ab94a984b649aaa53c1950332527c06581a500a2029ca52c3db0051528e05f810ea94351fc557549f804e) (q (ReplayFast.packedGroup 6 0x55be0be8f94aadb0ab4113545b8cf2516a3f4c5c7055a1fa2ab5c6a720164f840145569992a0e4c5e255678152019a942d0f7070a4a12aa2c3492a8955963c987cf062e19c42784fefa22e3b9a7f3cf7d1fde05d47f34f959f3e05cc7ca502f82f240ba3bfc74b0efd558e011810293f7152c4fd5561818a043aaafc0c502cd55761bc8194aab714ac23741bd825a06f2aacce8f04c94bae97582baaaaf112c9605555805a0192aa9c6930d222f42a48c01d2921552616a836e9f2701e403b8f92a9230094205528b804e009417183dc943f287c2a58a1c8f4b1e94086512f8ebe1c727c8c6150b6d24fe540893f037628ea774ca57149615745244de9833a064a584c043225d2bce092801d00e526061f08430802737a420d8013003218aa49cc981037606dc49c4981930206d45194aef95de320c4c781b514852bbe5778a8903662752577c1bb036e251a576ce9b0a8a4dc42dd4ae98c2238da565c05700b20c6255acfe504910e5e3098396954f47cc37584c72945252e0648124910303e418443a995da050e57a814315e617dc2fe85f115de2b5c57885a1075216ec0f88f9087532bb457a814315e617dca488aee82872bb457a814315d21a445848aa707522b5c2fd85f515de2bc430885a1275607c49458ab5177e4e5a1d4d5491dd2147c4408f9115da2bd40a18ae912962b2c87e88390f6620dc38084330c8a06ec8a783a90546554c27180db026e00c4893c0b3224e019aaa9c4cd2aa53e465768af502862ba45848aa70d22179c06d84e30a2e13347c855538a922baa440cb09154e2bb457a8ee902862ba44408aef0c2216fc0f895519d6e43f2440c2cb16122a9c5768af50a3e252c0a18ae90bda2bc487e882f22c6220455a8349045e092caa7c1f1168122065768af50bda2c24553954f03ee07cc2d7814315d204245848aa705a22bb457a86911106220487e8ea7105a1e2418c82ad02ca1d8470a84c709921b9aaa7cb09154e2bb41b38af49dd32bb457a8ee915e217b42018aee9dd3050c5748aed15ea2c245538ee9156a0b4457b851f129604241c98ea69dd30ff420286a9045e51dc7748aeb15ee050c5748aed15ea13bc41690fc9dd30ff420294770d521aec2668ee90d114fce0e7837927e545b69f0947722d9050e2848b09154e2bb457a8ad70bfa2bcc2fd8aef028627dc57b868d0a1a53944a5554d83e20d9a96cc48d09613e467c88aea9bf3014c10d4aeda5b237e428c8aeca2931b0c7764df99bf245241a88ab4a29314844a58df916122a9c34f810906c22b2c1c282d12292453a6fccb09154e2bdc6fc86b90d4a1a8c55a8ae905a2148428c894b15da550e08483932a3137e657b86c30daa1b5c36c8af315da2b2c28e8ad70bf217cc5778af11dda37e496cc50b15d137e65798ad70bf22bbc2f98af10b4216e40f88b09154e13942af93d7156a10049cb4b099bf22bd45848aef2a861b5457985f925b1550e6fc8af516122bbc1ae86b90d422bc42f792d98a3a2b5a584c35d041e3a7c18086c70d8a2c242dc4e9f8cf61a1435c86c30b7137e696c8df92a862bbc2fb85fb15e63a7c56b554b871a440274fce9f159642b61ba941706aa42b274fcab50a3e145c4a58aed0376142457481091d3d552628b8aecaa87083c2d085bb27562bcca48c5fd08062b5a6fcd54315ea0d1c35286b90d8a2b448ae804f29222bcc16c8df915de17e42f58ad715e24fdc11793f910060ceaaa1d54125b34b64578554186860b64354953f845e49baa48c34722b14f862d384270bc94b662f685f50be22bbc56b8af3041e184420185bea59b03fc7294f918a922bb2774c5a70d063a6c0d394909d371a0c7c885448fdb3a6c36845cf8d7638f22b5c56b02ce46fc3f645b585b24f8223dca370b9e1b1c2da92cd25b22a1c774847b15093ba61b090ad277d11ee52d8a830d861b1c540953f0566188c1a68a2108f60e4c73f447b908a212440886ff1dd211ec327553f86c20f2c2f58a7f1d8a094c33b87270b754b669668a810b9e4b642f88a84a5b318442f68a7ea59b173c3638a3727c62a1c96686130c2227f453f92d92a7342b470b52cd946e173c2da92cca60b096c9ea52cd950a4f8c54392cd0bee29fa966ca8527c62a1c36985fd14951b4e2d084030b7516d651b81f10b6a29fc3698a8127c62a1c96685f715094b363698a8127c62a1c36386c30c260b2c4fe92d9259a0f0a96cc34906aa28849788a0aa59b067c70b51658c324402369c6c70d861a542cc85eb150a0b2c541862922ca17b41e18a8707064b649778a0b1d8a288435182d10da629a28b2c3610bda2a1a2dac20f0c2216d45418a0b150a459454082d30b3a1a541078a0b259a1e2c3c287a921fe1bdc7749281098614b423085570a7e29d28b2c20f141607c49f18a8722ca0d9c5105165845e1aa48b252d98d8e505c856c19f25f13ace0e58835873204423c3c3752a71173e51b8eb3105e20d48b187872a824f8c540869525b229fc2cc90ad0b9e17ac54245cfa7c62a0436c836105964c14333865f1d8a0874aa186190d46173c525841514d142b6759882f22c64b6453f93e3150217ac54282cb215a0ddca9f52d986c20d347628a210cf619dc8ba85b925b2282aaa0d541146d5516117824aaa832a1c3468eb3105a43fc41788112a8229fc2fb8a850dba0b2c32f86190d9e) (ReplayFast.packedGroup 6 0x20748eb85ff25d63e147b6819b230e399c15d91f504e23df48818f72a32320748eb8769035206944f38f691cce3df42ff810f1f0a4bf47365187833e1cdc1c28f7893cf06a40d281ad1ed2399c8fa8f82903b1c1c7d087f1a3a61da40598c9b255647fc7bd843f1ede3df40ee85db1bce3e1427f85ff1ed11da6ade87688ed7018c03480b5088a10fc7c08f7b22263df23b4cf6f0ed2474a39bc19d03363da439b8f6a8ed3464477c8031061602cc031870723ae104c7bb83251ed21fc497595c31ed5104e0cf81a9034a3db42098f688eb3111c05a8739892238ba323c1ad03424bac7b641e58eb2079231bcde7044756cc21441e583ca3dc415785c50c8e3da40968f6d033606840cf8f6b1cce3e0c7bc80770d960c3c113876d0eca1da405a91210ed63e0440e86370b1e3df432282228c8f0abc0ce8f6d01621ce41df41e580aa01742ff81e50c8e3da47bc81a3033a3dac7b6807701621f0c7bb877913cd1d6624e849f092612647be8f831f023dfc22895888e7310cc21f84451efa1ce47bd45ff8eb2067c7b685ff025a3e868c88ef88eb3464477c875900ee3dac0cd8f6d025a4baa3accef91ef20ac43ac812d1eee3db411d823703423dd47b78f8301661924018849f0d963e84717875b087e111422386371efa3dec7c085c122251d6677c8f7905624bac7b6819b03423dac7c1849f230e00c47b782350eb202cc7ba518783423e0c24f82b100ae461c05991d3a3a63dd22ffd191035a3e0c24f81a51ed601dc77c80b103ca17fa975d1d325d5104e2098f6aa5d73dd477c8f79073e0a8c05895bd1ede4bac13795bea3a708ec7bb49e784763dd41cf91d28eb301dcae392dc8c8f067c0d481a5035a3db47b48f6b1f0602c409680770bff526cae98f7c83cb3be404d82ab05620a947b98f791eea07940cf81a9034a06b47b68f691ed6399c7c1812d046a3dbc01880630fe21c1c387830b23ae1d6411989e723ea08ec2e084e51efa05742ea8de71ef616ec1308445133217fc22886471f01574e03b8e8d25ba13940198de71ef5471602a82af0b8a18ac3e1800723894bf6ae985db25f9574e272802708624bf697e8f7cab8f00c4ae951af8f8a464611f8f768f8b3dc43e291af1ef91f163e2819d1ed11f1e32692d88f8b3dc42e387271ef610dc1e781a11f06126c20d87c723321f148909191061e067c7bc5191844a005440e41db83b60a9c7bd8f6f04c200fc13895c7232207e2ae8c3d12a5d46be0cf8f79033a0ab40cd8f691ed60c3caeb873b233246bcae855d79fc6139422a8e5f004210a2892c057061e449490b89e124b200541145125801e004489255d5845246ac7f155d39eee08dc7b755d1ab823dbaae7c2a30f85573603c82a9242d398e1ee8e62a5fb06b497e55cb816a019aae4cf75048f091c7bb55c784e20af2ae2c1470619570e0cd8f6ca33b01e48ce4b2f82b63dda1dfc5c5077e2cbaae0c2451eed0efe0018011077d56fe13891051ee556f611b8f769c4b3894928559d8a9a3432ac7c4cb2b1d3e5630982c72b393b067ca8ec0ab770e246455569aad20e1461555b998460e146464ad587120e4c5e14ac7871255a227ac4fd09ea1a22558cac715620e4c56a4ac787120e1456355b79c0e44d2a4cc96d070a263a4bec1dd04a525b64b6897ca8df51bca4c495187262f024a7c94f0a922542adad0331e8156ce1f184e2a00f56cc803847f1f0156ce24284791efd39661e78e58a5b311e496c4b2f855e1c82585d12116161d2c0878b2f02cd480e90184b0ab63005c20c496d871225b2ad7cb3d157607d46074c6997fe0e1463455ad83661fcaad5ccdd0a9e32caad4c56716c1569e78a95a59322153c4cb47bf979e154c50d47198e2e1c648f9874b0f7e1cda993c4cb264d568e1178250aacf083c8bd53d1a1f6450487b5283841e4eaa912c6152505470e2d08507272d3fbe7f78e609fe709d41398ff2a27f0b1c32f4e09805a3824ab34fe784760a4a7e3c67b0d0a177a7d1c25b25093e6682a812d202d3cde0958ff89e630b4c9e84f03887e470a3ccc6110f313c067d18fc69dff056c0394d939f323f9a3eacf010faa3bfc1388f028fab09cc13a8f30884319ec91242619ede16c47bd425f82ea06fa040c51d081501fe06283d3092a13ac29c8d930faa10843e087c5237e1ca4890816708d2043c12f826100fe020489f4f2f8d523cba6f7c3771bdd3cbe11785e50d0a0cda780cf011e5e09dc79b55a18d8a1b1c96453dd804e0094171466d898619b49ee446b845e0b1c125824d069e3f94149846b04d9567e3098e3c94fb29f42a88d7ea66b4cd42a8854d18d5496e30a840924b556761bd82070529502e1c4940b292d566e34b8109071a0e8cab287aeab330e24a929496ab2f0a0c90e55959c1254b223dc47b1511564e704806898ef02d463b49c9871a3aa24dac9b513922752ac8c6a9067d563e282850908550dce169825b06e556361aa92f8a5ab0e1487b83a304aa4b52ac5c4550851562627c872cab0f069c29f4821803e2082ac2c9a90aa624eaac1c615042a45eaac0c20b0c2a16e2abfc6110cb955f6125824d00e20d92abdc51708154bae97591feaaf31aec36455778aba45aa9fec69727fa1b428cfc0bf233d55be03583db014d40be1c982d506d93e56ab7902f1f2955d61a18ad0aae70644ab8c7450325)))) (q (q (ReplayFast.packedGroup 6 0x46c77c80130866001c7c08113024e01cc02384411ef5044e0038f8102363be48d78f6d0afe124400c80311ee201640898f690352068c7bc8f6b055a01dc1ca874b048e070a089c0071f02124408d8ef9002610cc00c80051efa00c47b88139034a3de4156830f044217042178e3f09ca3dfc03d81128273046c77c80311ee204e415095c882733dac0038f810922046c77c8013086600640028f7d1d1a13942148f7700423bfa08dc013000e111c7c04013800e3e0400c801309223e0c08d82271df1046e0038f81002612347bf84911f0600147be84552b1102ce12387a48027076c77c8b2f03b63be40028f7d08aa001c7c081391eda09847bc81ad1f0615fc00c801303ca00c47b88e7d00e63dbc010804703ae10a47bd862b023602ca130c0071f02006400981db1df2079409c8f6d000a3df40188f7100b20ab41ca874b04423da40d58f830afe091c0e1812708aa13fc214802100e5091e1cf95c8844300c47b880071f0200640f282ad0bd107960038f81003200147be80311ee201ec03b809f1efe3dac1f081a3034a3da47bc912509ca562a0edc1391eda001c7c0801900623dc40ed80770006003c7b581a3034a3da47bc812d243e30c20edc1391eda001c7c08019002600c47b882270e423e0c1568f79035206942098f691ed6399c955870d02ee2c2a09cc0071f02006400980311ee21f140cd819f1df23dac7bc8077055a1c8200cc0b501720e2a009c5c1000a3df40098ef908aa006208dc0051efa0f840188f71055a3de40d281ad1d1502ce0038f8100623dc402c8f7f200e0f4425787db0fae1eec3e1952f054e0a841df8f6e803300147be80071f0200c47b8842b085e38fc01083d907c613947bf807300f63804093811b1ed23c7c7bc81a5035a3dac2a38f830a723292009c5c100623dc417e86431f0900160188f71000a3da40d48f79055a001c7c0819d1eda02e40098ef9087a123c2e386f4802700c47b88059000e3e040028f69033a3db405c848f03463dac03b81a91ef20ab490b9259242a00640a3801300e60c2c0238af31ef61394052c435138500660038f81091e00147b481a31ed601dc0188f7100b206747b680b903523de41569217242a0292002c0071f02123c0188f7100b200647b680b9000a13ac7c181ad034e3de47b58e67055a0c3c03b921723d2485492c8127025a3be400980a58866116c14b8f7a802700c47b88e7d002500160038f8100323db405c848f00623dc402c80b31ef206947b580770272001490b92150876107a002c0311ee20a847ba80071f0200647b6848f0172001405241398062171c7b840b3800e3e0400c8f6d091e02e40188f71055a171c8924019800e3e0424780311ee21f140cd81a1033e3be47b58f831ef202d42758138800f00647ba8007014b091c77c4019800e3be422e8018813b0c3c9054019897a001c77c91af1eda02dc0188f710542016432295c11ede00640eb809d061a01cc13093a9004223544cc80b30efa1de492c87c302ca02942e0910f1ef902ce7b680b700623dc415087df05823de40d981a50322293204ec031000e3be4ae082b302b6092a00cc6450566001c77c8031049602741308018813b056c186401980623dc47b781d70566092c0038ef9235e3db405b82a11ef6076c01f84371ee63df40ad8073003e008488785c102ca1d843a181f904de0992009d20b1edd001e0188f71002602c47b6819d0336067c7b48f6b1ef20c3c00c873706461cec890800723321c343b585c12ad900660188f71013a004c0588f6d033a3da40d08f83033e3de400c8f7d01663dd40f28f8508a2163c0a4c6570981006618785c7087e13ac3f480191085004e04e80311ee205247be85c7087e004c1568f790826279c8d292aa829300c47b8809d1c060aec7bf807b08a20c942098f791d0e49641108f6909fe10a401281491eed0886156830f0eda08842e080150ade10ba209c19f03523db40968f68864b114415d8f7f00f600c47b882271f0602748e28f85064a49748ff80631ef63dbc00391130b8218ac81382a7077f3dd41408f72864b01ec0188f7100b21c1c386924723ae3a243a58e87054e0a847bc8f75033e104c32b8f6d098215ec94281c285fb0abc1df409d813a089c7c1849b1efa125c7bf82bb88a246d4396422780623dc40d581ad03423da415d8f78814b02940188f710b8e126c1138f83035606b47b4830f1ef10aee17e8f6c80630aec1928f6d235e066c0d0819f1df23dac7c18f7903ca01dc7c28f77047608dc7ba8f6f01660a8c01886471f021bb4717849b092e3df47bf85db08a238fa376c445087e3dec7be85db2225191e2238738864b3e8415d812d03ca02c47b48f851eee06a40d181ab046e08ec7bc8f6b1f063dbc7ba82a300ee00c419286471f021bb47be843f093638ba376c5db08a213fc217464780aa111c2489118864b0aec0968f691eee0c9411b8f6f0062068c7b5807704763dd40d48f79054606ac7c181e51f0a02c42bd857f1f02191c6f087df1ee6191487a9103098217047be843309361bb2323c77d248e019c2ffc43309750aee8e982bb016e02cc1c5cf6d235e3be215dcf77047e08dc77c8f6f0fe21c3c8f291911ef20aec7b4819d1eda37841c58f7304de441215dcf77047e46447bc82a31df21fc438791e50c8e3e0c3b482371ede) (q (ReplayFast.packedGroup 6 0x134ca6851c985c25202325c6132985124e249864aa38b13649d851af8d82529a89cc6972271200e00e88029de71aec77951a58d1a486a8cec615259d466616f9348a3230f64ad95187996a33442af8cc48ecf1d9ca51497d92fa0942225c44b09754556027915484bf02ac12f5171892e11e42bf920528121be28b7c37f04cd0ed602683db08150eae1d583b50d91395e228913507c210a42b884ba810b02b472b80849cb310dc72c51478cf2488a897c0fd01da481a4c4c3d9239125064a081b5037628f24a0c941131144a6a4b912922ad44969638e0aa227184c884510f870a4092881c7930629425e0848baea04f1a848bd823722152ebe1c982d52a312e561bf959e942328449c28b94942328445d7502585aa3ac25cfc69707124a2488b86d0942328445cf500781b64f927d0c3490add2eb611792a8973f145c5d64b798d4216848bd936b26b92d9e3098ef0942328445bc8baf16ce1abca6d85fb173d2de65bc854f0a2e2e527ccc1b321fa44a4a4b4baf8a322eba7c2c61506ee0b149624f839f06374c3148dd89f0718743118dce9f03375c6ef861b1bb93dfe7cc8f3e9efb417c810812d1e913dee2bb948e9ef316a41364f7784da0a4a7bad3ab0c853dce1bb95389c571b7c7154f71a7ba2ec27b7c21d0566092a568d04d201e04b479a4347868e2b427b6c51915b53dae2ab92088b6b0df42da4f69a33605723c7c78f06293c7e16a88249dff00e41fa912f010d3be61c48ea3a2ae210441c857d1d453bde1c48e8d10813a8e3d99496902b3aa4422884d22c61e743d988150acd3a362ab857d1c0e057cacc4815a92e2054a594e8b83ea3a2675b91569d0f11847054297852e178273dc38912c9338e2208ce29cdf17e42fb8cfa9ccf04bca134e438d0a0b8416f83ff22dd38ee39085ab2276007c0814e1f8daa44fa701c6d906ea5032700d58702dd37fe7ac847d1ead378676990249b2f01f41398ed49a8b2ec42144ce3890a16c46544cdf870a0e4c6254c31892e39ba609c1950092064a5dec25b27112e263048e9906d92cbe1bb8b0b8c2655e210ac37b042a518a55dc0df02624f3c8a149eb868e45724f3cbb1085925b61c48bbc915b35f46db41138226486445685fb0bea36ea456d219115a371a46ac573291d22b62d692192831210e0a894ec904738442dd481d8c26082494d47f18996133c9cb47e9a9d64cb470883ff273d1f7e332914725311f5e36e86130592199a3e2c37b28c51e962dd85bf0d0a1b1c183477986ea38ea3b6c5a127691dae1bf81928e771a3439d4425884a4a523b4c5a7084e177a39dcd7f0d1a1a442838d4c8e730dec10395748e6f12a4685472b94ea154c6854721804a0084081470f953e037c5d943c38d861b1c1e146f5a03a3ffc0958f448ddb15646b846cd9a8a157c6bb46479af64f6c6cb462b93a6153c4d845e986f206622eec6790d0e0ce22eac25b082a425a2b7c6df06f2387a251c075053e09cc8c542a7854e46721e4c15f06d21514230919485fb0f2417342c18c2a16f2085c2fd05821a9c350868b0cf6042c16a8393094615bc06d80ff22d22e022b7c68b0cf2138c2269157220220b430c878922e2178a251c3930946455c41791630f3a2d045c0837d01fe0c0c2948ef723f1128e0b881f1083e128c5c0454781b645a2251c39305aa14a47539169024e00ec05f872a883f0df46ff410b85fa0b040b886a705aa0e4c20984a30a8e455c7538841105e042c2b291630f3a107c5c4952124a22d040b3803b23b9151e1c989b51081128e33c82c105fa455c417879d073d098e05b918a827b40bc93b8263027a059a20fc67b1c85104e1c982d502123a8a1cfd2770726057c4628840864b096c8174323a2ae0e3441c91010f66186497483a285fb1aa4350868b0cee19e41918c0f05fa100c27185bb01b603fc0f885e716790c8e35486a717ea19e42d685fb17aa43f44179163064a0e7c19183bf88ae138a1cfc6a90bee305416086a717ea43f441c87b3115a22bc33a826f0c26442436e8bc10712525c9449101108202dc152856923150c9616086a90d4e2fd487e88390f6620bc40885f7182a19d4192861322120b1c36e866117820e2e30c9486864b2aec19282cb0cc218649828c12864b2f041c4928925ee4402191c0db01fe2cf4ad782ec85fb2f54a6d85fd18290b0617e8b9b06fa0b0433d938a85fb4cdc16086790d52306434582d10d6220bc8b1879d05ce07c417e86151b622c5c1b9815f15d90bf63548c1905a21a2c16086b1105e458c96f82e68583368c3538d5921fa20bc40086790cf61a9c3548c19266e0b045cd837d01fe0c1c0f884e307da39cc6d842c19ab243f4417883922c61e743d982c10bee36d2160d2f1162e0dfc30995790cca1b740f892d519050aee6be86cc852f1a1433b833684cb1854105917a80d302dc034426192da0e4ca4c424786f20f1a113c043158108860d294c483cb195c16641db81220084238413986ea54ea08dc4f70a02079a089ccdf1cf6338c67b40b38066110cae54069854a485a018c53b08ed0066890870d00d1004e2ea85dd0d11001e2e989ea800b00c47b880071f020064009811b1df246bc7b681131f0606ac0d681a71ed23de47b58e67055a0c3c03b800523d2128c059400582263e0c08d8ef9002610cc0028f7d024e01cc01088228227) (ReplayFast.packedGroup 6 0x152c66251738366037c8b94e05897a3812a8bc79d2a2e064aae4d2ef156557061aa8375058a081cae055c797ba17dc5ef4e1f8c26387aae1c54b198d57066f1825302960f2aadfc54b199956f62a9854d19493e762048f9d09c556e63538528ab67153c6554dff9bfe3c12ad7c67b0d71562e1e783f4aadb1b746f9522d8dbe0de49165555a9d60c1aa92c0ff2a4954ee041827eaa6b123c20c552f8a5611daa92c41f29d71a1c27154c58c2a4422a5dc207083d529e1c294bb21ed526e1bf8294a933185496a54818db61de2a0fc0ff06fa4eee271868706051de630994e886af01449dd41cb8a361de41af8de3041a0d5c0e5941f284f298c2fb9310a83f0d7c290851b0ef208346f1941e83970d7c1ba81cb1c2d3a463e78e90a83f4c741abc37501f20d5c9d181cf03323da60d18f68a8330b541698b3ca81b118498040d781ae4e8aa04c1090fd53e967d2817902ea3fc27d2c00502e63e92957c76b233533866708dc3255e37629f0d3e11f9602ec7de53e1815a02bc85753cf828e2bca7d3c2711f4d43b6517816318793f667ec90ed08fe439a7cdc07500f63e6a90fc691243d4e263098e1ca05b43e42714ed38f821d241fc44db8d761a2426cc4db09b200a2505c683141537867698de11f1e1214816447b8a9e154c23d4f3799123c2c6e44ed79e6e3cfa6f1c37b1dad347e93a8dac94c74e2453185511a3d1f1e05d84410f8d301e0528de3180d4ed603b87c2a64b4c946d153b18aba1564661539fa8721a9c0f353979952154c52640e781ce06429c5c32f04653fce7f9800480c700bc058812f00c54dae0ce905a9f033e0c7c0533180f201d47db4a2d8c2a28b4a6683fe9ca70d0c729532f86aa2562994c687099e13449fc841ea62719ec34285e0a27f1c849184a7d8d8a1b1c89f4a7b86fe29f453d931309c529ee1bf8a6506f628541bb8a41141229c406d85670f0a152c53d932907122a8a994c6e521fe49440af92091546155c991c6970da129f61bf8a65273e0dec50a8377148228245388a7d14560e142a58a7b099a0b4c28d84e1128a3ac43c8879d24a2057c918854494fb0dfc5328a7d099e0f6ca688e0c94fb0dfc5328e0d06fe2a741bf939f0a2e2954532837b142a2824538837715461a5c53e8a9904ca55ec548930b08d617e454f531394ca1334706c54b14f529f62ce82d314822a8c1c48629232a2e243678463108a29ec3ce84cd07924ad23c7c78f0749290e163837f0d8e082c5219242941305ec28393b08e770e143cd938482f705ec7068a0914fa15448b4854d0e7529f6991850706fe4c4c5048e0d0ace1e3441c850702f60dfc8ab854914f94c8e0bd837f26464b3e2a892cea647141c0bd837f2645381e2a68e06a6471424525854d19894c8674782929413141c0bd837f06f62822706c50702f60dec1bf8e0d14114c4e2fd85f514fe09945404e0d8a1a3832746d525074938367068e8d02f60dfc967c5490a9e296277bc54f14bd3a362a88e0d8a0e05ec1bf8e0d1382153449d4e0d86fe05ec28380df14ea381e2a58a5a931728fc5ab80df1315313e10582c72752290ea668de51eed28b651685b6946b048406c4a31948628d42a58a30948715342a98c4e946f30f42fd8c6c945b384410b85be943307ec1048028926728b452183931431205652b85fb152505fe1d287ad0f5e458c4188e0c82f7141c1bb837f0a160dec49986ab102a4e2c0bd8ef9146e05ee9c5837706f60dfc28589330d5620540bf817b262905fe9c5837706f60dfc28589330d5620547038b3c82f73bdc169838902f6159c798878502ee54d20bdc17f02f6566240ad397102a2e645438c81182e4a3c28689d2902b4c84997852b09ca154474688149def381c510493392664e2a6f6ca430aa2320a499c9332761205650a88151455282e06c92069267282c4998a3786ee0dfc9894a0b92661a341bb837f06f628dc6f68b4e9267134c49985410aae4ba2499c15f26d6155c991938b0d1a0ddc1bf837b126615445058ef71bdb0b4c28694e31305282e1bb837b1bda4b3a499c933141628dc77bcf0b24fa4ad2499c54f14623bdc905850d12654c8e1bf850b272e0dfc0af850b06ee0dec286933126460e2492895990f3e44f42b3817f26522a1a9d8c50b273f0dfc98e5397954615446db538b86fe299a387c70f13d94e262a7855315094e161c29548a6d7134c29f81a3258e141295cd2b9283d28b61c4838514594d261c4914ea60b06dca4b52fd8d2a4bee314940aa55b4ab495a4e078d320e4c42086b10aae20bc703879d2a1920561c282d5102a3982541d49109c5273e15682a920f925064a08c7d150606cc4e752f793a2262c0db8942a5d705cca4b52e987122102967cb4f1e162e6a56acad52b714b160af88c4a56b0e2492852aba56a2a3a954c67b0d021a1ca7a529b898a1594276525987262592911c39322a1487e349868d17fd486ea07869f186d48666be8d988e6f12b439b40f79aea0fc468540e981d203dc014520b837644a28e2c69725f53bf634191c4965f125477e4b098dba2cba052c48f01491da63538768844f054411342c3a3760b0a09dc13b161147fe0549554872f0b241cb51f98d4e4f821dbc173076d3ace1a58eb2a34b1abc8d251e988ba210a7c9c0751f25477633e86750bbe1afc35e84510cb903ae1be80eaa3a7))) (q (q (ReplayFast.packedGroup 6 0xb2cb05879715ca4b9c12d92928f2f184c88481a5182601cc0d684730fa5054e67d8959265e2dac0e8837917be0e4c3cb8ae52bb24b9c0af87850ae2064c3c48cc1204a054c4d047978d76480239fc1332bca04cc67d873f14aa1534b018cce8e7f04cc92087968267464c1cf899316be04cc8ab882f105a1e7439f8393117e55242ab961b02c64aec56c81cb132a104c65a85070aa22f4239fd157105a22fc39f961b1dd11cfe28d89350826141c523413396be464c4c9839f14ae25bc65e838305aa295c349851b0a0e268c66181090a9a33442668b09198a1cfc3c88319043a0b2c61e8b6d01be04cc02e824d2616086c0138ccb88e25342662d1631d7630f45b64cbd94ae0b5428d85071346330c758879122c61e7475d954916da057c0b18cd124121624a0b4c3d86ea56325afc39f0f7d264e1cf8cdf0f7e584c4c98b5e97a3057c0b1920919892d7e8ab8841105e20b441c879d2c361eccaa48ee902c630f49828cc493271efc66f9157105e20b43ce961b2a9243b48ab882f0f3a5524416961b254e4b5c0d981630a3626524b7c55119b91bc68c0955c873f1bc48c9896f073d25fe10e861928710e7e4bf9157105a43fcaf78393073e2f44a6f89932c362b661c99157105e1e745af8e8925e220ec0f88ddb15b1264e1c99157105a43fca6f82d50f121a3418a821d220220bcb0d861910021a34665859b0c523c7c4c98cc897a30b548ab882d0f121a341c98315043a440430c882f1002335c2cd86291e3e33544c98eb716c1264e07f866d03e24c4c20f497f99ce2f8466e8cf50d26166c358882f10023c7c4bf8b6d25e22b9c2a48b0919a125fe1bc80ff1be219b21cfc393073d25be378919317a225bc4bf9157105a1e2441786930a3615ec0b888412202127c28382d5062e3a849978cbd133a264c4ad859b09d2385265ec2d50f3a1a4c2098107197a2d742cd9251293a15aa750c999082632e24b7c51b12de0e0c1bc89a303a24cbc5b6960f17a70b540848eb11d421e4406d951697a31bc48c98be112de0e0c420850717a215949208bd29bb709541cb497f870625be165960a8de3337c4b78ddb12fe1bc461f9157117e20b42ae961b18793a9e8c3855d0aca32da378c2d502e243ec89486f11d4e20bc0d881292416458c3ce95a929660df407f93e492ff25bc66f8ddb0a3658344bf84130a0e30eab06c17125af15ec16a90fb117e552c3788ea7105e127c20981070f3a52cc2838ca30a9615aa6edcce718964b5c66e90fb1bb620bc0d881bb0f3a268caa480f502be064c3b5837d15ce4bc45b652d78a36268c16a8ea70212583a75bd1630f3a4b9c5a0902f15b607c412a861306fe4b5a378c2d521f622fcaa591291d4e20bc41c849f0f3a1ecc81794b325120a7c378496f99be464c5f08bd717723adc5ea920b27f625bc2868bd09d6f0e6c66f851b2c1a0d9476392010a0e3adab06cbb917c203fc283932909c64ba4b06855726e2382ab0ec25b24c5586608482d507265874758560397be31242a88cdb2c2a06ccb015193a3262f7c67d9619199e587caf2561b872643fc372961b22a158860849518ac3f0b541c9851b0a0e26846608eb1021258763c88ea90f3a586e2ab92652a91586616a83930a92336c283851b19822684b0bc1090aca3aa2b0acfef0e76571e2ab926582be4822920c4cd11a91e5e67d8ccf0f2e152428d8cda8f2f31245ef89a10f2e33042838cdb037615747f74797872644e43cb9024873f334c9fd8cb90996455c41785490f3a0e7c66346f1816e1bc28c9d19324ca39bcb0a92410bee0e4c87d95c7117d58568c99396ac27295c2a98cb2ac2337ac23094d0ab8f20bc2ab879d2a92057c0b195c6ac1f141c66152658f7e464e0b892650226464c73755c7a4123332932d5c702e2339c5eb919302252ad61628ab524c9582e36f81d1048d37c60f88df0854f0e4c16a868d2a9643ec6ed882f105a20e445f879d0f121ecc24f902f062a4a2405b82a6a3e3211448f51938d320e4c16a85c10d623a9c45f882f105a1e743c4954906da0c5406291930ec246fc8f852bba576331a737cce71cde33e266fd60b19be2ee2b06cbe117be2ee45e98bd10aca4ba2b05c38507122f8289fd13f08e12aee0d98abaac13524481656078aa632c2b02c35f1ee5580e28d89a0ab7b15445b04a45ab7a2912b00c551132d3ade59c8ab32bf607d475b55ffa182294aafec5970c11072e07c81caabf72f7c87e8bd0a75f132c9d7465b8cb6443a8f7c54d199929260d991ee948b29242a58a44abf31464afad5f50aa6154465355f78bee298aafaca4b0a9e2912109c37b09c6555426884cf0426080401450c18aa632ba18dd0171e7e42ec85c8ff9216a00bc18d4fc59962154c52a4a2f945e154c61c4f09abea3c2423e84791f893c2686084851f9137fe6ff8f0908f2121478355f59f96433423f90c2abe70a7c83e55f1834a091aaecd5d90dd1570e658854b199d32a6ae18ca8abdf2f542a78bceabdb1464af055eb9872153c61f4fed870a06ec7f69024a56f4adc3cf55e9a8ee0ceaaf3ccaf0a9e3362ad9d5b319a95796658854f19b5578e5b0854f16b557869e58cd2abb357645b555df849e577602380729bd3068c6f44e5381fe394aaedd3dd1a891fc634187f0abb307d457255d78e4e3f940cc55d39fca0a3412655cb994e) (ReplayFast.packedGroup 6 0x342246dc6a90d2243f441687e11dd21a248978cc5266d04de22d902c81e304dc07888db0bf657aa46dca5118f1143e62585fb191903c62878383069e08bc9fb807101e237b498a93fb0aa228ca46cc551148d04de2878383069e1aa4117813702a2051c036833b08424644a3b45af85be0cde1cc83368a1f0d3c117811982320cd2212c34f045e1aa446d43a78efa0af209bc22f2b46093c15981f1074d03c6354819f02320cec0ae80f128ed039e3578137084a044c28780e68a47152c6c440e781ce10942f685f71b4e1abc2a7912c89db0ff40144425826e141c27681370d56039c2fd86af045e0d248fc8993084a39bc95c868d0a46455c744882f105a07c42d795df2a09148e1a4822f07325172276c0e70bee17ec2768cd9188e039c2fd86af1cde04dc2fb850d2416267a276c509026f13b409b86af1d4113b607385f7026e17ec6678523045e1aa407385f70bf61abc46c83491bb639bc95c899309da460466648db85b2046419d452391b6039c2fb942f0bf6148c6ed94e5133d37c6065816e89db131435490ed0aca1a142764523826e236c11780e70bee17ec29191931dfa47ba6edc517026d236e6ed80e70bee04dc6f888da9bb704dc07388d90bee17ec667c517197d236666788d891b7145c95548d9826e039c357954111b2145c95c48d9826e039c2fb85fb0d5e145c73788db11b2311c4cf80e181c244a265ad16305a62d042d7882481c343f441c87b3105a43fc41791630d2245a45a08f0b07124a2465a80e101ba07cc2b486cf00d2131c3754ccf8a3604da65acb410b5e541a09bc0e70bda17dc09b8ccf1b4d04de35781370a52039c2fb85fb026e3364357822f197e39bc1a78296826f039c2fb851f1bb61aa411793f71c2635544e88691026e0d244c994e5172d04de34885f713a217ec63f90fd036620dc41c92970e021ecc1d28383054632d41a18b9701be179c09b81f703ea449a709c5511bb50d061a092cc9bb7039c2fb822f1bb645941a49213150a0a5c53749798d0e51dc2f0c4051c2513b634686a9299e1784206861909da25e48b552138c7e3e628b2cddb01ce17dc28f9165150a250c9058a3ea2cb039c2fb9157105a43fc7cc8619290e31fc8e28c649f3308bc35492950bc21a0c897844d09c5376e07395f701ce17dcaa08db51ae22ed4a9080db198a4f6265cd383172d29362a78d0481cf039c2838a4d1f321abc6ed8cb9151d3e665268dc91f3229346af916513b61aa43488ddb151e039c28b822f069253945d082d9132643b48c08d809f3329348b289db1912376c5478d5f1f3237228cfc0ef00513bf677e94d0a3271cb4663c63f0bc529362f88a4d1bb62a2c3578cb98aa644aa5e8ca770a962972526c5fd01ce293428b8cb8949b1a445e886a90bfa376c07386af045e0d248b285171cde29344cc94e516c60b644c9918121da331a8c0c6bb1dfa53028b2c51b01cd43b62b284c5066e0cec1c1810527f93cde34185e09dd31aa426186830d0e533c19f840d020a13c2725cb411c964a22750c5170225376e75086af1bb6044a75bc15f2a213a860738df11d4255045d0822f1abe43f441690ff1dd236046ed8efd1d6d3ba687f8dc90aca3cda75bcc891b923cdc96292ac9d43039c5e88df186f207441a486df07320f125e8c5fd0d5e376c7378bd11881376e28b80e697a30e245e840e781ce27d428480e71a9e4c446cf85f11b3655045c889f521fa20bc8b1856701b6331468c4d478462533a662c6bb099a4664271840507fa532a4cad5df09c5039e07383b38a9e34a2073d3111ca61abc66280e7069226542fe86af045e0ecc2128e6f16c60b4c9b78e890a92036c0f88cc72bbe3bf427144258c7e10921d9c22f01ce0d242fe93110d5e0ecc737829719710ece11783490766358c5c1868d22d23a242a480db03e2350c12784cd19a3116c27143b38766501a14bc6a90abe4584420861907060a5a1d9c2d30d224fdc11786a906f20d243589167105e036c8b18b4103e25514127806f28ee0cdc19d83b30346064a4cac0e726221abc66281cf069633442fe89950a3e2d8a668c22f0d5204748b680f100da05724cac22f0d521abc66881f1049e01c4737899519713346aa88e891ac526569fd8995070618649898d4681cf039c667c6af198b153c8954cbda2aa138a56cc1052b2118862a789aa874f18841d140e78bfa039c1a78cbd261a0e9c528c54f18a50e9e1c483a681cf17f40738cbd196a0e0c5288ad9074e30f265ec6af1cde31049058998996b08bc354833728924fdca3b806f2b46093c50c82cc81cf08bc35480e71a8e08bc98986190bfa1abc28f8e6f290e3102073c5fd26221abc1c180e71cde2f4462040e7845e4fdc03895a3049e067c0d282cd2426039c50c4c3d83760e943d7883121fa14246b143a7874e06ec56c4bd1a2ae20e43d9910116bf19241d143a7a202455c32483a695b3277c9fd9101137218642124a51991a29448b2842494a332349fd8c6093270b6409c899301920cea4faccd30bfa367a4cac55f22c1264e9fc878692df32b42a98a5092b34d5c66b48bf93ea154c56b47978252467a0a9d19302662f7c39f815319f6339452a854d199e2c2457284cd19e6096c81787a10f5258420a9c1332bca1cfc1bc91930dba04cc5ef8cfb072633940e8932f16d6054c667851b19e6)) (q (ReplayFast.packedGroup 6 0x242c50585f516c626cc56e4a0b96322e744d9d15710721ecc417879d07123a248479288933703840dc80f10a2e235c2fa939691af2a2c2a98d2481c306e432c80f11366394c28d8a0b0a2e17b443785fb19de235c6218cbb133603845b24a0b8a0e06e24d9c5fb0bda06e4078851712c3293c2a98caa921732142fa8c40900b17ec92546358a9e34920dcc65901ce191431a890b0bea25846d18c7919a626cc7298b911416272c2848d4f21fa20bc41c879d0f660e2474491292512440441d81b90c522012505c63512c2242c2fa851f19a5258631a8961261d26ce31a931092c33be431a865914a1242e31a80f11b7e03c432c8c851b36482c4eb838927f614346ad475b93662a0231ac9610bda196407880e7141631ec6d589cd0d1a0e24485886f0c8a44a497491010d6206e42ab849f105e20e43ce87b325120a94595918b0eb6346c31a854b1fbe49946bb4a0b81e2285c2f68a0a942f3be432c80f10bda153c62a4a0b8a9e34d24dfc54f1a0526ce2a98d1a9327154477b49618a3e03c42f685fb19de03c42fd85ed19aa17ec2f680f10cb23be4621494786920b2c0e681108cb3196407886428cb30e6432c48db89961412420cce70bea36fa41bd3251ae920560ce83348cb30d2432c47f1838e0de40b586f089a7134c7bd47ef88ee1c0601382668cb3039c16586dd0786197a2e8c6dd06f2071c123865723ba19622d7c4cd29a115dea80861922020e0c0e695368ab71aec26686888a1f44041c48c508a07463416144ef8d8e522a210cb7f0a9e2e6a1c5c683225e0efa14dd0f92911089636394b482ff282414d415d8fde001a098d3110bf657d208ec101233d041680e812d1e8903c635480e7045e03c48fc810506920b2c12595a3008a51dc19b410581e20474aa08105026224e4036815d0fe2482c418415d92b617ec4b04105820a04c408e850f01e21aa411784ef02ba4c4c2f1822509fe0cfc1c188410aba449451b415d823a13bc0789157105a43fc30c91612aee155c2bb8a36820b0414098c50701e1041607380f100da047417286a9045e191408294392626178c34185a90262455c41c87b309fe0cfc1c1884122020e941d1849f056602dc152817f229e06cc1c585fb1496234c468815c87170acc2d486830c8a24244838a7f02bb462c897826f09c637e40ae417f9d4605fc4cb42258aae140ca89417f8bf6272a098c11d026a03c40368131037608bc08285e328721a0c98986a909fe0cfc1c1817f01b6037c2718815033e0694a6e8a0a82bb1984186824c820b0e2c078822f02ba041411784f9084105762e0822f01e247e408e813500da04c40dd822502ba16ba112c4e5061601ac091819f034a38d47358e4f0ab63f8c8d582248b5f132c2e894508aef08bc8fc857588e2382a0aec15d266d0d3e02993a082bb08bc8928420823b142407841058aea15dc8f0406d845e1aa408e834f22da5174036824f033e013c0ae40f181ce041407885af2a821c043f8d40116a11c062d780f12a821c0441845af81ce041407885af0a1e08bc3f8842522ae20b43f090ff106e1a34354910126c20e0c51b8ee90a7e150439681a329f51fc62ab842522c11c06a4384258c3210922d7c0f1084a1864a4380f10e0243f4417881122c6039c07884250c3216bc2fd8cf527aa2d0412d81f108d62b9a2d7d0fd105e20448b187f1084a18641178dc52a422d0406d81f109c611ac6f38b21299e096cafe4425845e1aa48bb93131a8a178a14bc2c7271103c607381050a2e03c2082c34905963dccaa295a3020a39f41658eb2820b01141a4822f0d524fdc4c985af043503c635781050a520414078822f069e109441888db052e24e65b085fb1721236e5ae85fb170520c65b685fb1749041607888db020a55045a7822f10622d3246dc0f1020a251caa08a06820b03c408295411735041607881052a82285a082d3f70d5255044bc8549171e1aec2668cc5225e1a22078c22f01e2041428784ef106220de63085fb187513be63c85fb187d0416078810509de318462f8c6322ae15444178a3310223e6430c9161283a155c7438c5c89df0414078883718f231f48ab882f105a204498a93f7045e1aa47cc89790c3213bc8b0941d18d6155c7434837845e20c2082d46701e303c435781050a5120c68ab882d0fc243fc34693fb238a157c1c188308e03358c2fd8cc2826b368c2fd8cdc8263277c2fd89a2820b03c4073813522ae20e43d98105070644041d1861905664a542288660820b455c41b87010d1a08bc4a3810511b629a44db80df29c606cc09882cf15b1236e49c9128820b455c41687e121fe1a3446d958507161a3487f87e111b608bc354929526261034ac884ef020a068c27984f10aae19c490494e314e9251e1c58f9891b708bc8e2855f1063186494a9313081a564408284f2826b03c409a838311b62bbc0bf83a50f5e20c487e89bf01be29ca46dc38311b6251c6ac8db121fa3e644178619102250740d684611c164cda4a3c947137e06ec0bf80db0a9233146a64947a1fa20e43d9914f0a9e26ca46dcda3187a277a09ad3f701e208bc523805d00de51dcac8810511b62bbc66790fd106e1c0409a89d50aa2251a523c0f111b62bbc5238ccf9ab215445394a47845e1a4487e9297105e0acc8b1954f0499236e9fb822f12f201ac46d8d590a9e) (ReplayFast.packedGroup 6 0x1ac414c882d1fca1e24128821d05aa0c5253bcd850ab2358a3dcc7b9026129760fd820904da023c14c47b989761f5a098c7b902624a0c50fd3ab0c221b6c8de86af29b607c4283865d0c324dc428d8a5d143e32941b3942a943f01b450f806d0aa615345f24a5d899a561c0b447b982624eac10786af0262536c9d581f114ba1ee24d5c551135529ae1b38a0694bb46f49b885ae9357154c5f34131826217ec4d5806d14ba29ac63085c1054d29ae34986b1105e1e745118c8c94bb2af460e8c230d1a1ac441788390f3a1ecc5c780ff06fa2f0c6118ad5074a4d647ef4a23959e0c9464349ff9786303c611920b12e926ae09888270a3617ec51189ab13fe2a3462e8a38935729742a989ab256234b252ec55318a5209e2fd931082d3133489f8544826342b42fd81690d261ac4417879d02622aac5088325106104c60b48131104e24e616586930d6220b43c4960b07064e6410e8367267607c406d824d233625aa413c5fb104e501c49c4827826205a434983790bf61abc99d80db27e614a426584e3271e057c41393cd1b39209e34986b1105e1e741b9882682d304c42fd806d157a0b2c52e960b070605a43468c2282d32cfc60e86b1105e1e740b44a5d80da17ec506cc0f0a9e2fa2098c5fb144604c450682cb0dba29743638cc294bb1a4c99d80db0a0e1ac4416878906ce07c4168851b198a2974535893d0a963ac40848a7707060c6448683c7043a1c9c1264cc58d26543c2a989aa99871a4c36e865f0c3232f4a8785530a3626aa590cca5164132f65498ca587264402511c5fb00da288c2a98be898cb0e34a099117123d318e6d68c7f182a3174589407d82be01f4aae465d8cbe08d432e95570bc531866468dc51642317612d93d0971f2e3c6114c47840e0d6c7ca92a90601310e03686af026617f46708c1f163a30ee87d914106492e9e05b8756971f2f0c59f89b315792dde11c824506752d2e5a7854f16952da627080ed104508c62d08bbf0b6e4d7411880e095c717d42f88ae296b74b2c1264a43948646725a6cc430be2311a576cc3b0bfa3192507c5a122160f649ae45478a8e0ea23f4c54f0a9232942fe8d128a8f152c58340e98b42517c265919901c24eb43f4822f23f1038620080e880db03840368547141e100c2ba899b15da17c428b8b2b9726153c5bb4aed81c2283c201857500da151c5bd851715bb153c5cb4a0f8a8e01b40708a0f13361e92507c20f141d1e963d285f127011e965b485f5174d15d610787a48a8f01b4070854715ba15d4201899b0a2e4694358882d21fe17c45768b2b0a9e152ca8f8d76965734bc69a8d1b0abe4db2576cd030a9e145c6a84a8b9516153c2a9851715012a2e52f85510a2e346a2bacadd0a8e17f42f880e115161004a258cbb19de455c41690ff19de33a4908936d26c2155c2ba8cc895172b742a385fd0be22a2c65d91a519de48448b085652a3e33224d6c55313592b762a385fd0be201b4070899b0a1233bc56e8409080232aca3b8aed169a33242a4850719a92bb62a98a4e8a8f01b457680e10806151c595942f0d622d6c69b854f0a2e36b25adc82f105a1674a824b2b95da03842018b2a95db151c0368b5b171e2a2c0368dcd1baa03846989157105e154c54b879d080210242a58d89099a52547088a172b022bb45928c3d82be0dca5c7c54700da2cac5adc5f519e232fc67c862922ae458441785570aca20446668e0b08c24b6a595c06d0a8e50bc5458d310a96547c6c445478a1201b40708b2b0bea1a3c2a38409080232bca3b90c114a62d34adf4b2b951601b40708b2b0812100469894770aa62a5c2918b4d9de61694a654b2b80da2a2c6ea8add8d1a151e265854709c52b662a98d30951701b44cd80e094e71b7c88344d989b214fa528c3830add291e1079574946f0d24162922c941f283c36395749467153c6984a17842207fc014499b8c7e4d923d2c5bb0f4a168c2d2811c8f73281c74493368b731ee442586d08537168435485b9275a1afc204840126be0a6a3f4c5b70d7e32f2074c5a108120a6a036c06d0a2e03a2281c37d1c6103a60708611030e03a435794db011e0b1c521923e823f1fa41a240e981c201b435794db0c22283c4cd8bbf0a06195499690f9238600a4a3b86db01d2047c32180d90cbe0694a3040e98db611c407494ed0c86197c1c08235231a38c24cdc6110a0616e433e83811c61251e5ad855314091fa65df85b70d0619f433b8cbc8a070e644a341178a06029a036c0e10c2201b499687e9003a100c87c938d00da03843088403222a1fa400e932d21f2285c08b899b09c5285e03680e11c8618443f494f90806007499690f929fa19dc9d494750a1246940f89115034a036406d85e7140d0d2e8e6824c82330d2c1cc8118941f4cb41a182d9041e16e418285a30239282e49f81b3036e2732036c0e10d5e536cafa806d01c21abca6d89938bea264c3ad499b8192040c02783449083388414c43458b7e16e40dcc4091c210506165956c80db1abc07094db0c2246f49d5806d0a52014c2d086a9177e4d74a3b8231053600a487c80e9068a0502036c0e1237a4eac02985a10c2201b45df84cb296211dca4486bd291a01cc117918c81e3283c2a98b7681cf154c62a40e18372145c07380f10372038432cc2c70c2651ca070c0f10cb203844cd8e531082)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b446b8611177e061ca3c9175026a154c5128a951402317451d41359a5e26545f540f1826201b435780f1026a054c41886930c6a185410595810cfa0d141bf86b1105e20e43ce87b325aa148c7788b4c8c6b04c409a87a501e220c4349806d0d5e054c1a28523121617c45718cf1195e152c66684cd0c6a141c3cc8cbe921704c4078813500da1abc0a983450a461e94418869319d22b7c655854b1992133431a850719761e6687e933b105e036c3ce8c3d1ca118d65df932d030e532a291d5b30be2579a1a2c13501e205a6098890b2bfe154c2f88caa826b04c409a80f116ca17b45b186af29b604d40788946826b04d435794db02d104d609a8c4f02d303c44a1413581e20d142918611026a0b4431a86db117e25bc522859d2af2146c0b4838102be2ba430c8eac8c6b03c4afa413581e204d2291c3450bda03c49cb434581e204c44b040f182621abc2fd85f5068a1e945ce94db0bea03c21a2c5f50bfa17ec09886351b761e6469889390c2a082c5df8345292a148a49cc5fd0bea04c45928dcd00da309c49c8c5d192124e62fe85f5026201b46138dcd164a28cc6d3869303a20de450947998bfa17d431a865982622b6454b463582621e6449c86590bea17ec35794db0c6924e63cc86af29b61e644c985f50bf604c40368c1b0fd217d42fd806d1272306a4c9c7990d5e536c4c949ad8a96153c6bb499595e2317462a49938bea17ec09886358c6a20123ccc799189e26523ccc131132a264c50f85f5026226b452f86db0c220d9c2a581f114f21e641c09578935b146c09886932a1e26b250fc5f500da28942a98bea932704c44c94995826217ec2fa88d692b7210414a490b949e17c4529483180da2f642f88bdc8fd317d42fd8131163236e462e890a826304c41328830826304c403686af02a62a3c3f4820f15d91fa60368aa10d5e1fa40988153155a146c1b285a119be0e6c4ad8679099e13349ae9433286a441412d909292b7287c098806d0d5e2a8455687e90a36256c66f83650d2646241b38c3b01b607c410e8994955b141c3f44a1f8fd204c455086af00da287c5598bdd17720ae428395fb10721ecc66f83a28fd304c4550806d143e578caf787e90d261ac41b3882f105a20e43ce961b0f66312ca538ae6840b081487c4a8f954204c40368a1f151e141caa98aad117e28bc4b795ff05723194b094aa1826201b4357815314fa2a82576d47127592a8659f813100da2bb4283851b16021abc0a98aa112b7256ca188b6d2c322d723f4c7e92b952cfe098806d0d5e287c5768b0106f22cfc1d98528967f1abc0a995e309961a4c2d0933b06ce036c0f884e322f64e3c35f932701aa0b8c31f939e96032bb4098806d2bde2ce40e88ab317b60de45f0868d14250ece1af83b295db04c4b098131155a291434986b12c3620b2556c1310269287e41893ab041e20c450f86af1062536c547c1312be9250e0368132906301b409881338d5e04ca09ac06d0f7d04c64a18265128604d409885fd0bf601b460f8831191243ec41687890a36276c283910f1abd20c60368c1f285a0ddc36f82c5106257045d0950f151e0744b0583830a0e2f4c6af4313843a0c4a4a1c06d128617f409885fb14522cfc35781350a360d94a168b570a0e2bb45c78a1116022ab25c7c6b1105a1e24168836703e24eb4aef821d06320c54084826096af2b0c5e48b43136630d259fc5a1041e15d48bd8b1d88121004363946328f2047411681ef84d207ba580cc5d16ad2bb65768b0118ba35aa514cdc1183e2c7462e8c88928717f409885fb167e29f40988135128617ec2fe8b3f171e28a261dcea527312e3e5508a11155a30ec5da4aa183a20de48c4836701b607c40cc85d7275928a62fe8131026a250c1bc81d100da50b46168ac31686284e8b486b101b620bc0c9879d1879250e5c78a7d026217f409a806d0a3628a45098507188629bc4a184131541310e34985532a1e26ba514cbed0aa628a2509cb7b0aa6284a5c7c5fd026217ec59fcc431b9120c628d89da826b04d41328830955751c42ba4a7d8aea38cc8ba89f588020b6c08e4831826217f4036942d10622c4c60a8dad1b6a096c3589141205d20c6036877900da50b4358854f0fd220b4b0d8d3c8ef3153c5f64577841e22021d9c37901ea073c0cc8f69032504d609885fd0bf60ecc4fa41318262099409881350db6184c2fd806d0d5e15dc1cd8ad5058e197c30c877914fa146c73e8365220212d461188312402331465e4a7d8db601b41cd82c70ef21abc28d8a7c8ef31de47ca9255014d29f653e83651eee08b412545778c262c241648ef108e6029c0d691bb034a146c7f287d30aee361209ac13104ca04c409a8207026204d41bd8613058e3e54623829d239a3f941264a939e0645f47aa84411ebd2a36a3d8f45087e432253ec3650f733f94129413582621ee4163806d0bf61abc56a839b151a487c358882f22c62a4c0f881fb041243e409a934b14fa18648808c230cca20c253ec6612aae178c11b8239216a10fc79f4135952601b456a82c70c2604d4880861914fa2972549c06d243e1ac441c87b3105e1e7456a8613152618648808c8d184604d41bf92d495270b1ca1f413580da323409a8a9324c2308a546c5fb02621ee416386130d5e01b40bd84cb0d4e0e6c56a850d06ca27fc763869329ea) (q (ReplayFast.packedGroup 6 0xa5e2a48a5a83f703c428b81ae83bb154453741af80c2298a0bdc40329e1057633c900b21f104c64ef8975071a2612066d42700c303c409880cd06f6018407f8213080a0ff4103946280c301b409880610f4a033603081310c2603c403686af058e03343eb95a1103a08240fd90f90a3e0d940ae817b01da138c22d81dc82f703c409880cd2b42184c16386af00da01843eb881d03f6198413682990cce1164104815d21f24e540f886190d7a0a5c50c82e307fa142481686ad01b60624358875b0d1220bc3cc8e9b22c64a8c99e40cd8262018406686432a01033609882c700c2184c078806d0d5e03341bf881d0a3e0d9422e81dc819b03c409882c700c2184c03686af189e033410481fb21f206bc360817b07160efc89d86ad019d06be09886af00da03c43098061058e2974066415d84da256a066c81d2afa43d41498233003e1d12030c131058e184c03095a10c6a03341038f950d9a4aa4a5d8258819b04c407880612b420b1c33086350c32184c3eb829729ee170403686af0fd207c410481fb21f2147c1b28509243e3884066815d04a2116c90f90f90736138c06d894b031a06240d786b10aae20bc8b084210bce19bc3388f1f168d0336357851f06ca0e6c16782e3019a034406a9447205a11341f6845b0d620c6c4178ad51002458c73982e7142110868b384208717147c081802907fa40b2030c131058e184c078806109b60ddc7b996050dba0e5c1c591070ba219d4a3580ed0fca1b3411b93f514310e5e1bb82c70c260e5c291826c80c30dec03044db81e204c414b86af058e184c036884106fe1424402838b0fd2487c0f881fb21f20efc06d80ed14320b8c21183fd07d611cc35884db105a042c2a785e71676586c5bf484180da04c41cd80f1052e1abc42082091c4207ec87c863502f60efc28f81d302061c844a580cb08e206bc2d7857890830b1cabe822d1eee096428f836504a5114e959883680c3184c16382071f2a1b348e684530bc6018432994e888b30b1c30982650416490c8ce881d21ea1f5c22c824c903b55f487a8294900b0dfc045881c8f4b0b1c309837b0f4a3e523f4d1cf2af91e9687a820716b51d6e3f491008d9b473c1264635858e184c8dc4547853207ec1364523803e07eca7f439786ee184c420839688f72b1cab441878b3a3ab2098c0f108f604c430894fd0806061c341938d1c21143e366855d24e504c6078851708f604c4291879901e2143c418930f0c6a17b43d2452381e2145c23d813101e21d6c3f488d7100a455c880882f105a18643ce90ff0f12242c2918a230a8e22fa485c37d01fe1a3499483bf09c6198420283fd0482518a46bc51f01e11d6e23d813101e21d6c4189157105e1e7429188bf11ae2c843148b1a91af455c417879d105a0c94b0d8d111b3922fe58c83251b71148e2f685230752153c5884523a2ae20bc3ce9163064a148a3adc06d01e21d6c418854f07522cec7458be890630d54346450f8f3201b428785ed1652374462e8c94900b01b44ff875b0bda3be45e2475b80da1d6a3f4c06d15aa17b4563447b88f61efe28b80f08f4b36fc9788baa8f3301b461185ed185511ee23d8a668eb730442f68c0e88f703c4036847b080615d49d481f114d604d223dc13108f601b49889317026a17b498c875a88f704c41ce931108f617b468d855114bd151e1c692990c5217149cc8a108a1f31846114313859625f20eec1dd04a104c60788517026203c4189837d01fe143c99484e3080a0ff4a3193f9292a4cda287c13101e20c4c07f854706fa4ca41df84e3080a0ff4226946325ca4fe430c94950a1d1a3607f837d283e0c0c32cc40507fa51e22a3c13106260d541be9538862703c4a7c85c100da0c4c2a3930f266e18d42668509243e1ac441791630f3a2044291825b1bd611842a2815f1bee0dc4a578b4a8a8f03c4036851f0a8e2d2c1538ef91679151e8ab882d21fe20bc3ce868d00da196455883a90da249442a7855702be48242a346599d12455c417879d03ea26cc51189fe862704c418987f1266d18d657b854f162d0c4e03680f102624fcc284921f0d6220b43f0882f059653e418986610fe22dc48b480db077e130c65a93531a9e4ce46ba913913950c4e1bc86dd0c320c4a2fac38518b5148e50881f5168105a62f192c702d10c8e0d68504862744040e38e4682d314fc33c8f36826303c428b8a67026203c498b806d026a147c98c816912760e3434685090d620c8caa58a69105a114430c81090f120c4c2f14169a632154c95889a8826b26ac09a4131a15a03c4a7c80f10262145c5034135943a153c5104131826203c4036813502d2145c988416981e2145c97883a90a9e27f209aca1d0a9e145c510413181e2154c1d481310a2e4bc498841318aa61544078806d0a2e2f9a078c131026a03c4357811302d20e7e1078aaa82d304d40b48131026a03c43578113041e2aac2fe81350bea196209ac523026a03c403686af0f320e7a291c13101e2148c09a8635041e539c34291750f4a25bc5178c5d117d1e9603681350f7d18d609a813112c217b49cb4135826203c429181350c6a1e66308820f01d6539c34280fa8c6b03c40988523026a17d42fd806d183634942a78805265e1fa2291c06d068b0dec3098f95040e0b1c87a829d049a092c1ad8fe4826b17d42fd80f10262) (ReplayFast.packedGroup 6 0xc4a474c8e920b524d6b0089348c0b3ed47e986051fa90cde16c86a9066d26ae753918727623372002c02f005a00124c9d211132524f6119825091b33cec13a8f32838702c40e146ed9ece3d8c3028f3c8c8f08dc9ae461b927a111c2208f408bab17542fc8d611b0615946e545d59ade36542b28dde89b739f4039810106110fae23983ea88b3072c29441dd8a32077428c93e30c72072c1a684592422136c46c8cb689b70d6426d90210c36380c0d085d48c3706b42ead0d5085e13ac865445999b233e44cf8bdd212e32fa0eec1dd27c618e40e58359069a136c9f18375085e3b1433d8301060639f4270861a883f1bb432341dd883e07746aa441f839611649f183590baa380c0d0842f033609a40ce9209083e1e1c16c86a528e917560e5845927c60d641a68269034a072c26d81ad241210bc20fc5d5083d169e34285a70b52265608e83028bab17540849011203610544ca45d5984e1754561499584b62c9230dcee1132a186c30e8d6913ca04246154995a03210dc80d499399d633e24b7c109182d25862538d3a928f12e486946479aaa36d42b286468ddb4f6c376864691d3110c82b436786ce147454e8517128d0d9e1b388e914fa33824a3c5511b5d250e2a68d90927f4d546d7493d9e8a111486148e98a32298210ac21511d124ee9078cf486cf326428c836692731a841ae86b8926f1aec899490b9c2251dc77a48e7881203f4486482f935a343c2a48d1a852f20bc14b85510a9a342a472c8e50aa627ea472c9f70a9a2baa46bc4cd103a0f6c2a248bf9cba481ca444841a56a4bac2b34839945a536a417c5530a96153c53a482d9c22539a3e2d5bd1409080610087c4903b1334a4948058d765202400c39b1d8d1fa62d093268fc306cc37d47bf81fa03b470847b9a6f64d6a3d2c9551c590ffe107861507fe03aa07dc611222903ae07d80ea87ab4ca41ea47999276153c49b47798c2a082c16091d92726168c07e94d88edb0874aef4761977e10b214bc29714b11d7e309837b1c620e6c3add1cb014d1bee51f81bb1509039e49f8a0b01cd0856200840909c20852278c4f1258648f463c46918d22486a358c6972535072e1ba81ca8d270094a4a467180ee3e6a337c6c10d7e530a31ac0c7154d188602c86fa8bcf015473244a3815a128a03fc07b00fd174634f95648b970acc6cb459f816e573a2bbcbe30a9e2fd22bac94b1bd1148e166825289e328e449e81bb14fd072e1aa85770395136e4a5812505ba389a22cc3551bc6040416284db239a1162276c1b31dcd136e10380730491135623885ae87170e2c36195c089a31b34263cfe50539116610387b91db10a9e34384d1099e4fe4182413594ce04d41539316883f27142a489d08753549432c841e86770b643548343045e0cec09084d527f10d9e51e855118f90b3e10680510611086608e93f9061107fe37093c682170d541ba868709a2133ca0a40f18dc255e206bc6bf0d12033c06b40cda976549477582db080a13b2030c0f10a2e033403085f100da042c0d7cc110a9e2faa085c21901e2100c9d681f106360b3ca7b86bf0b42033403681af03fe43e481680db01da0b8c344868b0216179c2a78b3a8637116410cc0f10a2e018406685f700da2832066c0f10a3e03320b2d3531a3103363df80cd00c217c42fb82190636059431089ca82cb1a4c358882d06ce153c6808d2716ea239c472816486cf1a4c358882d1722241c4848d9d1a9e05961688367231200ec06e81648637142407842198f7e1a4c078821901fe0df4358882f0f3a20c499484e3080a0ff4a3c946329764fe49c7949502be4e1462842198f7e01842fb80cd2621081630e91c482cb1e240848eb10632075c15681650ec21b9c2cf84c70ded033607887bf040a1164066851f29ee142420193ad03e21afc2d0806d06ce2dc4266890d01da07fc17186890216153c4ae8b6f08262dfa102c0f100c217c43df845908060864595406181e2147c03041fb8d861b1414a406180c201b43df84db01e214240fd80610f7e1a4c2918cb906360ea403686930a461abc1b2836703e20b4435888390f6620b43c4806102120c6410e82050a9e315c12581bb2539081634986b1105a1e243df8061221e31fa0fdc0610f7e1a4c2918cb9063608140fd83a993a2153c4d742059b5a153c69b41fb8d261ac4416878905a2042418c821d06ce07c48c480db0fc220bc8b1820500c207ec8ad84e31c2a13c433c86830b96166c20685e51b750c6e5268d5483f70b44349820500c203c40848319043a07ec2a78d2925e20ea422d952283f71a4c10287bf03f601840788d9f06364bc40858b13058a0b446d6859b07da10141fe892103e2113422d900b049a00a410e9495063235ec3c884c51049148e07881fb00c21efc07f82050d6220bc400837d00da4ca441884e307da10141fe946327f207c4103949518c628a47398d10840b1efc030806d040a136e3bc8c14840b07ec0788403040a01843df8cb9043346241b380db03e2138c34185ba840b03fca9284e3043208121ffc68505b60b741ff93c088b303c4210c4030ae90efe0d4819d07890e2e1aa8375040e0b1472092a905290b3e3df80cc84232f442a9959c835f08443b640cd940e06bc2f880f1059e033218dcd9f0bda369a167ca8b080601b49d6954d0269006e00d875f07f1))) (q (ReplayFast.packedGroup 6 0x209e07188270a424c72440d22f29a1209e0718881041e042c357851f104e1cfa4a7c2610736074c2bc89b5129e4194852825b12811e662bc8798932b06d40d98c8088a7114c6c285491b4506de4e981b71319038e0718517127b147450045fb9bae36a42af8d6689eb10ec21b90d8894b24ec85e41dd83ba26b21f5cd3b1a0e2fbc57a8d3f18b20ae4acd40e389b6038a184c55312890856a378f81217907762fe85fb13b5038e0ee8de31c821a1c08580e30a320854270873f0612163c0cd85890a820cf403084730f0d0c26085875f0a32378c283894b042a0e6c030946f1efe26b2181c061138d0776071810b0a0e14640ee830906064eec0fe820f041a1a1c16e94a50e7e0494a68830187360c04a3783678586271a180c5fb0421077607185190a0e042c1cd84df09c2252c1f5858f033616248ef85910eb61504030826928de0774761820f275a0b34180893d04910776030873f135e1cb41b389c703ba28721f5c0e30a32141c08580610736252ca378f7f06a90f8621783ea81c7038c6f18e4105b6047408084db29de042c1cd82dd042a1384252850b024a24d427a8a8d07c216bc2bc8995136a098487290db08863d424cacde302020854252850b1c82042c0e982dd024a24d454683e10b5e15e451f44f589b653bc25c44a59c820b6c103810b0a521cfc5198427143d038e252806101c60c0c33d91592639038e526820d012a12ec52681fd041a265487c806109b60bdc012810b14b224d454683e107ca038c34484f514a610ba52cc125149f142c98e4a4d894a0c0433d91591401129626d84a48f33143c85d44a5949a07f41068995004a43e4107810b03a6293c2528f15012a1e6448694a529a11296526820f094a19d452981130d664f1a529c6a12b71129652682f70216083c0fe820d149e24d44ca839b094a11945d88a1e894b24cc2a68551094a0f9c2d793b32669293e4ca80250736049428586e10eb64f1a526c4db149924d61cd81d319be3dfc49a4a4d84a6042c1664a3f87363d1c7bf841f0bf22b5251ec47b0bde2b52474c8e91e4d1e66130839b03a605bc74a87989473282c4c34a33846652a250fc4b91519284e6d7855f1ad920de7c090d4902b34fc2a98aa28a1f143c20f47879e120dd6532854d1a290d564a285531361042e08585170395077650f8f090212341a085c3550216072c1ba83030d0e1964271410b86ea0d5408581dd07324be20eec0ff03b90cde40a811083bb072c28e84e106aa042c0ee8337142608341078207012a0e643c38335046a04445178a63262217ac4174787834606ac904847300da44ac45690ce82170dd41aa953902150fa616a832384b618a45c4421983520c8a085c83703ba042c0e5851d0d5a03bc1ba8a1303fa0d5410c82f70f0e156c1f485ae945f066c0d0920882170d5476d810b00c228cc08881a5035a28ba519c19b034228be9049342932734cc2a98a98906336842a88a908217072c418810a906f20c40e5410b942607f4106835506ea042c4ca450f906e143c2f592b314ed143e2878d8d0ab235a241bc9930bd620da4c9c50f1b55042e50981cb0a12147408582f7048645344c9842313020f9435680e30d11264e1fe8243132522b66be88ad243215646b94a13839620c45094a298a92362a509c355226219ec7628a0180c24c724c9c4bf08bd1e1e531931d0be220ba0eec50903970d543c381cb1cfa07723c3c1dd06ea210c18445a7834e236a161ced7202d07760ee82c286772c7c2fc8b3083bb141c0ee42c386aa12d419d40e3814e1c7c161823501c50cee0ee850b0b4e0dd452390ad02261e1c19d81dc8b4f169c28581dc8b4f264c1ba83550b4e07f4106899507b242b410784b91401169e2d38355142528962708a9293270d542d390ad1426083c25c8992942744c4127893d85b608ca2d3c35503ba0dd449e84270b4e4c9c16e82db043124f649e835503ba0dd42d3932705ba0b6c10c8021142608d4ab54a1386ea0d5485684b9061213849d68992927b42b41aa81dd06ea284c18481fd127a0dd4184820d060651e4511c63f0ed1284e509835505ee094a509c0ef02020d540ee837506024ebc0fe893c941b582c38a863f24ad27d627c9124936747ac25c48d991b23c124d7c9b3135e10e422190dc936743647a5843d21ad11660d688da871706b4702435992763df20eec1dd08b20d641c5941e88b307741ba835508b207442b780ff28d1267e67b8cb10956336a0eec35503b9265e4cf89910956265a4d7cf4d086a3d3a0eec1cb06ea136c0ee49a9935e274425489a887170dd4762867b09c20c0a0eec37507160774509913106121a047158a0d13ea26cc30b494392862a72506c1dd142644c43408e2b06ea1a1436f838b141a0b2c2dd8616938b271479a4a218256406a50fcde114ca2bd468a825b02c64022509ca1303ba0734a0b4a1d9e1234e219bc22f066d284e0ee8519041e044c0ee820f0716284c1288cc70e5a185c8c68e2a94271b7c1ba8235141b07341e549ad93da17e44ee43679e122fba0eec1cb0a52077476d89ac83bb072c29486af073a07741b34993951a054a49dc99312752656a3c8994935f129c25689ae9403186c0a949ff883e1cdc25693e693f704cc4d049f793ee17142e390ca93ef42142e1908c938b421421e908893670b2c12949ad869a) (q (ReplayFast.packedGroup 6 0x2cc4192879f0f461e4c426910f2a06515c4bf8d6e81c7033421080e283bb083c1bd861507fe53c4a668407011e530a071c0cd073e02541ae8061102a042c04a835d00c251bc103835b054e038c929884d0f6617cc0ee42a780c231242f98c92840f0334107917b0b424eb41328b1c81c701844ed911701c507764d08bdf09da2952071c9e3185213b454c40cd81c60774103837b019a0a9a0eec10b00c2038c04a835d05ba091417c839b28de11940ee42f180c232645e5832515a50b7607183a9054f02541ae806101c607fe28b931c83bb145c0ff40e3812a0d740718112823718fc98940e3812a0d6c08d95dd012a046c0ee80e3047e141c15384e283bb02541ad94ed0237038c04a82dd06fa0bc408d820707d60c1c33d86850a0e4aa40ee9483270d0776010808b1fce4d7208dc2f101c60b741be809506b60d7408583eb0a0e01841cd873f28de119419d811b03fa0834a4886172af654cc36483d90b0e382c181411b88ca0c1c77592a9024a185c3648591023607721f5c0ff05b90cee2eb86170b260662178c3d505bb12f4085809506ba0d6c03083eb01c60b74103837b05e2138428383070cf61a146f3938685e30b74103837b01c6555404a82f10a0e01841ae810b1526137c396839b0b5e029c009824d0566175417d85f9193a30cc88e8dde85f74fc46c142dd85ba0254071810b06ba0d6c03083eb073651bc2838de719c20cec12d8cc7239a428c2238f3885bb042c04a835d06b601841f580e30a0e2a4c31b80e30a0e042c04a835d06b601841f58a930e5a0e6c053946f05f6252c30b917f0d92164416e43eb93f633dc52a8c4919f62f7c679861d2b590c16116824c860717543cc42dd952610340ee83eb1bc237fc09682dc86032a742a98d3885e728ac2a98bee85b735cc4f78109186d06de365933681c702541ae80e3022504d60db894481c702541ae835b01c608fc09a82fb0a52132c8fc84e3008e102a153c67927fd04d604a835d06b6038c122823f1dd653b4183868705b614a48fc8029008e138a071c09506ba042c370835b0736038c1be80ff07aa14a4030946f08ca1b24a4888210c2e53540458a230051046e670833b04b63fdc82781292025038e085809506ba038a07dd23129a1038e2e081352639025604a80e306fa146c2908a00812b025408d80fb041e539c342830481f703ec179851d01c6046c28486ad06060ff43608659054e0c1434481fd0b550bd670589b485e7038c363809501f60c0caee837b06fa046c08586c105ea2084a4882a7143a099c17995331cc6534418086a30a3204940e98f15129d0c0618180e30d8e025407d82f52bba208450e86c129220bcc731830114c10bd6107865505e91296030946e885b456433c84e286cf0d9c7a5843f21ad0d9e22284371e990c0e534811b89c2046a17ad32d1465046e07182ff01f61b04080811b0a2e146428386ad295201cc50e84df03cd046e071837d127a042c03080e3012a0bfc1be81d3020203bc9d480fb07361b04a54807304a62874013811b0a1604942168935152628f432b8f7f147e0b744a08aef0c5228e216ed061088a3ca208dc39b0e7e51bc294811b09ca3dfc4f185ef263503ee07d851706cd03ee08580e30d8a24e404a806128de0e6c1b380fb09c25774283837b0d8a24e436086c702160b7410782f30cba1cfc283810b09ba379c003882715190b762839231060a1a1c16e812529a20b0c18140fb86ce042c07186c512720254030946f073629a408586c5127203ec39f850706f601841be86c105ea0bfc080894b295201cc0469105094a298c26f88811c3512964ab89dd13620fc452e436789ea038a04ac0950a3a298428b8094842b018459a80611bba32848d48c36812b129428c809504290c0628386ac812b129407186c70216296404a95670e7d025604a84a50a3639f4071809505fe0a9c91894d101c6129452c809505fe07f4107820d0a3640b4283949101c60bfc107837d0216049418040d3834606ac9044095894a2964085809526e2034c023851b00e5034e030946f0736138428383050a361a1c16e94d1024a0d9a04ac0e30d8e45ec2528a590216034c3c3810101f201cc04a4787a9d60c1204ac50700c251bc1bd839b06fa040407c894b0b5e025453181dc812b018404a878681a7129428380e30d8e45ec0858a5900c251bc1cd872d0a36034c4d78a69854e138a4d7c10100e5034e28389af03ba298c0d181250356034c01291fc94c7163c7bf4a5f87260e245dd4881800e52a23ccd0e50876437a252c10b01c60df4252820f05fe07f410684f514be40b420590f911020e6c089850b0f3113d6030837d0d8a24e498e44a581c61b1453084a52b5e0c12252c0e30d8a298449c863902160e6c53484a501c613845348a6302161b14530893909720e6c21784f494d3038c085837d14bd298e2858a6181c60df45004a5fa62e0e2453342158c72042c030839b0429297684f907b04ea3f3a52dc9e913ba27bcb0e895694b31b5c49c4a4d9b52153c6994a3fa1c210fc7a944f589ea435c22090dc859f320c1c28c1881c7038ca0f82cf01fe378c9d1819b285125b64b68c68943f1a643679103108d25b61c9896c904f178c0f2825081c7038c28d8826943b08cc12749db80c23e046eb8c93253230a24d6cd3f01062a8a4cfd0f1133d) (ReplayFast.packedGroup 6 0x40a26ac8211bf110863cb8316880f08bc2d54083810622521ffc1ab17590fae2a48e0687d313943484231a9ee08c21f0c0570c690a4614895d287bb01fc40643d588b6575a074c6a701d10e7e07e8b6887170e74505437b8d860e2a16ec49f05b90dd69ee83e686cf0de4abc435d86fe24da1add4a509b10d0e200840928ee1a4c708855a8667073c1e543318d061efc271431b8812100448542ff81fa5352179c3990add0b060e883790de10ad6106890c842b071c41a4213858a113a108c2c10f7e4762107c6150539083639084d4840f12b466e84a91a4508064b68cdf082a11ea0ffc6db2af107f636f957882c70f740b141ef8c2238720f2cd2b1b06118c6e1416383c62fca066c0ff042610141fe8201005101fe066954100fd04763fa910e82170134a6141019406154458a40eba97a33ea04ad5dd049901fe075807f1ca6025207dcd2b0a9e368207cc239066901fe03f851d05e601fa077c1ab0a8101fe075809501de1a9403f40ef81de03ac04a86ab00ff01fc35d82d906f503be077807f01f203ea077c07f0d76042c075809505b20c6c08e80ef0a520dec08081dd06660cc411c82350c86058c330811283bb13340ee410180fe03ac08086bb012a0b641bd80ef0636042caba94a906660cc408981ef00e6058e2c7932b102a058c54c85ef14a9058e2a989b106b63dfa077c10101de01fc0758095041e291c26a8401073d047607d807f80fe0c6c2838a4e80ff03ac04a807f25de1a940f282d924de047411c85190d721af428e93c909722894522411d81d6025403f95750d8a207a03fc31b03fe042c18d811d041e081c0f280f901d6025439c89c7020207f487c80ef27f22d5417f8df122fe0b641ba931d02261b6c26d88e5148a1384518871b085e1b240b1926f07ce28941ae86510b0a08441b3938b20663d1c7828f211eae3c647aa8f3b0bde01fa0b1c67707c1047618d80eb012a55d4106811d056a4c7208ec1e501f214a4085831b01d6025439c81e501de0404106882d06ea085407c89c72aea45fc039811d045607bc23981630b1e0d0a1bac207148a0fc41ba435b871231621a1d10511ca28c41088a5d271640cc46c421184220e244d6860483df190c70d411d83ca137c075809505b21ce4937867703de0f8408e421589c20792108cddd07123262106c0eb03ca0c6c1068ea12699083604a95750d8e04040778e1106b50796075809522ba1b1440f80eb012a38a48ae86c5042a079418d8739041e08340fe902d07da4c7415a851b03e223941088343100e1ddca0d82b304f2250a103c3d5040d0856085831b01d60254714820f14623e0431c81130a2e147c456857903a6271c10a906887ab56ec6e5439f8d8e38442de40fb899a03ea1bdc4d507ce16ba1aec58f1cbe28921adc4e10b790d561ba85531c190d16265850915050d0e2d98e730b32373a19dcfe11e390c0e00f823285f3141c98e42f3863607fa178c9a9132d0ad636d86c705690796363864303c90ad625b94c683cb08d432f41dd820e034c19a416383ca094a083c1a5035a1502075c343019b03ac08380cd250607741a240eb821602541ae80cd020e083c030946f29ce1a142cb8611265a4a0c9d4839b06b609ac07582b51dca0bc40b18b35154651f469f80831f65058e1aa8163145630bc61481b325f9058e17982d502c62a741918a9885e72b140b18a0285e30184a378ad3192632645e583e9194103ae10780ea856b02541ae8a00842b06ec0d98a86820f042c083809506ba1292083c2f9021603343af806105f2042c04a835b06ba041c4f78dcb186e2cd4a3e82151bba34fc3cf87a10f261ea48128deb1d5e35cc2308c0d1b31041e04a835d00c20bc417c810b0736033415a82f3020e2fbc5628c2f06760d741d287ad0a961e746058fdf01fe4ca40af8e50820f0be415a817106060bc42bd8107067706c41be80ff28520f52083c2d50d320e9439d8fef28161ebc298849f0f26409418b81070ad50bce1be86db0a0655e4a5f42b5812a0d7403082f306060bc404a835d00c20be42bd8163153a21d443b8a03056a2a420b1c1b3074a1cec3d781630f26409428396151a950c0e178806105f215ec04a835b06ba255c42f897b10ba1a64181817113d2296c192825b0c5e18b43ce92850f5a0adc40d83a4860702541ad835d00c20d52178c2f9019a042c3af810b012a0d740308bcb19420d6c4c682f905e21e7c3c990250a0e319a17cc10b012a0d74030946f019a0d6c19d82f91b6e0c0c12a8f9528f90be619d810b012a0d74030946f019a0d6c17c8daf182e244c6d089d3122a1a6416a82b5162a3e5412a902f250a498c3cf87a10f461e74317862d0f261ea442687ad1d6237ac8a883a50a5e2e9a15ac2d50d320c9412d879f0f421e8c94292630f261ea442682b7056a18b47588deb22a214bc3ab42f9821602541ae835b00c20be219dc10b012a0d74183c06126fe3202181c9ef186e06ec3cd90f6859f0b3c1c4895085f34dfc17c93770a9e15244d88d150376585217cc54f17dd0b76062856a854f4ecc63540e3932a038c0dd8a86840f370c6958dbd1b9615b46c140e3931a265452040cd812a0d6c1ae810b019a083c03080e31bb227b464e8c331bbe1a641038f812532502c422884d03661e743d98a9f064a0df4a4c8b30840f30cc34c85a104ca)))) (q (q (ReplayFast.packedGroup 6 0x44f43c98665228607c406d851712d6141c0c98fe51ace068c0848eb10b9a0e0c539960b1666007402681b90b7507a634c850e8273293428d8a4d13260d045d481390dbe07446e781e9164e25461a48e4483d3264c2b381e9128904e652680db0272141c4a88d8b12af1aec08049518a9634ca0fec5510a9a36a40fe8d8a929f01fc5d4494585a6096c1b9836d02be0e0c0e883792c1606546098bc6928701fc508494187a211fc61893ed010d24f625d9201097924ee5cb85eb172124e6309949a926f2d3c5cb82b9155123665a9896303762e4a440cb7d0a9e2e6242ec01f2ac5210629585788ad714e42b548378a0e0402418d4fd0a51209e0f88f6e8de31bc40308cf68feb4a4c2b347e18d320c54a2691508df70b441c693d28c8f168435086468de31464af3467b837619762ef86178a1613ba2efd5151cf516ce73a8cec8b5f0e4c5c4459384b63e342b3456d86c23dca291d3bf02ae0c4a277c4ef1946153c28c8cb68a1f0c941c9923489df018466044658a421192263cb3903ea2aca232c6790a32133c26586870d0619fc28e935d1a8a177c23284bb0c7e38f436286b9047613ba232c51903a61b1ca6a441f8f661e343d18840842f33ec1c48c488407085c1018028800b001403243ff8abe2e7a1f3c6770d0a5384a6b412d825a31da1ccc05b00f6125490b438b99a606ec62043378df606d43f08c7e8217014c08542f3a25e138a15dc06111590aa60ef807f0435081e0fa8206849f0e6c053422babb610a210ac1f505a62482103c07f1689071624684790df102ee05d81c5231507768eb91b309d6126cad891f4830f0e6c053846108ca0804399413b888e10ec7a6413787ce11c208dcff11e5a04ac806404b809614a4977813702361e6209bc137027653b47f285290d4a065c35c413b826e14a4352804b030e04ec02187212bd1061e29486f12bba138a09bc04b0a5210bc97781dd0972081a025c04b25de14a2025c04b0a521a9435c86c30d8a061c11784b90456085409b84e109be186c41a842f0c7209b449d81071e92427486590d3217a431c01980b500f20aa42478e2e826f08bc29486a50d7212e42178a8d0d8a37a409b84cd2b4e0684a474215897210bc10a4207951a20d209bc4b90af204dc37a90011356107c4138206830f08f411c84c6809708bc29486a502021ae40258fe5030e065c07e8072830f53b40e98fe5047214a435284b92bba24342718579030e1a1c27889e7049e26ac83c8fcd218a338c868424f90ba17bc2fc838b1315012e294824f0d4a1ae4362804b0a45093e25c824f0e424ccc30d95f4849f08bc25c824f121a186c41a424f8972508410aca8d2be9065e362906d0336065a0c3c50f20b904de2bc84b905e226d4868410180de040428b840329e2061c0368136830f0d242c94137869a0d242d782ba820301841a4888105e60d2403788810fea04041658186820322041a485b280df01bc28b83fe80df0ffc0808349026e01bc16282cb047a085430b8334842b068c0ce813b23365572037c34900de0e6419b406f87fe04041cc8349042a0d24088806f045643e40d0819b0a82197209bc06f026e08ac3608cd082030ffc1a481010d5208bcad1856d058a093c33d821a8cbb0d3403093428203236432e81008c2f185c1d5465d85960b141a683490fe201b441b4101858a0d34165893700da20c4080865c926f01b49a146c18cf21b0246cc39911b120de31c8579115a20da46cc34902220854517829687ff0e641ff48c58046007410d43ff91021b7c1a4834d118a044416588d907fe24d625e859491cb421424d908a91b30d2408882cb022523160e68881869a14a242ecfff1ff610d47fe48358af218e449d89ab21a920b611a8298904f107c25489fe9033100c19885b6902b3e9481a8fa51d3a3fa2406ca1905251fd630a820b1f0a473455a444f8c72113a26bc2e109ad1b5e35286d70d711efe36b881e830f266c36f881f0a360d5415a8f8111ae057c3df8553153a2a6450a818714051efe5be8d3315ea34e40c3c2d3030d0aee6db8d570d2e36cc5cc8b151b5e0b4c15d87bf1b510aee30e859d177a3ab440987a902be1d0442484c32502231415d45938732164a2d7c7bf0a9e4d345268d070fe21544551893f0b5e157ca0647bf8d524de4a9f479b84ea42420dcc1b906610bfe35286b90d863bb48bd86bd0b4208bc88591c907b2285a025c6a50ada086c02582fe8f331aa4937427f909a259203ec78b0f0a0f04372827f00fa49422eec1230342177471c47878596534a2c9c2cb0b261dde97c82258c8608923afc3e708e91cfe36186c707950d5e59b86d085d703f41ab84e2820324fc17581008e734dcc6d746ada6ea36ca077c22f0d5a068c07786f18d4a1b06343926e8d5b08bc19a9147020d1a4646b934c8cf708bc354806f080a49bc1278687260d181617080c90c0919765d985eb1751046611781188cb307d45884635933e36cc4b08cf685d7166c0fa84cd29a21184169825b05d6499a075c0eb1bad18be5098ddc8c5b4ddc6db4605845e4bca027c04f0435135e26b8a348bab022c17f45b3839a20d22c9c111033a2eb22b6c2df045649ba124c295239a09222add1630f3a13b2297c6dd2225140e162833289eb19d4364433386f20d7c19944ed8ace401c92844db835a029a26cc04f1032) (q (ReplayFast.packedGroup 6 0x2e5404842a980ce12ec044c51d0a3e0184315406785523eb42168f3501124224033904d03420674845900f096210cc2288457210a239484184eb127912c6033904d01120e84844442d81124224033904d024e0c3422e91e90b1e47541fcc58f085a12e2154c067209a0fe40c68ff505520224844812724190fe612c83f8811314040448259096114060448067209a06347fa82a9024e1404842805b0112019c826818d1fea077c84183cf0082061481b80771fca10cc247801b8182006a280c089024e12c422a8fe4896302241fcc067209a0fe419e8ff487f7273c3ac43f980ce4134154cf3502560fda044c1270112420c154900f03be17ea154c0670193067482640b3815e480c043408988823eb40448f35090a00e4033904d019202cc40487092472154441940899f5a0224022804320d63fd42d8848500720aa43dd83fa8553019c8268717106605e415443f7833a403a044c067209a049c039808901923eb4121906b090a0fe43dd83f7079e25aa1fcc485015e1c5c3ed8961106502267d6907f0112092a154c19b206d02263268485015e019c82680890962032624880bb8342422a044c485007202bc3ed87d90f7648e4044826f04e641f415485ad07f5019e09380671e6a032480781291fea089c0ef804323d242148419089079e10d403f80b90a0240dc05d8fad02ea0fe205dc0c9201e049c0948ff500ce3cd402181df210647a48448227210a0f3c21a807f0172140481b80c500ee123c02b801b8122006c83f824b0c9a02ec14295f28037090c740906b20fa00fc2d881d900351406065810302e206247d683f9890a3bfa064c1a300ce3cd409380c9035607ae0f5801d00e61154842845d2112123c05c843303be420c81b8ff502e606c4845857f12f60cae7d692af04b107ae0ef9083206e3fd40b9807703623a5c0d5908b03d610cc22e84552112421447280b90afe016c4bd8fad008201fc2848125020206a4360908122320da483f907d04860a0cacb906b10460b34a4785b124e2114a0f5c1ab21163fd40ef9083007a40dc0b98e7d1fca01cc7d6802101562504843906b0356420c2d881eb024a1b048fe41eb807a139427f908511ca0f3c21b8ed31385077e22d80472952090ca0d40c98356422c90480c9024e019c79a804300e61424092851d0a2e01b445640678362049c02e812f15a23fd40648773211607ac03384ff1646068c3cc9037101e26042179083210e114429c91712111019e02e81b10ee6422c0978ff515a203240588127065640dc03384e12412420c019807f02061c840248fad02ea250423b908680cf06a4064805d09c2420c76e8501024a516ca47803302e206a48409037211602c40d880671f5a06544a0837f13161fbc843406783524204842805d131625fc01980b103be1c2403341df83be41ac1e787490b620fe2280d081206e3a5c27b850129ea262a195c05d0362068c56841eb80ba06c456881eb06560b7c40c898d834640da40cd08104da262a0f5c1eb1f5a01740d88773025e3fd456880c9024e252c59184e5210a239440c894f127b0f3c704841883d701740d88773025e3fd456880c90162015409380490352068c81b898d12962c8c04788e5210a139403b90810092262c0f58029079a24f420c9215242e0a8c741907e927b3a5c21989c51dba24f42eb498d834640dc0d4908105be25fc4c5c36920f925fe952826692f712149f7883292d7115484249639cce40da2fdcf35025617ea4b0c551095d253e27090829273051c807481989c23b723b9c1ab15a119a606791548bf713847fa453384b60db630e836d17121e8c334884d123d0f2613c8eb90ee50dde16983890d2a18a42ce8e7f171221143ce8825256a130c1e44357908a06c42ad40ef86a203ba1a0c59b24c619ac5c44337866e4bda051c0a31bad0b5e1598255127107be374925103e21e7414a87ad22bd028e4a780a319260e240f78b410dd21e143c6916302be43fc3d685331b520d0469941ef86ae0acc17280a319260e241bb883b0f461e743d685331b520b5c2fd8b27284a0ae46de8dd303de536a2fdc0a319260e241bb883b0f3a1eb4a4b81b10f3e44f42b380db06fe064c699854b02d6362a1bbc1f106ae09541388377164d0d5e0518c9307120e8c3d9835686ef0b940518c9307120b5c1bf83770bf61ecc3d19497036213b22fdc2d70146324c1c4884d06ae0acc49c8f830d9e29342838b3685af0b9416b4357909a028c649838907461eb43ce925102be028c649838906ae34ca299c0a31926213473d8d670712453c28689e286ef34cc0518c9307122ea43c290ff0dca49440af8357949a0d062a58d8b0ae23dac1ab42d78146324c1c48ba9153245cc20f89e3109a14341ab851b0bf507f6a5f86c881470d0416b861506ee028c0fe8a988147375c1a082d70c2a028c09cc81929b5028e09c8c2907260d0416b86151f0618e40518a7314990b5e6de82d71b9e166c09c8c2905aa375c7c0869907261b3c422879d10222094a0e84c308c214cc6c5950d0a890b5e1a082c90c262c2423982d712c236a216bcef105ae029a4b0c341161228a21a0c9930682253a4a2c2d5064a0e4c3cf850f8f263ac21a0cb27027230a41a08dbd26061e7c5268b27128a373a1a0ca4d164e373c28d83410f3e25121a0c1391852278c16881d106f2) (ReplayFast.packedGroup 6 0xb47fa81df1e6a00bc0b88017021e42141378067087a02d40328709228a1d0c07280bd002a080c0fc906a83bf013404785d7002e043c22d872703be0ed4826851b0a42185409c803300c218d4844432b82e23792154c02d1fea06740d18963209902ceaca8064810f09dc1528649010900d684480af005a3fd401a8067010e3cd405990870ff639c2059c0871e6a0cac844802d1fea00d40338009021e2714154408786564224057802d1fea116c39381df209a051c8078087006a1e5a043c0b3211202bc2bf908b034e40dc04384a709561bc2043c02d1fea00d403380870e3206b4840432ba11200b47fa803500ce420c41987170e5e0326072802d1fea02fc060898d201d02ce3229089015e00b47fa803501920cac2728387210a02cc841872703be00248268147210e403c23e94f3193e021a059c48f01650e1e0168ff5006a019c27f900f07ae00c2195c0c90c8a4224057802d1fea00d4195908508aa1cb4843847d091a021c389871d0f6a1d8c25983870e4e489c826857f21150e1e2bd84550e5a421c8448067210648142958579211615fc2ac904d02ae2692195c645211200b47fa8035091e0cac84180b3890a10d4059432ba11203240168ff500ce1c9c0ef904d028e403c05f832b210e11f441f432b8192116c02383db230a102a064d089005a3fd401a80671e6a0324154c4870551043e226872c819342242238f34806300b47fa806709ca13fca51900e802f379403385070a120ed4286850b29b612f4087400987b6139403380090866113422d8457210a3cd484491ff091e1c1c8d98419002e00c480784fb21160fd4064400989ca00b47fa806700120cac27f900f2946448438691ff070d00260049089071f00cc1d0904c801300241c3c3871e690026842802d1fea139403380090e620e3c415903687eb00b47fa817d0afe12c21c7c4e507b642141c780af00ce00b47fa803500ca123c38391b30832005c0b7803180ce0024890956123ea40dc018908a871f12844e283878a1a077a195c4332b1210cc845832b08661cb489a852b070e46d4844438789ca00b47fa8067092213fc80787670afe129c1c3904d1f5a06146f24387805a3fd403394a30e6a066c91c91e320990caeadb872c864f00b47fa903702f23cd4060806721062a6c8448e571dba47fc383815502ce14ac23942578daa3b220e2d00f00ba00b47fa80670386420c23f88c70af6117425d41c389ca403caab90852a56542202ec02d1fea53cc39a92390902478a019d0851d2e070c0198f3508ba54ac25e84bb211607147d680410122480412c4033838642140168ff500ce017405880630e0e1c348d9874b006605c40be8fad2a4e379429d8edd211607740b7403380ce0c9c841825f097e3964846865720fe095c019425f80ce097a193c06708ae4b8a12fc57b037d018e01680631fe9070e84281b1005a3fd40339037018205cc0e18f35005e02c412f87550ea6491c8df806502ce556c76e425f836242140e18f35016200b47fa903702e6019c0df857b097610cc2a48e66838740dc016845d2a5612ec84581c30655095e05b8e22838b15ec0e2858f209907160168ff500ce02ac0be81bf0eaa47cc0d1813e838700b47fa803500ea126c02d857b00ce03040bc858f209a02ac12f832710361d4c13791bf02ce14ac12b84770e0241f20bac4eb02df068c807413fa01e02fc8fa412d89d624e207ac02d1fea019c0d081a7209a40dc0b981be815331dc2b181c480670694840402d929e03d41c38f35027e3eb401680a900ce04b4844858f0b0a41348458033210e125c1e8847f02ea40dc0b781c30fa105be065908707ea11a4295816e8387491c4ec417582ea2502019c0f5006610b4241412d885a00cc07a83871e6a04b4248848d21165624843413f87ea1e9a019c0f5070e3cd484280332112123c096894e8067253c07a858f209a161484583871e6a02c4472842d210a016c2bd8067087200cc03287070e1a491c0ee874b201e070c09f81a910a6420490b838f134510b628b80f4825b0fd407a857b00ce04b463b85630df10fd607a857b00ce05c42168fad031a4134270908307ea422405c81bf0eaa491c63b83871e690fd62709083085a3eb40c6904d01ea05c42bd806723d23cd405883f48a032ccc8f544b18152019c41e91fe885b10b44a744838a0e1cb2216c42d015e02a484491e91e6910b607a81710af6019c1c38f35153642242c7904d07eb06fc3aa924724b90e1e28b8842855347fc0548a2682a300cc02b8067016206f492e87070f8606b41c39080829b3cd403387fc825b12143d38fac821f0bc484440f581ea0aa4844812d055242242709083029a019c087850d02a23cd40198c770e121d24ac583f5210a0f443969086821f0aa484484e12106053403394ed1e6a00cc63b87070e12475c3a4958b07ea421400b83d1210e1cb427284ff021e403a0a6c435088642141138f3481eb03d4270908305524224033851f0a12120c4d240f58552422427280f5025a019c28e851f00c226c2096c4e10906420a07ac4e121060aa4844806701ea4214113872d1e6a421c221803318ee11e41e884b081eb138484182a9211210d41e7842d01ea04fc0a681510f4e403c8268f351f5a00cc096848509633fac384442d80ce3a5c4c8852905e212147d680490f4e))) (q (q (ReplayFast.packedGroup 6 0x6e0199083000a421c0168ff500ce3a5c25d857b01423eb400d80b1016e3cd483f8041166647ac145809a8037006c0b740a188fe231a00dc4bb0af601740168ff50066420c01e8005210e005c24b807b00ce02fc3cb801b0e1605c47d684e509d6421496884288137062c90e4063a3b60eda02ec0631e6a017422e84e500aa4214214802100e6009c00290871d2e051c04d9037038a06947d690810546273c158907f2b2e45bc84685010291026e0318f35002e117404d8005210e00b47fa81730a720edc0aa875104be12ea02ac0170aae00b40ba84eb025a0152031c09b005a3fd40199083007a005c03380a1086601943838451210a0774031900e814300cc841844500660174272802d2106005c050822321090286033802d1fea00f404d80650e0e00148438497081a323c0ee85c1201e028483f89f70cae1902031c005210e068ca9882a880bb026c0168ff50066420c01e8005210e019c02e900f00c63cd405280ab210a3b7405940ab89fe111427740a5805a3fd40199083007a00148438017092e019c21980650e0e46cc4e184512109018e22e805d201e00b47fa806301822632031c05d201e028483f80a5211a0ac403140a5800a421c00b8497005a3fd40a481a30af640dc0b9856a81430a8c031c1a9210101760508005210e00cc84183d1005a3fd401e807b00ce02fca7986ef00c63cd402e8fad014a41fc14f907d04960a145aa40a58082090c83581d90149018e890870d00c500ce087900f005a3fd400b80bd29e647cc3aa803300ce02ac04d81bf0af617fc05740ab802e043c80780bd005a3fd405f80af08660014843849700f6019c74b870b23ee02ac058907f1f5a3cd402085d70e8a2ccc16389b2817b139427580bc821f02bcae28f35087e421427f9556817b555c84240af817a40dc0d18017005a3fd4033900f021e3cd401780b100ca1c1c8eb81dd015d043e22b830d0386143427740bd802e0014843802d1fea019c06085391cce0edc79a8747061a47cc0a3900f23ea02bea79908509ca555a019c02d1fea05c40be8de51f59006e23f883e802f422c00b90850066006c21d90888037006c845403380ce00b47fa908b00663cd401780b100ca1c1c8eb8005210e005c842849500b601ec057900f017e04343e181ad07224202057c1ab21150296740907c8067006c01a8fad006606c40528047005a057cab88de4806b00b47fa817d0069006e00d9528806700cc00d810f097500ce0029087002e421424a83d3003600cc841810f015e1f6405e841b00b601ec84480b925b24a7c32285c10c4e1904846410fa10600148438017210a12540168ff500ce15ec2c29089017211e405484af1e6a1f643ee92390e96478c7d680f5a57a096205ec033003600148438017210a12543e092150fb602bc2bd8585211202e423c84ae815f001484380af09764222057c729015d00ce00b9085000a421c01680331fe9006e05e801a8067139427d952d0066403a05ec433000a421c00b9085092a016c03d802d1fea019c22b845b21123cd405c802f00ca053438391d7035a42042cf95cd034e06ac81b900f018205cc0de92850219006e2198005210e005c842849500f600b47fa90830036117479a81a7035640dc807817302a1006e00b801a815f2104902401ba106421422f801b014b069c81b401b800a421c844802d1fea00f41e9805b00f6019c0608173006a3eb405287c7003641fc83581ad2ba242043db83690dc641f40ea828304cd02960b980b90fba1d2c2c081be8037001484387c7048641fa00bc005210e01ec0168ff500ce489c841803d07a2005c84480b9091a11e400d843308aa3cd463b914b0e2216c43b1906b034e1f1c81b907f0502030496e85e704ba41f200dc4f908520f8c016922709c5005e27c84510c6d00160168ff5002e41340028fad02fa006c01a4033a24653ca002c033002e00b40028f3504b2466c3b5853b08e5001600d9089002e41342c0806700364224002908318ee1c343a58033002e413405c80f48067005c826801b211202e40168ff500ce422c2bf91fb000a420c03387550ea2491c0578c771e6a00cc84284550e5900ce3a880af0066019c00290830eaa491c63b8f35242a422c00b904d005a02940ba812d03ba01560f5900e806700148418433086a1cb4842401b802e4134002802d0066243489a4017805a3fd40029083007a3a5c00b8fad0036163c1dd83a1097e4214219845d017a423402a8e58817b194c328818f25a211c202acf3500ce564a00dc0052106019c844801b1e6a015405a8c770e0e02f40ce900f0342066c0cf908b206e3a4c840849107224ed2064d1f5017502f60168ff5017e0fda00dc157003502be2728005210646cc8eb80a50062421200dc0171f5a0014841802d1fea01047f2843308aa421402d83cf091e46b481b80770035005e002802d23a200b40028ff5033640dc0bc8035064e00562c7815708ba0fe42944009a3ea13ac39e87c9138500160168ff500ce00547d68009021e421400b9089006a02bc0be904d0e4e3cd44e280050e0e067480781dd0175005e00a8fad0012043c22b838e802b00b47fa8067009a023c0b881df1e6a00bc00a843308ae422405a80650e1245140644015809a023c2eb8e97076a531400a90890b1a12ea00ac5d7009a023c1ed83b50b5a) (ReplayFast.packedGroup 6 0x96c84e82310c7105be3df95aa82ab055403695c30292581c17286bb0a3620dc2668cfb1892085c0b780db0ace38943c2815f21fe15042b88557264613ba0b7c4cd14aa239c35d86f12972141ca3b84ef1cb61a5c05185b32816510c88d81b1108a0ae42ad8a7b15c9055603695e482934bbca6d809b2be904ce5e7813300c22f7a099c54f0a322f52037d5e10a0e32a435d813317ae052462081cb2796334c28d806e82a340942774133861604ccaf68ce4829305245eb815302a2334c0b7815509dd05be669839d19ce14344cc838b0cb905567f685211331054628c81528293578403687bf19c905061a48dee81df53341368a42815b0544038c071015a2e5c2b6801a815b006c0568b9101de2e6413285f1172503be00d80ad172201c41628f85041654f2056c061015a2e62038c149172e05045c885f916c214240a48b9702822e440388b932682055459e80ef0bee2e620aacb9b170228440a48b9702822e445a785f916c24edc4238793221e147c4af4149829205460308b988293281c5b9801b0c260dfc2e7933e828301c45c98265003501c6038806d1732006c9778b97127617cc5b08a2d140e2dcc349933e80e32e6c59e8b4f0036052494c88450f3a43dc12a8071173217c42f68b9714862e42038cb3d253221143ce90f704aa50642e0801b02820d8c0a894cd1486082c5cb8a1d0be601c45b04141a532211c3c9838d01763ac40a04151972217bc2938b60829350645a78b3d17361a7400d88971132188c31886330b8a0e3413795030f1e1e4c3d782632511051e3508a0f0b75006e00d8b97142201845cc8149167a051c9f18b4f126e4bd45cd414980c22e6428e806117320524290881f0d7a0d44087414980c22e640a38149167a05361a882fe82932e6c508801b172e01845cc814727c624dc97a8b4e828f2e4c00d8b9700c22e642f993e88037284400d8b9300c22e6435086d515524bbc9f193b9028e2cf200dca1100c22e6455492ef167a006c5cd4147969e02ec00c81418a162e0209fc611027104ee1c98532815b17e49f4403d83ea166c169825b168249ac490878b0f0a00f41e087a90dca225413c86090c1a20ec056817908fe0ac424c9220825b163c260410f8a16012a07ac51d0a2e4d32064c96f1aad017602e8ac48113145c04440bd9fca052caae40bb92ba153c4af80bb0a3225a205dc6af00c225a205cc19d03520f1a04dc09b099a46142b9853e816b072c508409b8a32026a059cf2b02523c6a04dc09b29b602be0308354813702bc36d809b096e1652057c5170a321b6c2c286110cce0b1c0a0807f29b606b41c081fc815728443148bb68137072436d86110b1e199c04d8241048612d4761828114860b2c03f838080ab0e6c277896d00a902a634a911a814b1a5434d8d728143168c2de409b8b1e1b6c7ba957e80cf4ea46f9830d04a501963bf82be80c72cd41c48ad280bb081c61040558276437421f8f4e80832dec56e806d176a141c5c28b430826146c4b3403384b60d02018c389068100b622690268037167431480148033443c75591a8802f0e3488d401584b60b542d740099412083a002c019086600b47fa80151e6a00bc0048017209a0014843807b00ce11442269089210602d463b847907a2452c38885b10ec641ac3e3907f050206840cf908b07f6420200cc0151e6a006c8418445006600b47fa80151e6a00bc0048067003200c2019c00908520f8c00d802d09c5006e00483d900361394214401b8012005c826801b0776422200dc0151e6a002422384ef003613fc807401b80ce005479a8447005a3fd401780b500ca1c1c8eb94a2802b00548448009002e4134002806708aa055c3938fe521063c242208990802b005c826802d0e4e474400a4009802e41340ce9085002e4134807801b00120014843908500661cd43948b2f0082422c29c9037002e066c8264041802e06848264033a01e00b47fa80672945006e27580ba801300b47fa900f017e00148439085092a005c826806700364224019908308fe3eb40208edd001202ea020c01723424132019d00f003600cc84440358b1612ea019c017209a115c1d0401b800a421c00b904d08fa11e47d69083009a37948d68171206e00b47fa80bf002e4134002908700361cd48df81670a7202ea00dc02d1fea02fc8428017209a019c0644017805a3fd403380170036422401a80b90afe3eb402090831bca05c40df875523e600cc8428055027d00ce00b801b211215fc03380b9006a3eb402090831bca05c40df875523e601340488033036200b47fa83d908161dac0d1900f29e61394132942080ab00cc00d80351f5a421402a89c5028e3f9202ac005210e0f4c92392150036422405c802d1fea019ca9a8055290a3cd2020c01b006a3eb400b90890afe0014843849700ce11e40548f35088202e425787dd0e9603d2019c017003642242bf8005210e019c02090850066420c05484551e69010621980410066420a020c005210e0f4c00b801b211215fc05c849700ce11e405484af1e6a1f6c02a92152a6900ce219801b006a3eb400b90890afe02e4033845b029a1d5419581be80370014843802d1fea019c0199083007a017400d843308ba114479a9085016201949238398803700b47fa8033210600f400b8005210e019c00d9037018205cc29c806301c9)) (q (ReplayFast.packedGroup 6 0x142c283850d058a022c20594db041612e40d1800900c201cc0c286350c56038e19d811a811701b416284cb09c6022c9848047040d01b601385091412142c030850d038a141c0d1928d030a3f9402fcf150c55014e03080e280a3142425c403f833657c2013c509004e014c01f850b00da028c26982fb0bde570a013c03f0a1a009c029850b00a21aac265805f022e3bd40b1807f1c76138a08bc50703a6042c122862500da038a085ce7d0969017e01f81cb00be1af44a8819f0281017e286802700a6014435584cb1dea058c71d91d0807f009c10484cb00a200fc72e86ab004e014c20584e322aa132c028803f1cba141c06580ed021500fe01384cb261200fc02f8025022e12d411b803f23f2017a08bc2392ad5017e33e86ab00d606b446d832f0bc900fe02f86bb004e0144355830b09ca1034213913500d606b40d284ff1caa2ddc2e68733096a1c942338321092e031408b8663231a0a140cf91c70e2a49344f040278a1a142401f80530a16282402880270a0e132c09186bf1cba138c205804d29aa2802091c4cb004e138c50484d11412014c0918fe5076a04d436484b5231a0c840534135807e014c026805109961af472e840a8247132c02986ab02fe53d4410866e8217207414b403f804e132c271803f0c26014c2858a091042042c0bd403f80a6142c089402780a6142c0138613022608bc0138613024600fc663412380a6009c28586130225004e5d881e7002616aa01fc6ab00a2009c35f8ef50a0e2ec44fa803f026a00a40768296807f03f414b40279412009c00f8240804f014c02886ab0996009c77a803f0246079c2034123807e048c01480ed02fb141c2858a008247048c02880271dea00fc09ac5a90855048e09186ab00a2116419f403f80a2009c77a81230d560f9446d803f035a0cfa01fc02700a2048c77a85070a16282436491cd026a07ea013c123141201cc270830b09ca18ec38d85cd007e015c0be8027079a530c93f8e5508ce3f8c06287350dce075c0ec8663239a1bca0bec6bb099608440be86ab2b1d08462e684b50d761aac18584e50b8208442829135014e0c840d28663231a119c0eb871505425752108c6bb02fb11dc26d417b8522044a029c61500a6082c0bd8121063616fa0bdc05302fa084418d84d7034a2824028861500a63bd40bd850d04160844204807307ce1b32108c20b00c2142c10882f882fb014c2838a09041605f428584e122660d249d486e082fb05ec02880531dea169430a8a090996082c0be840909c6090602494c282fb01440298ef50b46282430a890b0a0e048428680730a1644cc0be813584ce04d20bec61504160922029c67d24b61424286805300e612d2029c2650cfa185402980a70416539c8f6844e80a71aec30a924880a31a140288f910a161424286817d0552014c07e828d0482141c34084cb00e60a2414782bf2b460944194811105150afe154828d0d02132c0be850700a603f416f8289051e0b840148241063a0d248fc828ba8da1b82144c2df05c2282401482412552065414c828b0c260afa120ca09048208d41448195034a068c19a428d80a60aa407e8a0905220b64162828c85b301cc17f824c8523184c16380730d990a3615486810996141c02980fd05be0b840be802905b23f943709109051a0a4417fc31d04a50b66504819505160afe213811285530b640288507056a0a5a029d1d100a3141c02882df05c25294029805105be0b8401483d91412132ca2881a709c2511a029d1d3052d01460be82e105be2824265850700a2014c202804d0c96142c25c8199246201847008635102a4c7a0bec17d0a0e142c0cd80610d2105f60be85070042132c27180fd19960a5a0bec5070a1605f430985090c2a18fc08982df05c21da4014417d82fa1a041549109056314340e9417d86920b7c170802905b214340e3810302f90aa628394770d861a0450482a907720ac4954895a85631a0436182a9075a0ee436e850b0a1a0ac428482bf29720bfc5d6811285ff0cb4a0d42bf8d861a0415483b90d562824265818d29ea0a62154c50d05621b0c50481d305520afc0c68123033e4aa44168334857f0ac40bed19102f90aa616f850d03a61b0c50484cb05510ac636182e105be282426583bd0052143415881d30553530c19e819b23220aa2158c31f0d56132c158919103421412158c3bd0a1a074c0c686c3141209042a340f9848a03e2154d44728a10a2e0d3945084f3141c14b426787560f9a09ac2c70dc1038e071813484c70d24302425f82420c6a123c1c7048d0976a0783e91ae508c6582862915fd088e08481bc842f052c271420f8bd617bc378420786960a4a101c07f015907f6266890d076a15120f5c6d50c264b220efc54f0159077693a8da4838b01fc1b241c386a201fc285851d009506f60de85192b49051e2d08146837b01844d0415587264e72016c6110daa46f4764802d02a905ce0dd85de81d303a40b9417d833e17720bcc37f0ba905d62d48d46814b1a3c052404180822eca06bc6c701ad05ce354823082df15d480b41558c221b548de840116f10526037813302aa0d44285852102de207c361932d0d8a0d348bc86a50f7e05240b9820b04ca53c4a61883508120d0c047417384d6142c35286f102ea05cc56d8ac90cf625220baccd7133a19ec62241738c3a) (ReplayFast.packedGroup 6 0x3e03d817f00ea02f40078fdd022205ec0db8fda801f142c05e807500f605fc33881a51fa204440d18f8f02f63f6c0b084eb1fae379c7e98011001e546c229401180ea01ec70c837f2b3e1902007c07500f601e47dc8011001e027c2e085db1f5e0c3c2d882291f561d948e0828122421c1c7e0810d1936049c7838045158105fe0bd8111017a05fc7c9807500f206947d9807900ea3e4c0d18f891f76383c89a818d266213ac0b0417f8222493a0bdc0bd06fe069c0d0819482c7232c1c4892a82c322f41c488fc82231aec5ca817e817b02f40b08e55172902f6088816102c612fc05e807700f607840f3817b20924114a1d810682f701dc03d8079095605ea0f3c1e709560e2447841e780ee01e481c82830c7e40ec324904a83c3153c45d4111a46604420b0c1610daa05fa0e6c7a304fd06360d191350d46468c3af417f82fe058e03b807b00f2230c487891102c6245a0bfc54f00ee01ec03c88bb11da05ee47888eb02c722cc40b87a3113905860c2818906fe05845ca94c50d920a1c28e8163076a138c48684cf08e9058e25c807b00f24144854858111c6244425488d282c33954a4f826d1dc5054e43e81358d32519202fc05f0a3204d4036c06d10ed04d6491807f114204d448d8df5102e1e8c914413582a6017c36f835d0269054e445892302a60e0c02f81d106f21b7c03a807900fe22840b0877104f60acc91683330692217c45b82d10a0e23ec758855b0f21058603b86e506e5054e02f960b058a222c497805f2c160acc03d807500f20b2c494827b0ee21dbc0a0c8b3124504d648181238a9623ba08dd2290115017e08d805f2465046e02f81119202152c471405f80ce01fc088805f00e2245c45794192452142c29083930f3e23cc287885680bf044402f82d30a9e142c29088f110aa237caa188a680bf1b6402f41179d3222ca088c5210a16255a069c5510a9e219a05ec54f11d9019e0338914811701fc450406d8aa623ba033c54f11dd017e4498367008d013e16586dd009e017c32f404f85961b7430c805f0cce01b40278127061a46f47b9826900ce0b2c22e91e91fca018404581110bd206947c98ec1142a21d454e8a03152200f42cd8592811707348ea404f80da3dcc03382cb04a60944ad1822d00be38dc2ec85d31cda022c08881a1033a073409388db145e20c402782bb2001022e25a81270352067c70b8f1506f21c8426f866880db0b2c3bb819f0596089470b406785961b74322812725de3b6c8ac856d0d460c4c134806d085e3f94579808b00ce042480a901b20223e2c02d80bd082e128a05ec27300b62b7c20884a280cf049c7f2842f04d213bc0338afd1aca3c0412d843b086e4264186909480cf13bc093842f04d202f411880670c86432a033c1270bde171c57d80050472019a05ecfe51e02171c002830300e5022e7f2842f04d202f40458ab717f23c0412d85c71daa08e400240bd9fca309455f825b1cfa3b52045cfe504d2022c55985ef157a39f4033408b9e021054099406d9db64bbc18982cb0dba1174333805f8e7e067c1e140478aa2218a01fc5670159004e00980090a0e0ac2009c027007e004c00485070a1a014a009c0470026002428485072bea14242838f9f04de12ec272905b00da4164603805e80db416c036844120ad01b61ec933280bf138482b40478996011ca68800904f1011e01385090012011c265805188de138a023c5070a1a07140e980d3121a0d1441094a5008e018402f4013804e004c01fc50d0389004e28380090a12009c286825903a637940298153097623a2004c4cb0026138c00488d70a0e142c089401389c22824284850d0012132c1758073007e03fc076850b004e01441cd852f002612f43618615058a022c353806d275e0a3c17181e70499022e0a98a9309fa3dc4215405189c2141c50485090a1a002426582eb00e600fc07f80ed0a16009c028852f00261b0c30a84b902a60b141e3818d1526081c27e8f7122a901b601384cb0d4e022c9d740138a12141c01f852f09c2002425c8a090a1a132c175807301fe03b4285802700da1a1433b8e1102a62a4c7b8801322aa4afa036c02709c2142c28485b702a61424283803f0a5e138400484b91412143426582eb00e603fc0768027152613f47b8802922aa079c95f405189c2141c50485090a1a002426582eb00e603fc06d850b004e0714030946f21663cfc0288443097642e2028c1bd189233ec66d8bdf0df62daa01fc50b0012143428480270996141c270803f038a0184a378800807f1aec33a80bd007e0864a5f403f8e36119c35d8171081a13fc27c91350e6617343e9955f09761d34391816124090026285800901fe062407680fd0a1a142401384cb00da00fc353920700e612d499382e303c23a3c0bf861502a6141c0288a8d13ea044e030934c81170b8c0f09320807f002407e850d0a1201cc028806d007e00240c1850d03461424045811280a3141c01f80508117022c036861a822718e41ac81bc81171384004406d8a1a009c0e280090312142491282c5007e03b4036880d052608dc8fc811280db143401381c5001206241628183141206941e386c3236d00fe16380090c26062450491b8801301b400486dd059200fa004c4cb09c600241ec84010a12142c28381130a1a068c52985a68013142403684cb09c6))))) (q (q (q (ReplayFast.packedGroup 6 0x529c33240a1880202820d9c54b1965042e0858e84831f0e4c5b640038006206a0c6c0031e1901a600180688317000c96e418980061d5a0c2c00307c10606001862082ff000c8d841638006124a0b0c00323ed054e001870a8283000c373413580060e52091c0030dd5046e00189e0822f000c8c541118006479a086cd3904b62bd2083d3912879034e0e6883a817b3b24361917a813f2b349e28b06812f0bf4879408b9aea153c686407780ee01846cc40798972407203bc5191a2e35fa03ac4f7278501b6139827720dd019e76a85cb04ea41c202fc6d91c8a1b640cf8dee808f153454e40458d3248da01ec62b13620c2492089c68023000c01e400f86ae502a001c06100be000c008806c8007000c022806d00ce15444434003801e1484033806d00f2000c2a888568007019c03f800300ea011c056407580da06cc033800f00ee01d406f81810e9e44f475d855112224bbc457407980ce01b403a80791bfa0f043d885511492215a03dd153251101b60078519000601b2022c003008a019c03d88690a9221aa03dc54d008a154c4704045808a01ec2a988f080f70114001887880db034c43540678a32003a022c00f00ce01b403d8551008901ee033806d00be01ec045809f0aa2025a04fc07700f22274465409780ee01e444e88c3100a2242045d22900f7019c036807b00f21e843d48df50c1e21bc04f808b012d027eac189190aa2201448440978006227c023889b013602b2045c00f0116154428c8908811701dc03c861522f607c4935406d800601dc03d807910e221cc04586130f421ea46fa860f10da21bc8bd958303e249ac4314067800601ec03c80670aa221c408b808a80cf01ec03c80671166205c3d1806d0aa6022e001805f00ee01e444e886480db01b402f88ba80db01ec03c88b3102e1e8c03b889c80cf003c022c519121d00462a988ba801f01b4001c00f0ee21b9402f8003119a01dc03c889d125d003e00180111116003c02f88cd00ea01e46fe89290136246c44a808a8023000c007811b0022240c49780790d761e843d4817114f601ec8c78141125100460018122801f019c001c05f0a3204340018011001e0d4403b807b00ea3b2c7e4903f034a42dc1c481628007003c00880450736093c03b807b00ea01e4001888d11720e14aa490431fa21e840c583c10f5237f449586d51d8624746fa892480070044022839b00ee01ec03a838920863f440c481852006418c00181a721c5000e03b8079113a1e8c4268557000622bc2a48e7b115631c4454400380ee01e444e879f0f260e240b8869905aa025c001857d0841011603b88cf118622941c992770f4621342a4915124b223042ab8c711179004603b80110aae027c05e8045114a49dc93e9222808b01fc05e809f0022155c03b8079008a04d44474045801e00442ab809f017a041c1cd8045034e01dc03a807928ca0e2493586950d323e5c0f881f510de48ac8bd88b0820f01dc03c8152817b027c0088557001e01dc03f810d017a21ec0839598821b078446140bd801e043497780bc821b027c007810d108a4bbc1c48e7b0221043603b80790f3a227204fc00f008a00440d38917119e223404f810d0f5a1e7491488a316aa0df41a3410d922e01d403c92ef12560ae46fe93a70ee2218437280f32452228a04fc88d119e395403b807500f20e6c45c83852a923e5c3d0922b078237f449586d5031e40c40dd886100ee0d8c81e40458022069c04f4011801e01dc03a8079021a06340088eb51f76062c02288c3122e02f444e86d51d861e8448487a91bea243a022c079031a004408680751f7606148298eb5001e0114467816303764294430839b06a6426a022c01100f2063403b80450d2e51940b083512135058603c8160808b011428588bc82c30e6c452839321490116008807900ee2274a3287a10f3a1a543d487ad008a21ba083c07700f2221c43f888d0376519442786970a2a2212008c00f0022221c2a7888280230044083886f001e01dc03a807906e21e841e087a902c202f44878df504fa4e944844161802201dc03c83710f3a1eb40b0411180ee01e41b8879d0f5a1e841e080751bfa525c1d181bb11ee145408841618afa153c1d288ba808b01ec03c80450c1a182c2cb861924f6142c28e872c808b23249a488f50a2a2162008c18d021a003c2858161008a245c2ac89050d7600440b1c18b0312058a022c55f0d960112083c50b020d0046467807500f206947d98385002222e2083c5c1031a0434007807500f226040bf804503b623f42ac89050a7a041c0db9330820f156448288cf031606240c28ee302c6041c03c904f214206ec20a88610a4e23720edc07700f2157c34a94591179058e03b807500f2233c446838502c622e20bfc5c113020634086800f00ee01d403c81db0316062477181fb040e1b2c0bf88cf111a058e4f588a3245249ac3d081f5078224746fe936302c5081e03c85c3214107ee0d2810c83b701d403c933103b6079e0d28fb283b701d403c8161036f13ac0d18f88831b003c134417f8d96233c1c288b882f713ac4b64111909e214415c885a821b003c134809e817b01dc03a80791186245c4438911113a37ec6fe409f801e076c7c9404580ee01ec03c88c3122e243c44e8e990c1500461a88fb0801f02f40bf867100ea01ec00781a51fa1) (q (ReplayFast.packedGroup 6 0x4bbc038422383e20b5a0dec5ef031d0586236848a82734f7c583407180c201c207ac3f1031d01c69a6816101ea302c03b839302ee088c0048d4b06fe01fc5c682d3269a01c43c887930ab61ebc0d881d1292e31d207ac0f5002e09440518d150272360c1f8807f171a0b4c12081f10379094609c85ef1b05090611180f50272360c00b846b0bf23652114c6990726488c03892770d9e0b7418b42238446063c9a642239a2a04e46c183f100fe2e3458681f505a606f64908d90827306f430a8177044604e46ca4223837a0994051934d0a2e083e2f98016837b05dc58681bd1b2a01dc6c8807f171a0b4c299813b07060e246058c75069215bc9a641bd81364d320d9c4a9002d063e28b80168317300c0168c0882ef02bc28c92cf0e55058628d803c82a3350c0168d4882931e148b190ff0f5a2d7c367413d816e045a099c5f30bfa028a058c0b10315042ea37839b038a3b1c90040718d2e0e4c587401784b2005a037c07f0201005e00b95b300e201bc099822903e245ec09e407180de08a41a8852100e2042c0e1413d8a42207c35e81c280e30534114406f845204f49f195eb2b5608a4af7814900de292c03f8071251e0942037c2290a1657bc114814900fe01c4168815102e2234409e813309de000c8b181610cca4b7c0374003871a1e443d68845226e3ac41d18e6125320abc05b856900050586af78229029201fc03881510362458c3ce92e715b60dfc1204151829257bc1c6813d04520e943d687af22c61e4c03f807105a21994716913703e208740a8850b028e01ba0a8c22925ce2b6c0048521044613ba0a4d5ef04ce06f40dd8fef0abe0524277413d802e56ca05ac4e902c1005e00b80b504521b6409981b300ee0d9c52b855104a502d600b80b5027a06cc03b413d826608a435d95ab25420dfcb0940b5827a005c03f8b6d061608a497780b4827b005c5f08ae72b56005c03f8b6d189608a409e806f005a14943788511037a0ae42778cdf0cb504f611492e70f0a14843c48511037a337c0a84017802e04f403f82751671005e09e8017026608a4107802d0de2188caa38045108a211c426807f0f3a1e4c3d98aa5031e525c10592d502ee0dfc502420f87260b5409e80170d2a08a4037820f029213bc03f8521154a06f470f81090c320c5ca268e7e8293142c114413d802e08a40a4827b005a01bc29081bd0c2e16641c982d10d2a4094b0b87910e06458c3ce8f1f109a199475d883b099239fc0f982ab0c5204f213dc14907261bc4aa388470f2608a428584ef204a094629081bc8293005c13d86f1029208a434a92ef0a4215b470f81bd1772337c30c940b1cfe45cc0d8884514360dfc2ad4149ab9208a205ac20f0291003e3118695001d005e05a82510de2005c13dc5eb029102d603f82510de2188c34a822904f2142c27780b5277a146405640b5908a20445de80b484f30ae4a55427584521efcaf14251802e08a403f92ef16720b4c11492ef00fe14840de81cd177209bc016806f098e2ce4173878521fe142c28c84ef1cf62f5200bc251002e01bc107807f06161a541148521037a07345a492e705a21e1487f87890a1613bca1b8519063230fc2e291c484a3005c037807f04de08a41c68521037a094494c87f3108a211c0dd91630f264b9c00d851102a10946114801700de17ac37886d5071a1a5409986190b8a197c15983a30f5e1e4ca8140178d2a08a401686f10c46094415c801684a308a401686f104a21c0c426954684a308a40c7825104ce06f430b82d10616337c75842678a4208a2128c22902661b6477784f506f209420c7c22900fe04cc5a486d91dde063c28584f509de0de4812827d0f8902d605a8c448267096403f95e3026609d436382290d7e09e403793630de21b0c899827b04fe153c1408ae115b6144428d814909de099c0de428184f61b1c35f827900de08a49b186f10572052497a851912b109fe13d86c70d861afc13c806f226608a49b186f1195a2b5c15c92f5029109ee36382290d7e09e403793630de21b0c8998ae719ea0ae47d1827a84fb14940de427b829209e613c827b15ce09f45f092e70f0a1b940998c4b235233d213ec6c304f909ee099827b187209ec13c8ad703ea5114656400f8712003ca21427d903e08a213dc279026608a413d86f125de153c29081bd0a1613bc12c8adb187e2f540fa940884f709ec2a7827904523db415c81f51c9509ee2a781330452146461f427984b2256412c95ab04b209e413d8ca70d8e08a435f959f0de2142c27782050a4221340de87b3269109ee13c85ad04b2153c36382290d7e567c37882e50a1613bc29081bd04ce2f541a8804a84cf04241334279826609d612c95ea84cf4edca268e2c84b3146411441338d8e096413386f104524f8c1b092110c723bbc35181330a4213bc36386c3037a0efc93c4267839608a49f18361039a148c0de4259869a08a2129c51919b90946afc822980c208a2124cfe529da0662120c38909d908c634c83930ab647c2114d5c32bca49047e2411b89d6046a112c0b702fd019e76a80671f4e3ef210cc1a52ab900b6285851d005a1b5404d8611299108465a080ac84131a4c41c4207a532398424f838d05a21ecc3c6870307460e94332818d226d076e28c81da83f7076c28c81e180c2028a0edc9bf1aa107361b0804e836f) (ReplayFast.packedGroup 6 0x22e0308bb7011601020ecc0610c6a251a0ebc54100d1073ea208068839b13340344169843a05a20e0c90d00d1066617986888327014429741118ad202dc08841798a7e01a20b3c15f029f48240344111854a045a07dc30b14be17d2079c8d71219029e02b88b5125a244c5d788f880a30de435e86bb00d20b1402881cf078e0f2c0d281ad08e6064c0a787d280a303cc35f8379058a0a548e6829d01f6092c19e86bb0cfe0ec402880a681f70de416280fb0d7a0f1c109863f0fae1f94a3540fb81e61afc1bc82c5052a473435e839d0e2a12d431d866303ae03ec1e3924d0fce495a07dc6bb076252fa079c6bd06f203cc121824524bd03ce25a875b0d7609bc1ce83b104320ebc11b81a9050a1c5420e926924ae49340d687250c7e19142398111092e1c7a060c517058a582c0e880c106f209240799201161211cc0d28069035a1f4a079c1d106f20b14b0580c1049228341bd8ef081831b7c281406585f64cac03280c11b9600240f340c19b963584079869700ca322c03f8ba307120b4c06086d1108a21343ce87b306de0e940d88178818301fc5d182d300ca322c1c481710a5603ec8b1879d05d20b9ca2a836f018200ec0ec81670e8e1d740fc826f03cd03ee2ab806519160e2403f8ba30f5a0e940d895c71c4a036c28b890d2412382c1da819881e735840328c8b00fe2e8c6d0838901e625942af8c21108a0b447f7879d036205e41b74065873a070403280fa83831fc4645417780465822032c06503fa372a032c39d02ee308403f8ba305a209bc36f81d106f215ec0b88dc716ce54dc16481cd1b960e0c23981e50d32156c75f8e770f2202dc18a82a100ca07020bbcc8b146e05dc64541fd9b860de40e8807f174608c451b8c2083cf501458f8c8b2b763684695854b00d2133428b85071ac21a5c03f8ba303b6036c48694911042079c0af8e8d0dd201ec0d8827103325194026855706b5079e28b84cd1c9a062a0edce250ace057c3c287050a8105de69587f102ed03ce1c48da11ac2259442687b301e6453c4ee40f39b420e246b08965109a1ecc422879d01e62e8c1d281b1256a05e49a341cd94f62c2a03dc07b256906660cc837f0bd20df46e58b1f1746322c0af95bb248a4ad43ce87ad074609c413b95bb04d2079a0c5c1fd032105e68b1856701b6057c0c8817913ba06ec6d0851703f905e629591630ace0edc3a380c1168200ec3978171024e03920bbc54b00d1059661783931bb9058e1a7824d09ba0f720a8cf210a723d5a09cc139189a14642a78c5e827301846334123a5da2fda04fc0110b2501e6308809b0f0d01de98483dc80e31a9435c406980e209440348c5080e301c4285817706f2027c09c812704b201c412885750246072c00b8077180235040848079095207346bd407982720944038825903960d840e6807880ef01dc12885790272048c12c81cb002e01c4253816302a2157c1b081cd097243420a8c25900e2005c0a893e30be6076a0b1c259027201c40e5816327c607340ed85eb1a91058e12c801700e201dc1288579013e157c2f7816327c630120b1c17706f2027c09c812700e215d468e413980e2148409c412380e214640914147951a005a091c0710a16148404f8be51a16269c67e909700ed027e038834d00d201c41a886a522b231cc04f8c6f04b2083a04fc06900e2027c0a68c6c813f01a4038809f0f7e31aa04fc0710b5a01fc2bd809e81df10042049476813f1484087406980fe01a4038851916e1022e30e8a1080d301a4290807080d3022c03480ef0272027c0dd807700e20b4434c838d01ee1e3cb1081f1043a142c6a1851d028d022e034808b2806027a034c139013e06ec034807703ea03dc9bd85ad05ca01c404f857b021f207c1a8851d0d7a043a077c069027203bc04f81bb00ee07d40f640ef8272027c0dd807700e203bc168838d1dce58843d5850b21fe07ec929815081df022c038818b180a1474107409f80e2027c04580ef0a323002077c07700d2027c03882511aea00b46bd82b925ea35e204fc25100d207d403b809f1af60ae4725409f80d204e403b81f505ca01c40bb817104220b4c3c290ff0f121b949778229180101a604f8177001209440bb809f01de01c40b2806881ef0b441c686fc80d301a49b48069027206ec03b855f1fde500a034c25101de01dc09c839d00e235d46a088ff02f2300415382d102123ac428e87eb1d521e443ca87030f26005c0f981f70ad2458c3c0884d0f5e450c94c83a50746037403480f7025e058c091840f089105e6077825102ee027c038816586a214740e184b502f201ca04fc25100ee0e74583809f02ca177c57c41658a1601c2077c251027216b4045807700e203bc55c8b0705a20e34b10816481df04e42d6808b00e200b403b817706fe185412082d1071a002428e8575002e12e4077962126d103be0bb800900e203bc6a087370212392480e86b72211090604587b882cb142c57c4139934e01c42a785191381022e1288071011604e49778d808273022c0b28071005a4d9c077cd7b160e03bc6ba408b82ca022c09c8259002e1cdc3228433097201dc322807104ca0d4431c90d30be618746c3416584a209040b28253002e096628e807084a701c42f9814d105d09061208d8100ee01c40a68d8907120b4c6c7859d0645094628c80708483))) (q (ReplayFast.packedGroup 6 0x5e2140c4330501005e22480168527103c00b428b8822005a144c435002d0a1e21d8016850b10e400b4279887a005a109c447002d083621f80168413110400b41e9886e005a0f2c445002d076e2568016837b105400b418f8bf2005a034c54300d105ae2a28068827f05ac034411b8d7601a2043c49b023500de01b8086826703041604101805a536a027c07f009d03a6016813e81af007406b40af863a0c840578285008103869008010815f0c840c7828b0562077c18e86bb0c2a08a404d85170082005c28382c90a3600f4b0c828d0be603a40f0401b8632011c020822903d20a3407080af03c20a3c9cd87a9109239fc1c1834900220ac42b7854f00350386023822901c205a400d40e1808202bc147899b069201940198a51002102be13c83890cd614ca049c2d507260db2041c34927e6013c01e407da4020022008c0110aa601fc15881e51402084c03f807d015e1aec0de8101140101f6008855300fe0ac40f280af14020ad4b0d87851d760822008c07f01260a2403e820d015e1aec26681332332004414381e5037a020c34b8a0103b6036c486851701c20a4600b828b8bf20192106c28900fa02bc35d81e5037a28041c4820d0203146c0804289837a020c05781e51402146cb0c803c80070e343d68003074903d604d806503ea03d4134c921008d004605786bb1402091c149809b00ca01fc04981f5052e0bac02380f500223af20dec507140104ce50081bd01360a1c28b8133002d01b6134806d1f6e09c47df406d80da1e6a0dec1e100ca06f45004287852a154c15041e583ca154c12242858d7620140c982470aa609141588213854e0e24109428387e2005a139c84309c509b613d854f028509a68378fa904e641ca08ec69f0239091e180918e84470ac40fa81428443129c00b41138a56044a0c9c193072d05b6110824681e705b403440098012064c07980d30316028e0c9800901a6028c0c9800901a60dfc190831703cf152c03481e703ff153c12941e7894a05c416880610a9e58540d8855b0005034e252824505620a7415382ab056a157c9eb83ff0446034a079c0f3064105a62a782b081e70c5c3098047032605a434b837f060e044c35d84cd06ee0e240f081db2332036c079815f04da07ba0c5c54f057d05a600480f18556028e2a782d6808f05a40c581ff008e313c144404783ce05a40c58615008e191405182830a0e282407840a383fe0a44023828b01461a5c13483890da2213420f894284d3139418a89430146011c145838903fe0a44109d1730413146c01e41ff83ce13340b4818b008e08241ae88d50dc1062e15481690aa60c040c582890c26152c034854f03fe0a120c5c54f050a191428b8ce082d30aa413480470516062c14482b90146084c1d187af0f621eac3c986ff21fe494c0f0832700ca0ca400b84a90c9e01fc30c8a1126ca0a1c2a582d1223a44dc034855702d10ca619380650146062c1448213008e0a2c13482b907461eac87f925303c201fc3698a1103e2392a193c18b05120aa42a78285064717e40c74213808e0a2c1c480a28317084c0f38269055204fc03280470516028c2a782850a0e0a0c34b89430712133416981f503b61bf437480db0362057c28b818a814f09940f0406180c2029a032c06100c9032603080c882170184085410d80c2043201ec06100790976030825c86430184440405d80c2017218fc0610d590c76030934e81570184055406380c2018a075c06101d50c6603094a0862f0184316431580c218ba184c06128210c0e030863485b7018416d430180c229ea17fc0610e1d0bf60308f8085f70184a3f42f980c251f2179c06126890bae030887485c3018444442df80c2249a16ec0611add0b660308bfc85af01846ab42c980c22e1a15fc06119010aee0308c9c856b01845f742b180c22df2155c0611a0d0aa60308d38854f018462c42a180c234ea14ec0611a410a5e0308a64852b018454f429380c2280a148c06115390a3e0308b58851b01845a2428b80c23262144c0611bb10a1e0308c2e850b01846d7428380c235b2140c0610c0109fe0308bca84fb0184598427b80c22c5213ac06115a509a60308b2c84cf018459a425980c236ca129c061182d09460308ca0849301846ef424580c234fa120c0611ae508de0308db68463018461b422980c22eda10cc061186508360308a4083cb0184551416580c22c0a06fc061155d028e0308ddc8127018450a408380c229c203ec0611455011e03080470426030439c404780c22cb403f8a11014601940fa807d02ca011c034851716821e2c1e08a9d1a72146c049953b010600f415a820d0566037c26a8ff2808f018403e804682cb018449f407d80c201f41c18165069215bc39c407d80c201f40e8873880fb018439c806106f205c403f8a11165a028c03281f505a637742bd86df0ab62d043748791108a1e1403e86e5056648b41998349007a30bc114853122a1028e030807f1422084c0f281d10136376410c8c2f02ca377434c837905a6156c3c887e3108a0c54929915102aa087405185570c3216848cb923b0bc652b4a1c840d08520f8c6b686b102f1086603081e50136376410981d106f201fc5088ddd04620e0c2ad884524a60862118c1e51f42084a10cc99b0145084e030830083fb17bc00b41e780c2508a0f2c0610e71) (q (ReplayFast.packedGroup 6 0x9c265850900ee141c008817129b6138c25c830301de014472f87230636396c0909111008e556431e9231004208343764051809e01dc28385090022536c18184b90a1a132c271803d00a201cc391825f06750146027850d00ee141c00884cb09c61424a6d8303097200f473c831b02420144071407780ee03b40084169a1863d1414290c880ef013c284850d00fe040ca6d80db0a0e011c013850d007a1424027807f0d56132c03b84b90606044c18f854f02360afc13d803f2ab20c6c3c5825b214e0f042448dfc809f01fc2858509009d00c602380df051e0bec11480ab0061013e02780110a1a00f40b480fd01da019406d84cb09c2141c03b828302ea44bc11792d323f213e4014948908e206bc02384631dbd01de158829d054e06ec7988244809f143401e80650d56009c265850703a214241a4804f09720c0c76690c300ee0a0c111907683a313840b441c9a58e044c0bc41af823605e48cc8e3e82ef0d24027416982ee142c26584e307da141c0b48065034e02b20b4c50b02ee132c27183ed02d201940d3c1f5030f0b4c13441778a16141c013826c82db036c07f8e2500810576158822305cd04ce2a582a0814f4c040534035806a4332060c3490c720764040c0810182061a072c2d902ca0c9412040c18a3204cc06082cb01c904ce0d381330021006e00d80de825704ac7fd94211ffa0834aee8f0e825707a42178ffc821f4adc19240e58a2e1b7c49a40d78a96091206ac0d520ce083479640d5850e084c79540b384260a1c05940c183a2020205fc34900de013c31c8ed081031464008406d9f9642bc13b907680a3100caee404da03a04a482d4035a1a214e48204021a00a3d7c814802f017e04ac07287310e1a39a416690b0800f053400384dd0b421a8420084090806000c29093e304ca074c772850b141e08b401480210d12033c06880350d8645ec1cd864704723c541788261217100d613286a1141e4414116802901aa168401080cf27c63b24323823f047610a40e9803500da27f44f889f913e63fb449840218d7e0082003c265000e1004201850b0851001e35084010812100c943910b2016057401484e10a16001c06a938f0d8e1b145bc40078b421a8400380d700431af45bc400380421464001802d0601000e01085190182148400185b5021d000e01080c1009a000c350807f00a20202036c7d5041a01b20b1cf51041a437a0adc5210619055e278818f066d030626e9371018205ac0d381788183008428c83ea809b00842028519097500d677d820d1b25008601a8021080a12f2010c0350042100c25e402180ca0084026818e80430084026c5170099008600194911312481c96981570022013428d80c10041055e00180351312524490392d300fe0104032830904320b441f6826880430714010404d806a0bca009c193002500d6008800326e200d411781572aae141c225403588ae056c02691b5003a137401a404d809a03f436e82cb02d9056e22b800302b608bc11690f902ee1a9c0b1802507b600d416593f314a6061e09981a52c1500d6252839b006a061c28d84ba830f00f41868125038a3dfa01ac03502f2072408941778006056c117845700fe058c028d3712516093cab7819f00a2175c8d7416381d2102a0adc0e91312055e074806500fe000c1f685e3008e186432b86530ca249b488391130bae13840b1830d02ae056c28d8191049604fc0f88e730a92201c3c6821082c70194023859b07da058c88f868b0d5239cc25287ff21fe1dbc30486cf05f104c60af816a8007115c001817502ee0c0400bd4db0021000e22b82ff0daa142c01681af061605dc25083ed00fe14841868315030e0bac00189b913be04c405d898513960b442af87e127ae447410e910c8007000c5a88ba5015a2e0c1c69351037a04242e8884680071a7416880030272353c6b1838d03761e3c2e287f2800706f40018c8d1fda368a001c10905a20c7463c8907071a4a3c71680030ba21e548b187af0f0200fc1d2812f002d0c7608482d106162b54a8c42eb83f636fc6cd8b9d13ae32142af82d1021227220c3c1fd03f60c2c0c382eb192a27947f68daa85d70bac63d80ad139a4a3c0848a810fd6444c32c42eb8abe0c7407385830ff21fdc8b190ff1cc2261c1758ebb14750c762af830b222611ec4b288451096458c3de858311b20b44b1092e712a50c0620184b8835f0c0497781af0a420c3418ac361062506be0bb81af0a420c74285802d062a2f0c6118bf702e625d218ac315035d0c760168c0f062b115c0fe41af82ee06bc0bb851d25de12e2180c1770a3a12e217fc17705e7115c25c417788ae05da175c07f16a505de28c8176858325d40fe89768553450c1c6814882ef07840ba820f01360a849b8854b039a16140bc417583c207f403240218a32141c270858f0a3600f41868f15055207840bb801d00420494354817482ef1464283851b0b1e1384186803d1e2a12d415481e12aae0b0426e840b02ee0f7c09288bf065a533a160c09b09790aa6283851b0b1e13841868519007a3c540d19557041e07f4032809b08120b7403f9573037a0bfc7fe41758a0e146c2c784e1061a146401e8f15096a555c26e81750552007409281a91e5d0aa601480d10d121684abd4175804605d4092408b85e608dc2ac82408037022c00d4295839a) (ReplayFast.packedGroup 6 0x19400a82a70066010c28d828300fe0a3c0c381f1031e05d415d846b0215010e00a830680670054153818b002a0a9c032807f051e145c1418015034e09d2007c0150086011401982e50022004c007805b054e034c14e82b5011201ba02dc043062e003c02d8011008a0dfc00a80330026153c0f382be801f0044022804300660b94004840d001e020631f9294801f010c0198011002a01141bf830703c20c5c007831e80df010c037405b81da010e008804506fe146c02d8043002a004c252839b05b607140b740438026011428d805b0102024428b80eb0066019427183ed05a6010c04fc18f049102460098011008a146c02d8241002a094401e803302e2103403280db0ace1e143c4910f046209142a5811b048e09242f581e1225e4b4a040c51b00b6035c0e6405b807a011400a801100ca016c15380810a96046a040c01502e2091c19182ba80b70044022803302e2019400980810236091c28b805b031e0b72040c03300ca004c2a585170556016e1c4805a808b0204022808b8a2e0c5a022c03305a6019402281f5008e07a449040818066019402281f500f60114040803300ca07d400a818705060a9a040c03300ca07d400a807b054e153c28b82be80f75114023405d8d2e1b442ab8565029d011600a803300ca004c031827502ca099c022827b0a3600f428b805b80c21a5c02d828b0526017436886cf0aae1594152814f02be49147468e2503e607dc05b80c080c32e7c03d85570aca059a02ec845109a458c3ce87b31682159c41d949703e600ec06e829f0449011616982e51cf621148b1854f02b900ce019807f015e037a019c07f0642145c00982c9037a078403283210a3600f41148015051e0e2400982c9081a011c01989450c324a54146404388d607c41344029802a01fc1148389051d005604081130086018403f8013039a022c00883790a3e00f400a804700360b4c02280db09c60fb42018065124201740fa816504f6425c13340158116073404880db09c60ff41f6801100fe02bc22d80152a3a019416985e1008e007c0798029124207c4162830481230184021807f015e00441bc8047008b0b4c009831f062e0ba430e8785008a43fc08f408b8022022c0484045872601140aa815f108a053c0d0855a81230ecc080408b802a0994030806f85220c7a021c015023201bc08d804280df005408c83490026022c4208ecf00dd020e0e081cd02361aa4055804880f3210486840618022027c03f8013008e020c9f9803d00c209141558945056901869f9803d032601fc041801300c209741bc86dd059602e403c8065008e166c00a80a5013e19142e081df03ea2d04169878b0f0a24843ba86e50dee0a041f983ef0cda0394264880b01fa07fc0a0809102120754244821b1f0d0296008801327e614a203cc01529f201e204fc19304d9009e0e687cc802b020400a819304da0294032808100fe00540c981e1008e16740098011062e020c3148061013e009a052c015012703a400840158126020407780a505fa00f40f080470b3a004c11b827b017e00541294093810203bc05282fd007a011c009831f062e153c05f810d01260ad2080c0130a51029603f80af05fa18e40778081008e078400981010aae022c14a811b130201bc2ce80130116155c14a84610c0e1ea44248813029e068c05282d30e82043c8ca83930432047e129820505b1043e009824105b6139c81541018102040418b41038a9e0912080c2fd03c2011c2ce92ff108a204430482551f0a019404081e101e317ac18f40ef81020bf431c835f0a3e0762076c01301e101260e6804881b3152c08d9200819f03cc06c40498092007a060c0dd02fd02ae4bc81988113004c1558fed011101dea62801080a7137c0c1803502f1014613c8a211ff9013e10682871e89010e009806e803f11c40b5401783ea09ea009c50b0a0e005c0328509031e0c7c2858507002e142400f84cb0026010c03f826d00ca013c02381ff00a207d40ef40519ce6201c3c692e7021e08a2027c2b500fe0b54158822304d1010e03283ed05060ad4122807f0562138c06d810d07261fd200bc50d0996010c284801709c6102403940178a0e142c265801709f2072200bc50b0a12010c2838017060600f425c804f01c601440f086a70342236a028c5090a0e005c2858052809f142c28480430a0e005c18184b909f613fc0278f13041a4012027c1a3007a053c02781e9041a3d6479284012a5e0082027cf5f025e067483340178a16142400b40438a12142c00f850d008613843088bbf0136536c8de878708560142021c50b009e14240be80ed09c2141c08f81b90d7e010c0f08053841e0c7a028c1c503a6014c82b905905120a1402891e91e4d01460e281d300a6416a027c50b073e0042024c0cb08e23802021c01f09961a9c3f480cf03c60bdc1714027808e0a3406f822901560052010cf630a723d9200fc50b0a1a013c00f8403007a00840bb899b05fa030200fc01f007a008403f84cb009205dc271810304c600841a48507009e14240138042809300841a48509009e0404283802726ca010e17e81d8804f266c31c401f8a1201dc0288507004e013c0248043003e09ac204802109720c0c1a4816921324b1c784810c80ef19540274021804201dc07e801080ef0084028c04f08124742010c04f0d56)))) (q (q (ReplayFast.packedGroup 6 0x1474a76402b801200ac35281271d9a00e40ce819f067203e474f81c28073002436b802b801214640048017024e06740d0819f203a434485c802b1fca144c22a817b219100ae0938fcb00c600ac01c807308b6430a031c0171f96049c0cf90b903a605c40318005047208f483b90af00da00dc1518085028a434a031c19d203a049c0cf90b9061e0ab40cd9041018a068486887272186018c83b82431cfa4f8422a80872191018e1878181013a0f341e787652192448422a842909ca045202ec1db289d00c600992c08033005c0048c8300ba1b540168da303fa36ac350881f00fe4ee46d88c19015a27542cd82d1002635640848abb1512006408e8b17098a00c202fc5210011017603f805d1b46063c6da405d94ce02b46da805d0662017c3bc8b170b7636c40f883c880bf005c64182b90ef22c5a02ecdb5041e001c6d5405b8a320022024c51d0011011e1a8800880531a5434b81fa804300a4143802080533d847ae85391e45005e0048361002d001e004802d000d005e00b8028808b008c4628a1c8053002477786790a3a148401494ed09c500a60048eef0cf2138c0048047069a01141b093e3005214740e585210a321c8442e8a1d09b2285c065800f009254bc0d6803c808f002402380451dde19dc33c93e306c20d34014851d0396148436c83c50d8e138c2db885d09b22872023c0091dde19e41b093e30a3a1464009842f008e0b2c2608217028d011e0048eef0cf24f8c1b0834d0a3a085c4be404580120d8402f402980120d84014404383ca07a47af4041842608241438f54807b00cc01e804103ca00860108f24808343a429c9046807b084c1048150806700cc10982091eb500ce7b281e521d500a600480290db21ae433c84e301fa0de427a81c7078a0f2c0d28b33032900a60048361002f002428c851d069a3b6c29095dd062612e400994210052013c00b40299e86000c02740278012001c776401f80121a847648a0f2291006e4e689e50abe07ea008c01128a62752008c5650021005e10990c8802b07a40f28f42802315744db400f8012147401684b8801301fc0088009003e026c00a800f05760a9c2a585170366005a007c047001e006c05780090c2a004c008837f07120b4c019836d0052095415581ef0a96057c0134033803600441c4800f06fe007c0578009013604cc0e680270a36057c0d1803d2b3238940b68129025e069427183d51e2d00a600d869707120044023800f0012247c422879d06de057c01385650a6a029a013c01f0012003c30a811b029e161c884401f8012024c00a86e1001e0024089811b00ed006e00881030012091411b851701d209240d9854b002f073428d803d0012003c08d94c50a2e0dfc30a91eb0b0e16440e7814f0372068c7ce8f9109c201cc071400f80fe005400782a70012024c007801504a20a3c13a801300120aec2a5854f039a0afc28b82d3008e096c09d827f041e078414d86a90b4207c49c3926b0e5a04c2007c011001e04fc0078017001207340a7801f01421b1c0d09182802f002400b94b901b607c4074804700360bb401380150026059413e826700c61a5c0a4402785a6096c03d80970491005e00781cd002e03cc00f4017942e0022007c0d70a96050c2a580110012004c00781130556026c044400f8012004c164856501d22e7c15c80408013002401481128013004400b811b004e4804007800906fe07341d4868d01fe03341778de9019d005e007851704da003c28b801700fe0c8200bc033002e01140324027804e005c00780330026147c01e8029008609ec0b981648087009c01480170066019403f804303be01160fa807a8053145c0074027802e003c008851f06fe009c28b831f008e18740148081084611340414029802e00cc1c48015007a004c12e839b038a15d4a05901703760322013c00f0a2e07840788064802f022c007c00f062e004400b804500ca003c009802905ae0a7403f854b004e02b2014c02900fe153c2a480428053153c03f8065031e003c00482a0802f05d4032818f001e00cc0f88017053a0a8403f855104460a5c23580a2802f01940c7800f0022153c12c854b00fe00a400b80ac808b003c18b83890065010e019838900ca004c15582b10446009a014c07f023601f2007c043001e0e0c014875b01c100c608d91128053003c00a80630066011c1c4800f0052019412282830429003e00a807f00660194009851b007a003c11482c9015e037c34b8047063200c400c926303c21094146400f801e09142a5800f048a0b4c021801102e2046c12380f504cd003e1698043002205c4009800f0556152c08d824701ea0592007c043002205c403f800f0d2e011402d85650b721ac202dc0650236009c1238222808b010c008851b0066018401e8645001e01942a580d9004e07d4170805b02be4ad43ce804480b71a5c0a7805d0aae2114423884d22c61f3c3d985672a1613ca013c0270dd1010e03f806f00b6010a037d2b900c9016e02d8033002601bc155814301130a8415c806080df00cc1c4806500260a4416e83090a964914013c02702be211c02e405b8022010c032805b031e0a8202dc0af00660dfc13780130a960a4416e82df00c201141c4879d0ab64ad40af8589029d011634b83890f5a2114a4b86cf02221b42021c09f00c900ce00880430a2e) (q (ReplayFast.packedGroup 6 0x16b4001807f0095001e00186bd00e10016002802d0012012406f8049000a00b402e8011001200740248005005a003c003822102e6022200ec005005a02e2004c049000a00b40018639013e029436187612196083414381e91e92001c00490c68023001401681fb00223554024820e80230044016804900b900460fd808b005a00a402480110376007497d8d6a803b076c3118007025a190482f4011809207ec016820f13790016024800300fe0074002804b1d9e03740084005800601fc002401d800601fc42080058236012a001c04900be0014067802d000601fc05f8097279e049402282c712f90016009805f0009006e1098020802b1cb46f3803d00d100160018125003a006c3628575011e000c09280250046006c36280d1035201ac03a809b0d1200147bc81a3129606742ba85a10c7e005436194c3053208d42f1804908510056012801d000601ac03a807d011a55644018ec1006d00160018125004a008c00d809b035201ac068819d1296005411986412792001200dc003024a0094011819d0352252c00a806d012608cc3208431000b00144fb80a3217a3cfc7fc90b520aa1274157802f025e02c200ac013000601249e7400380920054016805b0972005400d80cb0d8616842db800309ca379c00a801b004e000c272801f0472051a00dc05f002a009c105802d003639f4013c015017a0124013932d0b7e017c11995de804f017c0248015017a000c27286c300da19dc2dd942100b600b425c800700ba0bc42708087009e038403b401b80fa25f2001c04d002a00b402d800301961b0c0134003809200ac00981fb0092006c107854900fe005402f8049002600b45fd8b85137a000c37d402b802a00b402d805c80370054016805b041e355200ac07f00be005405d80130072016c00d89b912ea01ec4e5855f00a5006e03f805f002a02ec0248013007200ac02d82c103fa01bc00d805280a3016c25d40158092004c01c802b002a067c2178081009e052c0a3404f800e004c024842f03420144027864100ce1c9c10494b680cf400416186cb1e91013e0098049085e017c05f867909c60fb4aee804f00cd020602d80490975005602f8049002600ac00a842f010247a4186807701ca07a482b40e5802600ac02f8049002a10bc04091e900ee0c3407281e920310396009805f002a02048f4802b009204a40954077a03601dc82c4081802600ac024842f000e0384104808081c301241434081a03642fc82c84e100ef04a47fe401580923c5427095b5002a0824003401580923c5427095b5002600ac5c580148073012401c802b0102038403b81fd1845038602d804901c2004c072405d803212e402e800681cb006406f8d7081c3012401c80bf012e07f46b14081809200e402f81fd13bd01de27281bd0212020201cc049007200ac02f89e4807300e4015805b185601dc00981fa80ef3fb400c403980720136009808a807300e402f8076807300e402640df83b6037a01cc02b0071037e25c8006807304242728039009206f4040c42f203500ae024802a80a70b441c693d7223a209c3f0402b8056016c06784b900a6001c11081db01be2fb41688089071a004c05c96211a09014e03f84b9020e001a015c05f00b6012400c807f015a014c07080e5031e00ac04040e58092016c07240e180b6012400c805301c203960c78c0e81c3016c06780b900b6012400c807f015a004c001884119fe042406e901e80071a6416880db002607040188003021204a404580f7071a07c43b6878e8007406c0018287000d014e009805b019e30544e88d5500a6042404390168173017c02484b905e2001a04fc01903ba188c68f405380a60e3460a4067a17e57747a14037806e019c04f90aa806f019c04f9075217a00dc7e14017802e02e45f840df80ba006206ec5590aca0062021c0431eb20834873400982b6002200bc01701f501c6038800881b3005c100402d805a002205ec0bd0011035e00b824e81a707ac00440cf84ae002202ac01700a90336004801708c9032e76480088193053400440c5802e0b3a060c01712d902fe8ac80088173005c52f40af972a0022055c0171265029e70f8008814b207c00440a3802e11ea050c01704c1027e00b8ab0813b1ad4004409b8d66002204bc6a30011024e35080088123005c643408b802e04e2044c01718ad021e00b839a8107005c6444081802e31e203ec017059901ee00b898480f3005c4c14077802e263a039c017192d01be00b898680db1ae40044065802e2b3a031c0171781014e00b8c7e809b005c5e64039802e325201ac017190500ae34c82a88023358c2ae8d4e800f002428e80090a42002401a80130a32004400380392192577402740078012005c28c80350d42095c01586b9000e00c4864804f1fca1c9c0cb815720b500ae0048519002600d4008c1c10056004403c4035806a138486181e5044e3d1201cc00900261cb428c802b0c3e0bd48684035a19207a427090c2805700ac02480390dea004c01a872d09c205a201ac0090a32005c01a905b007200ac37a812703a606840294039a6d600d6024802b020a051c0d584ff0e5a068c01a814e8057002428e8127005600e402694ed1ffd00e6004850b0012005c09381a3007200ac82d8ecd0a3214747f28af303860644977814d066e083c07340398012) (ReplayFast.packedGroup 5 0x57744b980b3204500ae02480188053153c00b402780be004c02d937d136d009600980250092016c02f80a701a60b1c30c8027071a0b4494c87df143e008c0f8821d136e0254126854923d20702013c0130aed009602f805b005a004c012897117ea048c0dd81ec804b016c02f8027005a004c1c680291372353c01181bb229e1fcc73080250f5900a61c6805f002600a4422802322c64b9c4a640298126016c02f80270b360b441c686990092004c2e086cf1cc2081c30c85570ce6130c296817902361cb47e38136804f00b40098bf91aba26ec6a9838d251e06ec0118a6d01ee537c0fa811b015e2bfa012c5570d321e7495a902f02be14c430181d709860daa005c04900020034311800b0c5230b2005c02d001a000431481fd18390006000862912850006000804903f9000631480010122000431186290015000600082d1004e009489b4027871a0b4431886330d2a1724014879f0f3a44f43c987ad1c5a0e944aa802680531a543198631000201642e48029205e00ac138911c8057155c1c682d124ee529c0af87ad104a527426181d680530b4417380f70fd64f5c4148785056e1b9437b80c709d2054c0dd81890a6e49da013c38d05a21e7c3d1879d227a1d0442687ad2286030c73083a5016a0e8a012c7910f26458c3ce87af036d000631486230c3200040058083014e0192005c02d00e5000616886230c661a541c6802500ae0004005809915961fac3c981f90f5e1d741d383a2804b188c1c682d10c6218cc01285c5226d00963c987af074a04f41d1402385a22114423884d22c61e4c3d982e92a1638b2001c23f0005008604e8002803f0a1c1098f108023016c008401d803a08240f490dc803b436414390d68037006c10481e51e9d006e86c82131e9500460098010802b0a1c1068f648023000c02484bb008e067c0d080110e4e4dc46f384dd02f2015406e819b0042006c10690ee8023000c023807f012600443ad822b000a052c06682728023000c0ac819b1fca0054002400f815a0314374400d808e000a004c21f054a287a003c599000e07cc0fb80b7001207d41c682d10d32003c02c800d1596287c3c886230c521f2c41282bd010a1dec3c191e50b6207f439487630afa14b42aa831102c1003e05b800705a2045c09a91a70e9615f44228847037e458c3c987a480130b4434c849f0ac24a64422884722c620943c991431c5a04a40c28755037d001e2cc838d05a21a649eb8e610fc23aa43f68fef03e607d40fb8845043e02dc8b1914312aa06143be85eb0579001602080428007016c024800500be004c001807f000e032402540058026017c0248007000a))) (q (q (ReplayFast.packedGroup 4 0x21c005867f0d061a1c26e81cd099e003c06085590066004c04380010042017c005867f0d061a1c26e81cd099e003c7f2800326ba54bc00b89e701b208847ec400f8036000c9ae89e70039002e02f8001001e002c050801901aa00140da84e10156001c0d181910ed6175a003c007003e038a00cc05f002b5774139400b80be0004043800b2bba0072005c00b01a9003e010801300fe1cb406b822a801700242bf801521bd002686e820d1e9d001e06a80b306750006000805b01890006000805b001d0006009807f0016022c016800100b6356401280ac8003004c00581fb00b601fc0458bf51ab202b4a0c8d4f27d600040548e7f28164a44004884d083e001a007c0130016022c6ac8bf527d601fc0568d55004e008c48f8d5280170124028805b001e01fc0d0800b0159003e02d820300b600ac005c2d3010e017c02480190d2e00bc030800b0d2e131406e87ed21ca1b441438e91108d002e159804900320b940a7815f001e3a34928879f0f461e4c42686cf0da2186424f800b0cc20634a818649182900be03180792c2e3ac40a78eb70f2100ae2ab82d3005600d40318ea90212017c03c402b802621040e682d30aae0b94043802b0d2e01843688845109a458c3d9841f042200fc1d2803b01b602dc3cb84e31d52017c02481ab244e) (ReplayFast.packedGroup 2 0x4c0d081b101162ffc39d815f0a92053a001c0490005001e0148000800b046c14a837508e1000e00192e10001000e02f80010af6004c0018841039a00540098021000600042bd88410236002c02f81ab010e001406a84e1000e02842c08008801701fc1154007839a138c01895dd000d000e00980210002)) (q (ReplayFast.packedGroup 1 0x684024842f000a002c2ae819b029d0016001800100260684003807f0022021c21780090042002c2ac80048017058c86f872703d2436a004c0010006) (ReplayFast.packedGroup 0 0x68013010e00040018011000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42861 : (runProg 6 (evenMask 217) (s42861,get4 s42861 0) p42861).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z516 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4493 := (m.poolC true [35, 50] [2] 0 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4653 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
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
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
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
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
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
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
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
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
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
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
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
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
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
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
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
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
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
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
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
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  intro h28 h29 h30 h46 h52 h64 h79 h84 h93 h102 h106 h108 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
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
  have u20 := (R u84 Z970 84)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have good : Claims4 f s42861 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3776,(R Z7134 u28 28),(R u1 Z3 1)⟩,⟨Z895,Z4932,Z895,Z895⟩,⟨(R u106 Z1746 106),Z5481,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u52 (R Z2691 u20 20) 52),Z6028,(R u52 (R Z2691 u20 20) 52),(R u52 (R Z2691 u20 20) 52)⟩⟩,⟨⟨Z265,(R Z4209 u102 102),(R Z7588 u28 28),Z265⟩,⟨Z1103,Z5037,Z1103,Z1103⟩,⟨(R u46 Z1933 46),Z5636,(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨(R u121 Z2960 121),Z6356,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u106 Z486 106),Z4623,(R u106 Z486 106),(R u106 Z486 106)⟩,⟨(R Z1336 u122 122),Z5282,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R u108 Z2225 108),(R Z5719 u102 102),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3337,Z6719,Z3337,Z3337⟩⟩,⟨⟨(R Z673 u30 30),Z4829,(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R Z1547 u93 93),Z5383,(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨(R u46 Z2469 46),Z5825,(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3550,Z6896,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3830,(R Z7256 u28 28),(R u65 Z23 65)⟩,⟨(R Z938 u20 20),Z4959,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1791,Z5497,Z1791,Z1791⟩,⟨Z2829,Z6108,Z2829,Z2829⟩⟩,⟨⟨(R u7 Z312 7),Z4307,Z7653,(R u7 Z312 7)⟩,⟨(R u7 Z1135 7),(R Z5055 u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2030,(R Z5652 u127 127),Z2030,Z2030⟩,⟨(R u121 Z3046 121),Z6432,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z535,(R Z4707 u127 127),Z535,Z535⟩,⟨Z1372,(R Z5302 u127 127),Z1372,Z1372⟩,⟨(R u108 (R u106 Z2284 106) 108),(R Z5736 u102 102),(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨Z3384,Z6771,Z3384,Z3384⟩⟩,⟨⟨(R u79 (R u71 Z740 71) 79),Z4847,(R u79 (R u71 Z740 71) 79),(R u79 (R u71 Z740 71) 79)⟩,⟨(R (R Z1627 u28 28) u30 30),Z5405,(R (R Z1627 u28 28) u30 30),(R (R Z1627 u28 28) u30 30)⟩,⟨(R u121 Z2535 121),Z5841,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3594,Z6937,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3880,(R Z7357 u28 28),(R u65 Z62 65)⟩,⟨(R u84 Z1007 84),Z4989,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u52 Z1830 52),Z5592,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R (R (R Z2876 u87 87) u103 103) u127 127),Z6200,(R (R (R Z2876 u87 87) u103 103) u127 127),(R (R (R Z2876 u87 87) u103 103) u127 127)⟩⟩,⟨⟨(R u1 Z392 1),Z4439,(R Z7742 u28 28),(R u1 Z392 1)⟩,⟨(R Z1207 u20 20),(R Z5218 u117 117),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R (R Z2081 u72 72) u103 103),Z5678,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨(R u126 Z3199 126),Z6516,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z577,(R Z4747 u117 117),Z577,Z577⟩,⟨Z1421,(R Z5323 u117 117),Z1421,Z1421⟩,⟨(R Z2344 u110 110),Z5789,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3437,(R Z6840 u28 28),Z3437,Z3437⟩⟩,⟨⟨(R Z782 u15 15),Z4876,(R Z782 u15 15),(R Z782 u15 15)⟩,⟨Z1653,Z5436,Z1653,Z1653⟩,⟨Z2613,(R Z5857 u117 117),Z2613,Z2613⟩,⟨Z3644,Z6986,Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z159,(R Z4047 u127 127),Z7453,Z159⟩,⟨(R u29 Z1041 29),(R (R Z5008 u102 102) u117 117),(R u29 Z1041 29),(R u29 Z1041 29)⟩,⟨Z1871,Z5619,Z1871,Z1871⟩,⟨(R Z2927 u116 116),Z6272,(R Z2927 u116 116),(R Z2927 u116 116)⟩⟩,⟨⟨Z454,(R Z4523 u102 102),Z7781,Z454⟩,⟨(R u121 Z1277 121),(R Z5254 u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 (R u106 Z2177 106) 108),(R Z5694 u117 117),(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨(R Z3315 u127 127),Z6620,(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R u29 Z605 29),Z4793,(R u29 Z605 29),(R u29 Z605 29)⟩,⟨(R u84 Z1438 84),Z5356,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2409,Z5805,Z2409,Z2409⟩,⟨Z3500,Z6866,Z3500,Z3500⟩⟩,⟨⟨(R u65 Z845 65),Z4895,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1698 65),(R Z5453 u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2661 u116 116),Z5956,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3716,Z7048,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3789,Z7176,(R u1 Z7 1)⟩,⟨(R u84 Z902 84),Z4944,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u106 Z1758 106),Z5485,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6044,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z270,Z4245,(R Z7592 u28 28),Z270⟩,⟨Z1114,(R Z5041 u127 127),Z1114,Z1114⟩,⟨(R u46 Z1942 46),Z5640,(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R (R u121 Z2964 121) u122 122),Z6372,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨Z503,Z4651,Z503,Z503⟩,⟨(R Z1340 u122 122),Z5286,(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R u108 (R u106 Z2270 106) 108),(R (R Z5724 u102 102) u127 127),(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,⟨Z3352,Z6726,Z3352,Z3352⟩⟩,⟨⟨Z683,(R Z4834 u117 117),Z683,Z683⟩,⟨(R u29 Z1557 29),Z5390,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u108 Z2487 108),Z5829,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3566,Z6905,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z3841,Z7273,(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z943,Z4963,Z943,Z943⟩,⟨(R (R Z1813 u67 67) u103 103),Z5501,(R (R Z1813 u67 67) u103 103),(R (R Z1813 u67 67) u103 103)⟩,⟨Z2836,Z6124,Z2836,Z2836⟩⟩,⟨⟨(R u7 Z335 7),Z4335,Z7673,(R u7 Z335 7)⟩,⟨(R u7 Z1143 7),Z5201,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2042,(R Z5657 u102 102),Z2042,Z2042⟩,⟨(R u121 Z3059 121),(R Z6456 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z547,Z4723,Z547,Z547⟩,⟨Z1378,(R Z5306 u127 127),Z1378,Z1378⟩,⟨(R u108 Z2293 108),(R Z5740 u102 102),(R u108 Z2293 108),(R u108 Z2293 108)⟩,⟨Z3390,Z6784,Z3390,Z3390⟩⟩,⟨⟨(R u79 (R u71 Z748 71) 79),(R Z4852 u102 102),(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5410,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2548 121),Z5845,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3613,Z6952,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3884,Z7383,(R u65 Z66 65)⟩,⟨(R u84 Z1017 84),Z4994,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1840 u44 44),Z5596,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u52 Z2885 52),Z6216,(R u52 Z2885 52),(R u52 Z2885 52)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4455 u117 117),(R Z7749 u28 28),(R u65 Z415 65)⟩,⟨Z1223,Z5235,Z1223,Z1223⟩,⟨(R u57 Z2099 57),Z5682,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u126 (R (R Z3210 u110 110) u122 122) 126),(R Z6544 u28 28),(R u126 (R (R Z3210 u110 110) u122 122) 126),(R u126 (R (R Z3210 u110 110) u122 122) 126)⟩⟩,⟨⟨(R u108 Z582 108),Z4772,(R u108 Z582 108),(R u108 Z582 108)⟩,⟨(R u84 Z1425 84),Z5340,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u62 (R u46 Z2351 46) 62),Z5793,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3446,(R Z6847 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u79 Z788 79),(R Z4882 u127 127),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1657,Z5440,Z1657,Z1657⟩,⟨Z2626,(R Z5861 u127 127),Z2626,Z2626⟩,⟨Z3651,(R Z6995 u28 28),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4091,Z7487,(R Z165 u20 20)⟩,⟨(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117),Z5022,(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117),(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117)⟩,⟨Z1893,(R Z5624 u127 127),Z1893,Z1893⟩,⟨(R u57 Z2939 57),Z6296,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u106 Z470 106),(R Z4535 u102 102),Z7803,(R u106 Z470 106)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5259 u102 102),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2202,(R Z5698 u117 117),Z2202,Z2202⟩,⟨Z3320,Z6644,Z3320,Z3320⟩⟩,⟨⟨(R u79 Z626 79),Z4797,(R u79 Z626 79),(R u79 Z626 79)⟩,⟨(R u29 Z1461 29),Z5360,(R u29 Z1461 29),(R u29 Z1461 29)⟩,⟨Z2418,(R Z5810 u127 127),Z2418,Z2418⟩,⟨Z3506,Z6884,Z3506,Z3506⟩⟩,⟨⟨(R u65 Z853 65),(R Z4899 u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1704 65),(R Z5458 u102 102),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2665,Z5972,Z2665,Z2665⟩,⟨Z3742,Z7063,Z3742,Z3742⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3803,(R Z7228 u28 28),(R u1 Z13 1)⟩,⟨(R u84 Z906 84),(R Z4948 u117 117),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1770,Z5489,Z1770,Z1770⟩,⟨(R u126 Z2809 126),Z6060,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),Z4263,Z7636,(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨Z1121,Z5045,Z1121,Z1121⟩,⟨(R u7 Z1986 7),Z5644,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3021 57),Z6400,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z516 u15 15),Z4663,(R Z516 u15 15),(R Z516 u15 15)⟩,⟨Z1361,Z5293,Z1361,Z1361⟩,⟨(R u108 Z2274 108),(R (R Z5728 u102 102) u117 117),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3359,Z6741,Z3359,Z3359⟩⟩,⟨⟨(R Z700 u110 110),(R Z4838 u102 102),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u29 Z1564 29),Z5397,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u108 Z2499 108),(R Z5833 u117 117),(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨Z3574,Z6912,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3860,Z7298,(R u1 Z38 1)⟩,⟨Z958,(R Z4980 u102 102),Z958,Z958⟩,⟨(R (R Z1817 u67 67) u103 103),(R (R Z5505 u117 117) u127 127),(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨Z2842,Z6168,Z2842,Z2842⟩⟩,⟨⟨(R u7 Z339 7),Z4347,Z7713,(R u7 Z339 7)⟩,⟨(R u7 Z1149 7),Z5209,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2053,(R Z5661 u102 102),Z2053,Z2053⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z6472,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4734,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1385,Z5310,Z1385,Z1385⟩,⟨(R u46 Z2299 46),(R Z5744 u102 102),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3417,Z6795,Z3417,Z3417⟩⟩,⟨⟨Z758,(R Z4857 u102 102),Z758,Z758⟩,⟨Z1638,(R (R Z5414 u117 117) u127 127),Z1638,Z1638⟩,⟨(R u52 Z2576 52),(R (R Z5849 u117 117) u127 127),(R u52 Z2576 52),(R u52 Z2576 52)⟩,⟨Z3617,(R Z6972 u28 28),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3999,Z7428,(R u65 Z70 65)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z4998 u117 117),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u108 Z1849 108),(R Z5601 u102 102),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2907,Z6240,Z2907,Z2907⟩⟩,⟨⟨(R u65 Z427 65),Z4485,(R Z7760 u28 28),(R u65 Z427 65)⟩,⟨(R u57 Z1239 57),(R Z5243 u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z5686 u127 127),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z6568 u28 28),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u108 Z587 108),Z4777,(R u108 Z587 108),(R u108 Z587 108)⟩,⟨(R u84 Z1429 84),Z5346,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u62 (R u46 Z2364 46) 62),Z5797,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3469,Z6853,Z3469,Z3469⟩⟩,⟨⟨Z800,Z4886,Z800,Z800⟩,⟨(R u1 Z1666 1),Z5445,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2651,(R (R Z5865 u117 117) u127 127),Z2651,Z2651⟩,⟨Z3665,Z7003,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z4107 u117 117),(R Z7512 u28 28),(R u84 Z187 84)⟩,⟨Z1077,Z5027,Z1077,Z1077⟩,⟨(R (R (R (R Z1920 u69 69) u102 102) u103 103) u117 117),(R Z5628 u117 117),(R (R (R (R Z1920 u69 69) u102 102) u103 103) u117 117),(R (R (R (R Z1920 u69 69) u102 102) u103 103) u117 117)⟩,⟨(R u57 Z2947 57),(R Z6312 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z477,(R (R Z4551 u102 102) u127 127),Z477,Z477⟩,⟨Z1317,(R Z5263 u102 102),Z1317,Z1317⟩,⟨(R Z2213 u44 44),(R Z5702 u117 117),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3324,Z6672,Z3324,Z3324⟩⟩,⟨⟨Z652,Z4804,Z652,Z652⟩,⟨(R (R (R u29 Z1471 29) u30 30) u61 61),(R Z5365 u102 102),(R (R (R u29 Z1471 29) u30 30) u61 61),(R (R (R u29 Z1471 29) u30 30) u61 61)⟩,⟨Z2428,(R Z5815 u127 127),Z2428,Z2428⟩,⟨Z3527,Z6888,Z3527,Z3527⟩⟩,⟨⟨Z864,Z4922,Z864,Z864⟩,⟨Z1724,(R (R Z5463 u102 102) u127 127),Z1724,Z1724⟩,⟨(R u52 Z2671 52),Z5988,(R u52 Z2671 52),(R u52 Z2671 52)⟩,⟨Z3754,Z7077,Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3823,(R Z7249 u28 28),(R u1 Z17 1)⟩,⟨Z910,Z4953,Z910,Z910⟩,⟨Z1787,(R Z5493 u127 127),Z1787,Z1787⟩,⟨Z2825,Z6080,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z303 7),Z4287,(R Z7647 u28 28),(R u7 Z303 7)⟩,⟨Z1126,Z5049,Z1126,Z1126⟩,⟨(R u7 Z1993 7),(R Z5648 u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3031 57),Z6416,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u79 Z525 79),Z4683,(R u79 Z525 79),(R u79 Z525 79)⟩,⟨(R Z1365 u28 28),Z5298,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u108 (R u106 Z2280 106) 108),(R Z5732 u102 102),(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨Z3376,Z6756,Z3376,Z3376⟩⟩,⟨⟨(R Z704 u110 110),Z4843,(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R u79 Z1585 79),Z5401,(R u79 Z1585 79),(R u79 Z1585 79)⟩,⟨(R u57 Z2509 57),(R Z5837 u127 127),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3579,Z6925,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3864,Z7338,(R u1 Z42 1)⟩,⟨(R u84 Z999 84),Z4985,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1822,(R Z5587 u102 102),Z1822,Z1822⟩,⟨(R (R (R Z2872 u103 103) u117 117) u127 127),Z6184,(R (R (R Z2872 u103 103) u117 117) u127 127),(R (R (R Z2872 u103 103) u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4367 u127 127),(R Z7736 u28 28),(R u7 Z343 7)⟩,⟨Z1197,Z5214,Z1197,Z1197⟩,⟨(R (R Z2077 u102 102) u103 103),Z5674,(R (R Z2077 u102 102) u103 103),(R (R Z2077 u102 102) u103 103)⟩,⟨(R (R Z3119 u116 116) u122 122),(R Z6496 u28 28),(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨Z573,Z4742,Z573,Z573⟩,⟨Z1390,Z5315,Z1390,Z1390⟩,⟨Z2310,(R (R Z5748 u102 102) u117 117),Z2310,Z2310⟩,⟨Z3427,Z6820,Z3427,Z3427⟩⟩,⟨⟨Z775,Z4870,Z775,Z775⟩,⟨Z1646,Z5431,Z1646,Z1646⟩,⟨(R (R Z2608 u116 116) u122 122),(R Z5853 u117 117),(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,⟨Z3633,Z6976,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4035 u117 117),(R Z7446 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1027,(R Z5004 u102 102),Z1027,Z1027⟩,⟨Z1857,(R Z5606 u102 102),Z1857,Z1857⟩,⟨Z2920,(R Z6256 u28 28),Z2920,Z2920⟩⟩,⟨⟨Z436,Z4501,Z7771,Z436⟩,⟨(R u121 Z1265 121),Z5250,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2126 121),Z5690,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3303 126),Z6584,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u108 Z591 108),(R Z4783 u127 127),(R u108 Z591 108),(R u108 Z591 108)⟩,⟨Z1433,Z5350,Z1433,Z1433⟩,⟨Z2402,(R Z5801 u127 127),Z2402,Z2402⟩,⟨Z3488,Z6858,Z3488,Z3488⟩⟩,⟨⟨(R u1 Z817 1),(R Z4890 u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1689 65),Z5449,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2657,(R Z5869 u117 117),Z2657,Z2657⟩,⟨Z3690,Z7017,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4119 u127 127),(R Z7528 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5031,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1925,Z5632,Z1925,Z1925⟩,⟨(R u121 Z2956 121),Z6332,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u106 Z482 106),Z4613,(R u106 Z482 106),(R u106 Z482 106)⟩,⟨Z1325,Z5277,Z1325,Z1325⟩,⟨(R u108 Z2220 108),(R Z5706 u127 127),(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3328,Z6713,Z3328,Z3328⟩⟩,⟨⟨Z657,(R Z4809 u117 117),Z657,Z657⟩,⟨(R u126 Z1542 126),(R (R Z5369 u102 102) u117 117),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R Z2448 u103 103) u127 127),(R Z5819 u117 117),(R (R Z2448 u103 103) u127 127),(R (R Z2448 u103 103) u127 127)⟩,⟨Z3545,Z6892,Z3545,Z3545⟩⟩,⟨⟨(R Z887 u20 20),Z4928,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1736 u42 42),(R Z5477 u117 117),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u52 Z2678 52),Z6004,(R u52 Z2678 52),(R u52 Z2678 52)⟩,⟨Z3759,(R Z7128 u28 28),Z3759,Z3759⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3778,Z7139,(R u1 Z4 1)⟩,⟨Z897,Z4935,Z897,Z897⟩,⟨(R u106 Z1752 106),Z5482,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2732,Z6032,Z2732,Z2732⟩⟩,⟨⟨Z267,(R Z4211 u102 102),(R Z7589 u28 28),Z267⟩,⟨Z1105,(R Z5038 u117 117),Z1105,Z1105⟩,⟨(R u46 Z1935 46),(R Z5637 u127 127),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u121 Z2961 121),Z6360,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z487,Z4643,Z487,Z487⟩,⟨(R Z1337 u122 122),Z5283,(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨Z2233,(R Z5720 u102 102),Z2233,Z2233⟩,⟨Z3339,Z6720,Z3339,Z3339⟩⟩,⟨⟨Z679,Z4831,Z679,Z679⟩,⟨Z1553,Z5384,Z1553,Z1553⟩,⟨(R (R Z2479 u44 44) u64 64),Z5826,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3551,Z6898,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3833,Z7260,(R u65 Z31 65)⟩,⟨(R Z940 u20 20),Z4960,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1794,(R Z5498 u127 127),Z1794,Z1794⟩,⟨Z2830,Z6112,Z2830,Z2830⟩⟩,⟨⟨(R u7 Z313 7),(R Z4311 u127 127),Z7655,(R u7 Z313 7)⟩,⟨(R u7 Z1137 7),(R Z5056 u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2035,(R Z5654 u102 102),Z2035,Z2035⟩,⟨(R u121 Z3047 121),Z6440,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u79 Z538 79),(R Z4715 u117 117),(R u79 Z538 79),(R u79 Z538 79)⟩,⟨Z1373,(R Z5303 u117 117),Z1373,Z1373⟩,⟨(R u108 Z2286 108),(R (R Z5737 u102 102) u127 127),(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨Z3385,Z6772,Z3385,Z3385⟩⟩,⟨⟨(R u79 (R u71 Z742 71) 79),(R Z4848 u127 127),(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5406,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2541 121),(R Z5842 u127 127),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3596,Z6939,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3881,Z7364,(R u65 Z63 65)⟩,⟨(R u84 Z1008 84),(R Z4990 u127 127),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1831,Z5593,Z1831,Z1831⟩,⟨(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127),Z6204,(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127),(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127)⟩⟩,⟨⟨(R u1 Z396 1),Z4443,(R Z7743 u28 28),(R u1 Z396 1)⟩,⟨(R Z1208 u20 20),Z5219,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨Z2083,(R Z5679 u127 127),Z2083,Z2083⟩,⟨(R u126 Z3201 126),Z6524,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u108 Z579 108),Z4748,(R u108 Z579 108),(R u108 Z579 108)⟩,⟨(R u84 Z1422 84),Z5324,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R Z2345 u110 110),Z5790,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3441,(R Z6841 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R Z783 u15 15),(R Z4879 u117 117),(R Z783 u15 15),(R Z783 u15 15)⟩,⟨Z1654,Z5437,Z1654,Z1654⟩,⟨(R u52 Z2619 52),(R Z5858 u117 117),(R u52 Z2619 52),(R u52 Z2619 52)⟩,⟨Z3645,(R Z6992 u28 28),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4059,Z7455,(R Z162 u20 20)⟩,⟨Z1046,(R Z5009 u102 102),Z1046,Z1046⟩,⟨Z1879,(R Z5621 u117 117),Z1879,Z1879⟩,⟨Z2928,Z6276,Z2928,Z2928⟩⟩,⟨⟨Z461,(R Z4527 u102 102),Z7784,Z461⟩,⟨(R Z1282 u93 93),Z5255,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),Z5695,(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨Z3317,Z6628,Z3317,Z3317⟩⟩,⟨⟨(R u29 Z609 29),Z4794,(R u29 Z609 29),(R u29 Z609 29)⟩,⟨(R u84 Z1440 84),Z5357,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2412,(R Z5806 u127 127),Z2412,Z2412⟩,⟨Z3501,Z6869,Z3501,Z3501⟩⟩,⟨⟨(R u65 Z847 65),Z4896,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1700 65),(R Z5455 u102 102),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2662 u116 116),Z5960,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3718,(R Z7058 u28 28),Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3794,(R Z7192 u28 28),(R u1 Z10 1)⟩,⟨(R u84 Z903 84),Z4945,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R Z1761 u102 102),Z5486,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6048,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z290,Z4247,(R Z7594 u28 28),Z290⟩,⟨Z1116,Z5042,Z1116,Z1116⟩,⟨(R Z1947 u54 54),Z5641,(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨Z3018,Z6376,Z3018,Z3018⟩⟩,⟨⟨Z509,Z4653,Z509,Z509⟩,⟨Z1341,(R Z5288 u117 117),Z1341,Z1341⟩,⟨(R u108 (R u106 Z2271 106) 108),(R Z5725 u102 102),(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨Z3353,Z6732,Z3353,Z3353⟩⟩,⟨⟨Z686,Z4835,Z686,Z686⟩,⟨Z1558,(R Z5393 u117 117),Z1558,Z1558⟩,⟨Z2489,Z5830,Z2489,Z2489⟩,⟨Z3568,(R Z6907 u28 28),Z3568,Z3568⟩⟩⟩,⟨⟨⟨Z35,Z3854,Z7277,Z35⟩,⟨(R u84 Z945 84),Z4964,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R (R Z1814 u67 67) u103 103),(R Z5502 u127 127),(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨Z2837,Z6128,Z2837,Z2837⟩⟩,⟨⟨(R u7 Z336 7),Z4339,(R Z7688 u28 28),(R u7 Z336 7)⟩,⟨(R u7 Z1145 7),Z5202,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2044,(R Z5658 u102 102),Z2044,Z2044⟩,⟨(R u121 Z3060 121),Z6460,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z548,(R Z4727 u127 127),Z548,Z548⟩,⟨Z1379,(R Z5307 u117 117),Z1379,Z1379⟩,⟨Z2295,(R Z5741 u102 102),Z2295,Z2295⟩,⟨Z3412,Z6786,Z3412,Z3412⟩⟩,⟨⟨(R u79 (R u71 Z749 71) 79),(R Z4853 u102 102),(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,⟨Z1634,(R Z5411 u127 127),Z1634,Z1634⟩,⟨(R Z2556 u117 117),(R Z5846 u127 127),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3614,Z6953,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3885,Z7391,(R u65 Z67 65)⟩,⟨(R (R u84 Z1018 84) u116 116),Z4995,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1845,(R Z5597 u127 127),Z1845,Z1845⟩,⟨Z2888,Z6224,Z2888,Z2888⟩⟩,⟨⟨(R u65 Z418 65),Z4459,(R Z7753 u28 28),(R u65 Z418 65)⟩,⟨(R u84 Z1226 84),(R Z5236 u102 102),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z5683 u117 117),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨Z3231,(R Z6548 u28 28),Z3231,Z3231⟩⟩,⟨⟨Z583,(R Z4773 u102 102),Z583,Z583⟩,⟨Z1426,(R Z5341 u102 102),Z1426,Z1426⟩,⟨(R u62 (R u46 Z2356 46) 62),Z5794,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3447,Z6848,Z3447,Z3447⟩⟩,⟨⟨(R u79 Z790 79),Z4883,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1658,Z5441,Z1658,Z1658⟩,⟨Z2629,(R Z5862 u127 127),Z2629,Z2629⟩,⟨Z3656,(R Z6996 u28 28),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4095,(R Z7491 u28 28),(R Z166 u20 20)⟩,⟨(R (R (R Z1074 u69 69) u93 93) u117 117),Z5023,(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117)⟩,⟨Z1895,Z5625,Z1895,Z1895⟩,⟨(R u57 Z2941 57),Z6300,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z472,(R (R Z4539 u102 102) u117 117),Z7809,Z472⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5260 u102 102),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2207,Z5699,Z2207,Z2207⟩,⟨Z3321,Z6652,Z3321,Z3321⟩⟩,⟨⟨(R u79 Z629 79),(R Z4798 u127 127),(R u79 Z629 79),(R u79 Z629 79)⟩,⟨(R u29 Z1464 29),Z5361,(R u29 Z1464 29),(R u29 Z1464 29)⟩,⟨(R Z2423 u15 15),(R Z5811 u117 117),(R Z2423 u15 15),(R Z2423 u15 15)⟩,⟨Z3517,Z6885,Z3517,Z3517⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4900 u117 117) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1706,(R Z5459 u102 102),Z1706,Z1706⟩,⟨(R u52 Z2667 52),Z5976,(R u52 Z2667 52),(R u52 Z2667 52)⟩,⟨Z3747,(R Z7072 u28 28),Z3747,Z3747⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3805,Z7229,(R u1 Z14 1)⟩,⟨Z907,Z4949,Z907,Z907⟩,⟨Z1771,(R Z5490 u117 117),Z1771,Z1771⟩,⟨(R u126 Z2813 126),(R Z6064 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),Z4267,(R Z7643 u28 28),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨Z1123,(R Z5046 u127 127),Z1123,Z1123⟩,⟨(R u7 Z1987 7),Z5645,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3022 57),Z6404,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z518 u15 15),Z4665,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R Z1362 u28 28),Z5295,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u108 Z2276 108),(R Z5729 u102 102),(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨Z3372,Z6743,Z3372,Z3372⟩⟩,⟨⟨(R Z701 u110 110),Z4840,(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R u29 Z1566 29),Z5398,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2500,(R (R Z5834 u117 117) u127 127),Z2500,Z2500⟩,⟨Z3575,Z6920,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3861,Z7300,(R u1 Z39 1)⟩,⟨(R (R Z969 u67 67) u87 87),Z4982,(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨Z1818,Z5506,Z1818,Z1818⟩,⟨Z2843,Z6172,Z2843,Z2843⟩⟩,⟨⟨(R u7 Z340 7),Z4351,(R Z7733 u28 28),(R u7 Z340 7)⟩,⟨Z1182,Z5210,Z1182,Z1182⟩,⟨Z2054,(R (R Z5662 u102 102) u127 127),Z2054,Z2054⟩,⟨(R u108 Z3103 108),Z6476,(R u108 Z3103 108),(R u108 Z3103 108)⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4735,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨Z1387,(R Z5311 u127 127),Z1387,Z1387⟩,⟨(R u46 Z2300 46),(R Z5745 u102 102),(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨Z3422,Z6798,Z3422,Z3422⟩⟩,⟨⟨Z770,(R (R Z4858 u102 102) u127 127),Z770,Z770⟩,⟨Z1640,Z5415,Z1640,Z1640⟩,⟨(R (R Z2585 u54 54) u58 58),Z5850,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3619,Z6973,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4003,Z7431,(R u65 Z71 65)⟩,⟨(R (R u84 Z1022 84) u116 116),Z4999,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1851,(R Z5602 u102 102),Z1851,Z1851⟩,⟨Z2912,Z6244,Z2912,Z2912⟩⟩,⟨⟨(R u65 Z428 65),Z4487,(R Z7762 u28 28),(R u65 Z428 65)⟩,⟨(R u57 (R u29 Z1242 29) 57),Z5245,(R u57 (R u29 Z1242 29) 57),(R u57 (R u29 Z1242 29) 57)⟩,⟨(R u121 Z2121 121),Z5687,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R Z3237 u61 61),Z6572,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R u108 Z588 108),Z4779,(R u108 Z588 108),(R u108 Z588 108)⟩,⟨Z1430,Z5347,Z1430,Z1430⟩,⟨(R u62 (R u46 Z2368 46) 62),(R Z5798 u117 117),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3470,Z6855,Z3470,Z3470⟩⟩,⟨⟨(R Z810 u72 72),Z4887,(R Z810 u72 72),(R Z810 u72 72)⟩,⟨(R u1 Z1672 1),Z5446,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2652,Z5866,Z2652,Z2652⟩,⟨Z3670,Z7010,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u72 72),Z4111,Z7515,(R (R Z189 u67 67) u72 72)⟩,⟨Z1079,(R Z5028 u127 127),Z1079,Z1079⟩,⟨(R (R (R (R Z1921 u69 69) u102 102) u103 103) u117 117),Z5629,(R (R (R (R Z1921 u69 69) u102 102) u103 103) u117 117),(R (R (R (R Z1921 u69 69) u102 102) u103 103) u117 117)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6316,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z478,Z4595,Z478,Z478⟩,⟨Z1319,(R Z5265 u102 102),Z1319,Z1319⟩,⟨(R Z2214 u44 44),(R Z5703 u117 117),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3325,Z6680,Z3325,Z3325⟩⟩,⟨⟨Z653,Z4806,Z653,Z653⟩,⟨(R (R (R u29 Z1472 29) u30 30) u61 61),(R Z5366 u102 102),(R (R (R u29 Z1472 29) u30 30) u61 61),(R (R (R u29 Z1472 29) u30 30) u61 61)⟩,⟨(R u79 Z2431 79),(R Z5816 u127 127),(R u79 Z2431 79),(R u79 Z2431 79)⟩,⟨Z3530,Z6889,Z3530,Z3530⟩⟩,⟨⟨Z873,Z4924,Z873,Z873⟩,⟨Z1731,Z5473,Z1731,Z1731⟩,⟨(R u52 Z2672 52),(R Z5992 u28 28),(R u52 Z2672 52),(R u52 Z2672 52)⟩,⟨Z3756,Z7084,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3824,(R Z7250 u28 28),(R u1 Z18 1)⟩,⟨Z915,Z4954,Z915,Z915⟩,⟨Z1788,Z5494,Z1788,Z1788⟩,⟨Z2826,Z6092,Z2826,Z2826⟩⟩,⟨⟨(R u7 Z305 7),Z4291,(R Z7649 u28 28),(R u7 Z305 7)⟩,⟨Z1127,(R Z5050 u127 127),Z1127,Z1127⟩,⟨(R u7 Z1995 7),(R (R Z5649 u117 117) u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3032 57),Z6420,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u79 Z526 79),Z4687,(R u79 Z526 79),(R u79 Z526 79)⟩,⟨(R Z1366 u28 28),(R Z5299 u117 117),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u108 (R u106 Z2281 106) 108),(R Z5733 u102 102),(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨Z3378,Z6757,Z3378,Z3378⟩⟩,⟨⟨(R u79 (R u71 Z733 71) 79),Z4844,(R u79 (R u71 Z733 71) 79),(R u79 (R u71 Z733 71) 79)⟩,⟨(R (R (R Z1601 u87 87) u93 93) u127 127),(R Z5402 u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127)⟩,⟨(R u57 Z2512 57),Z5838,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3589,Z6926,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3866,Z7348,(R u1 Z43 1)⟩,⟨(R u84 Z1001 84),Z4986,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u52 Z1824 52),Z5589,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R (R (R Z2873 u87 87) u117 117) u127 127),Z6188,(R (R (R Z2873 u87 87) u117 117) u127 127),(R (R (R Z2873 u87 87) u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4427 u102 102),(R Z7738 u28 28),(R u7 Z344 7)⟩,⟨(R Z1203 u20 20),Z5215,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R (R (R Z2078 u72 72) u102 102) u103 103),Z5675,(R (R (R Z2078 u72 72) u102 102) u103 103),(R (R (R Z2078 u72 72) u102 102) u103 103)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6500,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z574,Z4744,Z574,Z574⟩,⟨Z1391,(R Z5316 u102 102),Z1391,Z1391⟩,⟨Z2336,(R Z5750 u102 102),Z2336,Z2336⟩,⟨Z3428,Z6821,Z3428,Z3428⟩⟩,⟨⟨Z777,(R Z4872 u117 117),Z777,Z777⟩,⟨Z1649,(R Z5432 u102 102),Z1649,Z1649⟩,⟨(R (R Z2610 u116 116) u122 122),Z5854,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,⟨Z3635,Z6979,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4039,(R Z7448 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u29 Z1032 29),(R Z5005 u102 102),(R u29 Z1032 29),(R u29 Z1032 29)⟩,⟨(R u108 Z1859 108),(R (R Z5607 u102 102) u127 127),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2924,Z6260,Z2924,Z2924⟩⟩,⟨⟨Z440,Z4503,Z7773,Z440⟩,⟨(R u121 Z1270 121),Z5251,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2128 121),Z5691,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3304 126),Z6592,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u108 Z592 108),Z4787,(R u108 Z592 108),(R u108 Z592 108)⟩,⟨(R u84 Z1434 84),(R Z5352 u102 102),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2403,Z5802,Z2403,Z2403⟩,⟨Z3489,Z6860,Z3489,Z3489⟩⟩,⟨⟨(R u1 Z823 1),Z4891,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1692 65),(R Z5450 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2658,(R (R Z5870 u117 117) u127 127),Z2658,Z2658⟩,⟨Z3691,Z7024,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4191,Z7531,(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5034,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u46 Z1926 46),Z5633,(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R u121 Z2957 121),Z6340,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z483,Z4615,Z483,Z483⟩,⟨Z1326,Z5279,Z1326,Z1326⟩,⟨(R u108 Z2222 108),(R Z5707 u127 127),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3331,Z6715,Z3331,Z3331⟩⟩,⟨⟨(R u46 Z659 46),Z4811,(R u46 Z659 46),(R u46 Z659 46)⟩,⟨(R u126 Z1544 126),(R Z5370 u102 102),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2454,Z5820,Z2454,Z2454⟩,⟨Z3546,Z6893,Z3546,Z3546⟩⟩,⟨⟨(R u84 Z891 84),Z4929,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R Z1738 u42 42),Z5478,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u52 Z2680 52),Z6008,(R u52 Z2680 52),(R u52 Z2680 52)⟩,⟨Z3762,(R Z7129 u28 28),Z3762,Z3762⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3780,Z7153,(R u1 Z5 1)⟩,⟨Z899,Z4940,Z899,Z899⟩,⟨(R u106 Z1753 106),Z5483,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2735,Z6036,Z2735,Z2735⟩⟩,⟨⟨Z268,Z4219,(R Z7590 u28 28),Z268⟩,⟨Z1108,Z5039,Z1108,Z1108⟩,⟨Z1937,Z5638,Z1937,Z1937⟩,⟨(R u121 Z2962 121),(R Z6364 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z493,(R Z4647 u127 127),Z493,Z493⟩,⟨(R Z1338 u122 122),(R Z5284 u127 127),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2241,(R Z5722 u102 102),Z2241,Z2241⟩,⟨Z3341,Z6723,Z3341,Z3341⟩⟩,⟨⟨Z680,Z4832,Z680,Z680⟩,⟨(R u29 Z1554 29),Z5387,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u108 Z2485 108),(R Z5827 u127 127),(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3563,Z6900,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3835,Z7266,(R u65 Z32 65)⟩,⟨(R Z941 u20 20),Z4961,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1799,(R Z5499 u117 117),Z1799,Z1799⟩,⟨Z2831,Z6116,Z2831,Z2831⟩⟩,⟨⟨(R u7 Z316 7),Z4319,Z7657,(R u7 Z316 7)⟩,⟨(R u7 Z1139 7),Z5196,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2036,(R Z5655 u102 102),Z2036,Z2036⟩,⟨(R u121 Z3048 121),Z6448,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z543 u67 67),(R (R Z4719 u117 117) u127 127),(R Z543 u67 67),(R Z543 u67 67)⟩,⟨Z1375,Z5304,Z1375,Z1375⟩,⟨(R u108 Z2287 108),(R Z5738 u102 102),(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3386,Z6774,Z3386,Z3386⟩⟩,⟨⟨(R u79 (R u71 Z745 71) 79),(R Z4850 u102 102),(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5407 u127 127),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2542 121),(R Z5843 u117 117),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3609,Z6941,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3882,Z7365,(R u65 Z64 65)⟩,⟨(R u84 Z1010 84),(R Z4991 u102 102),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u52 Z1834 52),(R Z5594 u117 117),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨Z2878,Z6208,Z2878,Z2878⟩⟩,⟨⟨(R u1 Z398 1),Z4451,(R Z7745 u28 28),(R u1 Z398 1)⟩,⟨(R u84 Z1219 84),Z5220,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u57 Z2095 57),Z5680,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3203 126),Z6532,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z580,Z4749,Z580,Z580⟩,⟨Z1423,Z5325,Z1423,Z1423⟩,⟨(R Z2346 u110 110),Z5791,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3443,(R Z6843 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u79 Z785 79),Z4880,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1655,Z5438,Z1655,Z1655⟩,⟨(R u52 Z2620 52),(R (R Z5859 u117 117) u127 127),(R u52 Z2620 52),(R u52 Z2620 52)⟩,⟨Z3647,(R Z6993 u28 28),Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z163,Z4071,Z7458,Z163⟩,⟨(R (R (R Z1070 u69 69) u87 87) u93 93),(R Z5010 u102 102),(R (R (R Z1070 u69 69) u87 87) u93 93),(R (R (R Z1070 u69 69) u87 87) u93 93)⟩,⟨Z1885,Z5622,Z1885,Z1885⟩,⟨(R Z2929 u116 116),Z6284,(R Z2929 u116 116),(R Z2929 u116 116)⟩⟩,⟨⟨(R Z462 u42 42),(R Z4529 u102 102),Z7788,(R Z462 u42 42)⟩,⟨Z1288,Z5256,Z1288,Z1288⟩,⟨Z2189,Z5696,Z2189,Z2189⟩,⟨Z3318,Z6632,Z3318,Z3318⟩⟩,⟨⟨(R u29 Z618 29),(R Z4795 u117 117),(R u29 Z618 29),(R u29 Z618 29)⟩,⟨Z1443,Z5358,Z1443,Z1443⟩,⟨Z2413,(R Z5807 u117 117),Z2413,Z2413⟩,⟨Z3503,Z6875,Z3503,Z3503⟩⟩,⟨⟨(R u65 Z849 65),(R Z4897 u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1701 65),(R Z5456 u102 102),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2663 u116 116),Z5964,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3719,Z7059,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3799,Z7197,(R u1 Z11 1)⟩,⟨(R u84 Z904 84),Z4946,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1765,(R Z5487 u127 127),Z1765,Z1765⟩,⟨(R (R Z2744 u54 54) u61 61),Z6052,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),(R Z4251 u127 127),(R Z7596 u28 28),(R (R Z294 u69 69) u72 72)⟩,⟨Z1118,(R Z5043 u117 117),Z1118,Z1118⟩,⟨(R u7 Z1981 7),(R Z5642 u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3019 57),Z6380,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R Z514 u15 15),Z4655,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1355,Z5290,Z1355,Z1355⟩,⟨(R u108 (R u106 Z2272 106) 108),(R Z5726 u102 102),(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨Z3355,Z6733,Z3355,Z3355⟩⟩,⟨⟨Z689,Z4836,Z689,Z689⟩,⟨Z1560,Z5395,Z1560,Z1560⟩,⟨(R u108 Z2497 108),(R Z5831 u127 127),(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3570,Z6909,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3858,Z7278,(R u1 Z36 1)⟩,⟨(R u84 Z947 84),(R Z4965 u127 127),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R Z1815 u67 67),(R Z5503 u117 117),(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨Z2839,Z6136,Z2839,Z2839⟩⟩,⟨⟨(R u7 Z337 7),Z4341,(R Z7690 u28 28),(R u7 Z337 7)⟩,⟨(R u7 Z1146 7),Z5205,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2047,(R (R Z5659 u102 102) u117 117),Z2047,Z2047⟩,⟨(R Z3069 u127 127),Z6464,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z551,(R Z4729 u127 127),Z551,Z551⟩,⟨Z1381,(R Z5308 u117 117),Z1381,Z1381⟩,⟨(R u46 Z2296 46),(R (R Z5742 u102 102) u127 127),(R u46 Z2296 46),(R u46 Z2296 46)⟩,⟨Z3413,Z6788,Z3413,Z3413⟩⟩,⟨⟨(R u79 (R u71 Z751 71) 79),(R Z4854 u102 102),(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,⟨Z1635,(R Z5412 u117 117),Z1635,Z1635⟩,⟨Z2560,(R Z5847 u117 117),Z2560,Z2560⟩,⟨Z3615,(R Z6961 u28 28),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3886,(R Z7413 u28 28),(R u65 Z68 65)⟩,⟨(R (R u84 Z1019 84) u116 116),Z4996,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u108 Z1846 108),(R Z5599 u102 102),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u52 Z2897 52),Z6232,(R u52 Z2897 52),(R u52 Z2897 52)⟩⟩,⟨⟨(R u65 Z421 65),Z4463,(R Z7754 u28 28),(R u65 Z421 65)⟩,⟨(R (R Z1232 u72 72) u87 87),Z5239,(R (R Z1232 u72 72) u87 87),(R (R Z1232 u72 72) u87 87)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z5684,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z6552 u28 28),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u108 Z585 108),Z4775,(R u108 Z585 108),(R u108 Z585 108)⟩,⟨Z1427,Z5343,Z1427,Z1427⟩,⟨(R u62 (R u46 Z2358 46) 62),(R Z5795 u127 127),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3449,Z6849,Z3449,Z3449⟩⟩,⟨⟨(R u79 Z794 79),Z4884,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1659,(R Z5442 u127 127),Z1659,Z1659⟩,⟨Z2632,(R Z5863 u117 117),Z2632,Z2632⟩,⟨Z3661,(R Z6998 u28 28),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4099,(R Z7502 u28 28),(R u84 Z181 84)⟩,⟨(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117),(R Z5025 u117 117),(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117),(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117)⟩,⟨Z1897,Z5626,Z1897,Z1897⟩,⟨(R u57 Z2945 57),Z6304,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u106 Z473 106),(R Z4543 u102 102),Z7818,(R u106 Z473 106)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5261 u102 102),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R Z2210 u44 44),Z5700,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3322,Z6656,Z3322,Z3322⟩⟩,⟨⟨Z632,Z4800,Z632,Z632⟩,⟨(R (R (R u29 Z1469 29) u30 30) u61 61),(R Z5362 u127 127),(R (R (R u29 Z1469 29) u30 30) u61 61),(R (R (R u29 Z1469 29) u30 30) u61 61)⟩,⟨(R Z2425 u15 15),(R Z5812 u117 117),(R Z2425 u15 15),(R Z2425 u15 15)⟩,⟨Z3519,Z6886,Z3519,Z3519⟩⟩,⟨⟨(R u65 Z856 65),Z4901,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1712,(R Z5461 u102 102),Z1712,Z1712⟩,⟨(R u52 Z2668 52),Z5980,(R u52 Z2668 52),(R u52 Z2668 52)⟩,⟨Z3752,Z7073,Z3752,Z3752⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3806,(R Z7238 u28 28),(R u1 Z15 1)⟩,⟨Z908,Z4950,Z908,Z908⟩,⟨Z1773,Z5491,Z1773,Z1773⟩,⟨(R u126 Z2816 126),Z6068,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R (R Z298 u69 69) u102 102),(R Z4271 u102 102),(R Z7644 u28 28),(R (R Z298 u69 69) u102 102)⟩,⟨Z1124,(R Z5047 u117 117),Z1124,Z1124⟩,⟨(R u7 Z1990 7),(R Z5646 u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3029 57),Z6408,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R Z519 u15 15),Z4667,(R Z519 u15 15),(R Z519 u15 15)⟩,⟨(R Z1363 u28 28),Z5296,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u108 Z2278 108),(R Z5730 u102 102),(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨Z3373,(R Z6754 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R Z702 u110 110),Z4841,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R u29 Z1568 29),(R Z5399 u117 117),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R Z2504 u110 110),Z5835,(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3577,(R Z6922 u28 28),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3862,Z7302,(R u1 Z40 1)⟩,⟨(R u84 Z997 84),Z4983,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1819,(R Z5507 u127 127),Z1819,Z1819⟩,⟨Z2848,Z6176,Z2848,Z2848⟩⟩,⟨⟨(R u7 Z341 7),Z4361,(R Z7734 u28 28),(R u7 Z341 7)⟩,⟨Z1184,(R Z5211 u102 102),Z1184,Z1184⟩,⟨Z2055,Z5672,Z2055,Z2055⟩,⟨(R u108 Z3107 108),Z6484,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4739,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨Z1388,(R Z5312 u127 127),Z1388,Z1388⟩,⟨(R u46 Z2304 46),(R (R Z5746 u102 102) u127 127),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3424,(R Z6808 u28 28),Z3424,Z3424⟩⟩,⟨⟨Z771,Z4868,Z771,Z771⟩,⟨Z1641,(R Z5416 u127 127),Z1641,Z1641⟩,⟨Z2593,(R Z5851 u127 127),Z2593,Z2593⟩,⟨Z3620,Z6974,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4007 u102 102),(R Z7444 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1023,Z5000,Z1023,Z1023⟩,⟨(R u108 Z1853 108),(R Z5603 u102 102),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2913,Z6248,Z2913,Z2913⟩⟩,⟨⟨(R u65 Z430 65),Z4491,(R Z7767 u28 28),(R u65 Z430 65)⟩,⟨(R u57 (R u29 Z1248 29) 57),(R Z5246 u127 127),(R u57 (R u29 Z1248 29) 57),(R u57 (R u29 Z1248 29) 57)⟩,⟨(R u121 Z2123 121),Z5688,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 Z3301 126),Z6576,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z589,(R Z4780 u117 117),Z589,Z589⟩,⟨(R u84 Z1431 84),(R Z5348 u117 117),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u46 (R Z2370 u42 42) 46),Z5799,(R u46 (R Z2370 u42 42) 46),(R u46 (R Z2370 u42 42) 46)⟩,⟨Z3471,Z6856,Z3471,Z3471⟩⟩,⟨⟨Z811,(R Z4888 u127 127),Z811,Z811⟩,⟨(R u1 Z1677 1),Z5447,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2655,(R Z5867 u127 127),Z2655,Z2655⟩,⟨Z3672,Z7015,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4113,(R Z7522 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1082,Z5029,Z1082,Z1082⟩,⟨(R (R (R Z1922 u69 69) u102 102) u117 117),Z5630,(R (R (R Z1922 u69 69) u102 102) u117 117),(R (R (R Z1922 u69 69) u102 102) u117 117)⟩,⟨(R u121 Z2954 121),Z6324,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u106 Z479 106),(R Z4607 u117 117),(R u106 Z479 106),(R u106 Z479 106)⟩,⟨Z1320,(R Z5266 u102 102),Z1320,Z1320⟩,⟨(R u108 Z2217 108),(R (R Z5704 u117 117) u127 127),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3326,Z6688,Z3326,Z3326⟩⟩,⟨⟨Z654,Z4807,Z654,Z654⟩,⟨(R u126 Z1539 126),(R Z5367 u102 102),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u79 Z2434 79),Z5817,(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨Z3531,Z6890,Z3531,Z3531⟩⟩,⟨⟨Z882,Z4925,Z882,Z882⟩,⟨(R Z1734 u42 42),Z5474,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u52 Z2674 52),Z5996,(R u52 Z2674 52),(R u52 Z2674 52)⟩,⟨Z3757,(R Z7097 u28 28),Z3757,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3825,(R Z7252 u28 28),(R u65 Z21 65)⟩,⟨Z917,(R Z4955 u102 102),Z917,Z917⟩,⟨Z1789,(R Z5495 u117 117),Z1789,Z1789⟩,⟨Z2827,Z6100,Z2827,Z2827⟩⟩,⟨⟨(R u7 Z306 7),Z4295,(R Z7651 u28 28),(R u7 Z306 7)⟩,⟨Z1128,(R Z5052 u117 117),Z1128,Z1128⟩,⟨(R u7 Z1996 7),Z5650,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3033 57),Z6424,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z529,(R Z4691 u127 127),Z529,Z529⟩,⟨Z1369,Z5300,Z1369,Z1369⟩,⟨(R u108 (R u106 Z2282 106) 108),(R (R Z5734 u102 102) u117 117),(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,⟨Z3380,Z6759,Z3380,Z3380⟩⟩,⟨⟨(R u79 (R u71 Z736 71) 79),(R Z4845 u117 117),(R u79 (R u71 Z736 71) 79),(R u79 (R u71 Z736 71) 79)⟩,⟨Z1606,Z5403,Z1606,Z1606⟩,⟨(R u57 Z2518 57),(R Z5839 u117 117),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3591,Z6927,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3868,(R Z7353 u28 28),(R u1 Z44 1)⟩,⟨(R u84 Z1002 84),(R Z4987 u117 117),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1825,Z5590,Z1825,Z1825⟩,⟨(R (R (R Z2874 u87 87) u103 103) u117 117),Z6192,(R (R (R Z2874 u87 87) u103 103) u117 117),(R (R (R Z2874 u87 87) u103 103) u117 117)⟩⟩,⟨⟨Z387,Z4435,(R Z7740 u28 28),Z387⟩,⟨(R Z1205 u20 20),Z5216,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R (R (R Z2079 u72 72) u102 102) u103 103),(R Z5676 u117 117),(R (R (R Z2079 u72 72) u102 102) u103 103),(R (R (R Z2079 u72 72) u102 102) u103 103)⟩,⟨(R u126 Z3195 126),Z6508,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z575,Z4745,Z575,Z575⟩,⟨Z1392,Z5320,Z1392,Z1392⟩,⟨Z2339,(R (R Z5751 u102 102) u127 127),Z2339,Z2339⟩,⟨Z3430,Z6824,Z3430,Z3430⟩⟩,⟨⟨(R Z779 u15 15),Z4873,(R Z779 u15 15),(R Z779 u15 15)⟩,⟨Z1651,Z5434,Z1651,Z1651⟩,⟨(R Z2611 u122 122),Z5855,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3641,(R Z6982 u28 28),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z141,Z4041,(R Z7450 u28 28),Z141⟩,⟨(R u29 Z1034 29),(R Z5006 u102 102),(R u29 Z1034 29),(R u29 Z1034 29)⟩,⟨(R u108 Z1862 108),Z5617,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R Z2925 u116 116),Z6264,(R Z2925 u116 116),(R Z2925 u116 116)⟩⟩,⟨⟨Z443,(R Z4511 u127 127),Z7777,Z443⟩,⟨(R u121 Z1271 121),Z5252,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u108 (R u106 Z2164 106) 108),(R Z5692 u127 127),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R u126 Z3305 126),Z6600,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z593,(R Z4788 u102 102),Z593,Z593⟩,⟨(R u84 Z1435 84),Z5354,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2404,(R Z5803 u117 117),Z2404,Z2404⟩,⟨Z3491,Z6863,Z3491,Z3491⟩⟩,⟨⟨(R u65 Z840 65),Z4892,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1694 65),Z5451,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2659,(R (R Z5871 u117 117) u127 127),Z2659,Z2659⟩,⟨Z3692,Z7026,Z3692,Z3692⟩⟩⟩,⟨⟨⟨Z247,Z4195,(R Z7568 u28 28),Z247⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5035 u127 127),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1928,(R Z5634 u117 117),Z1928,Z1928⟩,⟨(R u121 Z2958 121),Z6348,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u106 Z484 106),(R Z4619 u127 127),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨Z1328,Z5280,Z1328,Z1328⟩,⟨(R u108 Z2223 108),(R Z5717 u102 102),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3333,Z6716,Z3333,Z3333⟩⟩,⟨⟨Z663,(R Z4812 u127 127),Z663,Z663⟩,⟨(R u126 Z1545 126),(R Z5371 u102 102),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u46 Z2458 46),Z5821,(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3547,Z6894,Z3547,Z3547⟩⟩,⟨⟨(R u84 Z892 84),Z4930,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u106 Z1740 106),Z5479,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R u52 Z2683 52),Z6012,(R u52 Z2683 52),(R u52 Z2683 52)⟩,⟨Z3763,(R Z7130 u28 28),Z3763,Z3763⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3783,Z7158,(R u1 Z6 1)⟩,⟨(R u84 Z901 84),(R Z4941 u102 102),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1754,(R Z5484 u117 117),Z1754,Z1754⟩,⟨(R (R Z2740 u54 54) u61 61),Z6040,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z269,Z4227,(R Z7591 u28 28),Z269⟩,⟨Z1112,Z5040,Z1112,Z1112⟩,⟨(R u46 Z1939 46),(R Z5639 u117 117),(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u121 Z2963 121),Z6368,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z496,Z4649,Z496,Z496⟩,⟨(R Z1339 u122 122),Z5285,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R u108 (R u106 Z2269 106) 108),(R Z5723 u102 102),(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨Z3351,Z6725,Z3351,Z3351⟩⟩,⟨⟨Z681,Z4833,Z681,Z681⟩,⟨(R u29 Z1555 29),Z5388,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u108 Z2486 108),(R Z5828 u117 117),(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3564,Z6903,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3837,Z7267,(R u65 Z33 65)⟩,⟨(R Z942 u20 20),(R Z4962 u117 117),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1805,Z5500,Z1805,Z1805⟩,⟨Z2832,Z6120,Z2832,Z2832⟩⟩,⟨⟨(R (R u7 Z317 7) u15 15),(R Z4327 u102 102),Z7662,(R (R u7 Z317 7) u15 15)⟩,⟨(R u7 Z1141 7),(R Z5197 u102 102),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2041,(R Z5656 u102 102),Z2041,Z2041⟩,⟨(R u121 Z3058 121),Z6452,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z546,Z4721,Z546,Z546⟩,⟨Z1377,Z5305,Z1377,Z1377⟩,⟨(R u108 Z2288 108),(R (R Z5739 u102 102) u117 117),(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨Z3388,(R Z6783 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u79 (R u71 Z746 71) 79),(R Z4851 u102 102),(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,⟨(R (R Z1631 u28 28) u64 64),Z5409,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u121 Z2547 121),Z5844,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3610,(R Z6949 u28 28),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3883,Z7372,(R u65 Z65 65)⟩,⟨(R u84 Z1013 84),Z4993,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u52 Z1837 52),Z5595,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R u52 Z2884 52),Z6212,(R u52 Z2884 52),(R u52 Z2884 52)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4453 u117 117),(R Z7747 u28 28),(R u1 Z402 1)⟩,⟨(R u84 Z1221 84),(R Z5221 u127 127),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u57 Z2097 57),Z5681,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 Z3208 126),(R Z6536 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u108 Z581 108),(R Z4750 u127 127),(R u108 Z581 108),(R u108 Z581 108)⟩,⟨Z1424,(R Z5326 u127 127),Z1424,Z1424⟩,⟨Z2347,(R Z5792 u117 117),Z2347,Z2347⟩,⟨Z3445,(R Z6845 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R u79 Z787 79),Z4881,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1656,(R Z5439 u117 117),Z1656,Z1656⟩,⟨(R u52 Z2623 52),Z5860,(R u52 Z2623 52),(R u52 Z2623 52)⟩,⟨Z3649,(R Z6994 u28 28),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4079 u102 102),Z7469,(R Z164 u20 20)⟩,⟨(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R Z5011 u102 102) u127 127),(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117)⟩,⟨Z1888,Z5623,Z1888,Z1888⟩,⟨(R Z2930 u116 116),Z6292,(R Z2930 u116 116),(R Z2930 u116 116)⟩⟩,⟨⟨Z467,(R Z4531 u102 102),Z7798,Z467⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5257 u127 127),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2200,(R Z5697 u127 127),Z2200,Z2200⟩,⟨Z3319,Z6636,Z3319,Z3319⟩⟩,⟨⟨(R Z621 u15 15),Z4796,(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R u29 Z1458 29),(R Z5359 u117 117),(R u29 Z1458 29),(R u29 Z1458 29)⟩,⟨Z2415,Z5809,Z2415,Z2415⟩,⟨Z3505,Z6877,Z3505,Z3505⟩⟩,⟨⟨(R u65 Z851 65),(R Z4898 u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1703 65),(R Z5457 u102 102),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2664 u116 116),Z5968,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3722,Z7061,Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3801,(R Z7217 u28 28),(R u1 Z12 1)⟩,⟨(R u84 Z905 84),Z4947,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1767,Z5488,Z1767,Z1767⟩,⟨(R Z2745 u61 61),Z6056,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),Z4255,(R Z7633 u28 28),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨Z1119,Z5044,Z1119,Z1119⟩,⟨(R u7 Z1984 7),(R Z5643 u117 117),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3020 57),Z6392,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z515 u15 15),(R Z4659 u117 117),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1358,Z5292,Z1358,Z1358⟩,⟨(R u108 Z2273 108),(R Z5727 u102 102),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3357,(R Z6738 u28 28),Z3357,Z3357⟩⟩,⟨⟨Z692,(R Z4837 u127 127),Z692,Z692⟩,⟨Z1562,(R Z5396 u127 127),Z1562,Z1562⟩,⟨(R u108 Z2498 108),(R Z5832 u117 117),(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3572,Z6911,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3859,(R Z7297 u28 28),(R u1 Z37 1)⟩,⟨(R u84 Z952 84),Z4979,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R Z1816 u67 67) u103 103),(R Z5504 u117 117),(R (R Z1816 u67 67) u103 103),(R (R Z1816 u67 67) u103 103)⟩,⟨Z2840,Z6160,Z2840,Z2840⟩⟩,⟨⟨(R u7 Z338 7),Z4343,(R Z7692 u28 28),(R u7 Z338 7)⟩,⟨(R u7 Z1148 7),Z5206,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2052,(R Z5660 u102 102),Z2052,Z2052⟩,⟨Z3071,Z6468,Z3071,Z3071⟩⟩,⟨⟨Z557,(R Z4731 u127 127),Z557,Z557⟩,⟨Z1384,(R (R Z5309 u117 117) u127 127),Z1384,Z1384⟩,⟨(R u46 Z2297 46),(R (R Z5743 u102 102) u117 117),(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3415,Z6794,Z3415,Z3415⟩⟩,⟨⟨(R u79 Z754 79),(R Z4856 u102 102),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1637,(R Z5413 u117 117),Z1637,Z1637⟩,⟨(R u52 Z2564 52),(R Z5848 u117 117),(R u52 Z2564 52),(R u52 Z2564 52)⟩,⟨Z3616,Z6965,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3983,Z7425,(R u65 Z69 65)⟩,⟨(R (R u84 Z1020 84) u116 116),Z4997,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1848,(R Z5600 u102 102),Z1848,Z1848⟩,⟨(R (R Z2902 u54 54) u64 64),Z6236,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4467 u127 127),(R Z7756 u28 28),(R u65 Z422 65)⟩,⟨Z1235,Z5241,Z1235,Z1235⟩,⟨(R u121 (R u106 Z2117 106) 121),Z5685,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z6560 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z586,Z4776,Z586,Z586⟩,⟨(R u84 Z1428 84),Z5345,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u62 (R u46 Z2362 46) 62),Z5796,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3454,Z6851,Z3454,Z3454⟩⟩,⟨⟨Z796,(R Z4885 u117 117),Z796,Z796⟩,⟨(R u1 Z1663 1),(R Z5443 u102 102),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2639,(R Z5864 u117 117),Z2639,Z2639⟩,⟨Z3663,Z7001,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4103,Z7505,(R u84 Z183 84)⟩,⟨Z1076,Z5026,Z1076,Z1076⟩,⟨(R (R (R Z1919 u69 69) u102 102) u103 103),Z5627,(R (R (R Z1919 u69 69) u102 102) u103 103),(R (R (R Z1919 u69 69) u102 102) u103 103)⟩,⟨(R u57 Z2946 57),Z6308,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u106 Z476 106),(R Z4547 u102 102),Z7824,(R u106 Z476 106)⟩,⟨Z1316,(R Z5262 u102 102),Z1316,Z1316⟩,⟨(R Z2212 u44 44),(R Z5701 u127 127),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3323,Z6664,Z3323,Z3323⟩⟩,⟨⟨(R (R Z650 u69 69) u93 93),Z4801,(R (R Z650 u69 69) u93 93),(R (R Z650 u69 69) u93 93)⟩,⟨(R (R (R u29 Z1470 29) u30 30) u61 61),(R Z5364 u102 102),(R (R (R u29 Z1470 29) u30 30) u61 61),(R (R (R u29 Z1470 29) u30 30) u61 61)⟩,⟨(R Z2427 u15 15),Z5814,(R Z2427 u15 15),(R Z2427 u15 15)⟩,⟨Z3522,Z6887,Z3522,Z3522⟩⟩,⟨⟨Z859,(R Z4903 u127 127),Z859,Z859⟩,⟨Z1718,(R Z5462 u102 102),Z1718,Z1718⟩,⟨(R u52 Z2669 52),Z5984,(R u52 Z2669 52),(R u52 Z2669 52)⟩,⟨Z3753,Z7075,Z3753,Z3753⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3809,(R Z7248 u28 28),(R u1 Z16 1)⟩,⟨Z909,(R Z4951 u127 127),Z909,Z909⟩,⟨Z1782,Z5492,Z1782,Z1782⟩,⟨(R (R Z2821 u102 102) u117 117),Z6076,(R (R Z2821 u102 102) u117 117),(R (R Z2821 u102 102) u117 117)⟩⟩,⟨⟨(R u7 Z302 7),Z4285,(R Z7645 u28 28),(R u7 Z302 7)⟩,⟨Z1125,Z5048,Z1125,Z1125⟩,⟨(R u7 Z1992 7),(R Z5647 u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3030 57),(R Z6412 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z522,(R Z4671 u127 127),Z522,Z522⟩,⟨(R Z1364 u28 28),(R Z5297 u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u108 (R u106 Z2279 106) 108),(R (R Z5731 u102 102) u127 127),(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,⟨Z3375,Z6755,Z3375,Z3375⟩⟩,⟨⟨(R Z703 u110 110),Z4842,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R Z1578 u15 15),Z5400,(R Z1578 u15 15),(R Z1578 u15 15)⟩,⟨Z2507,(R Z5836 u127 127),Z2507,Z2507⟩,⟨Z3578,Z6923,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3863,(R Z7322 u28 28),(R u1 Z41 1)⟩,⟨(R u84 Z998 84),Z4984,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u52 Z1821 52),(R Z5508 u127 127),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨Z2850,Z6180,Z2850,Z2850⟩⟩,⟨⟨(R u7 Z342 7),Z4363,(R Z7735 u28 28),(R u7 Z342 7)⟩,⟨Z1196,Z5213,Z1196,Z1196⟩,⟨Z2073,Z5673,Z2073,Z2073⟩,⟨(R u108 Z3116 108),Z6492,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z4740 u102 102),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1389,Z5314,Z1389,Z1389⟩,⟨Z2308,(R (R Z5747 u102 102) u117 117),Z2308,Z2308⟩,⟨Z3425,Z6818,Z3425,Z3425⟩⟩,⟨⟨Z774,Z4869,Z774,Z774⟩,⟨Z1642,(R Z5417 u127 127),Z1642,Z1642⟩,⟨(R (R Z2607 u116 116) u122 122),(R Z5852 u127 127),(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,⟨Z3632,Z6975,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4023,(R Z7445 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u29 Z1025 29),(R Z5001 u127 127),(R u29 Z1025 29),(R u29 Z1025 29)⟩,⟨(R u108 Z1855 108),(R Z5605 u102 102),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2914,Z6252,Z2914,Z2914⟩⟩,⟨⟨(R u65 Z431 65),Z4493,Z7769,(R u65 Z431 65)⟩,⟨(R u57 (R u29 Z1254 29) 57),(R Z5247 u102 102),(R u57 (R u29 Z1254 29) 57),(R u57 (R u29 Z1254 29) 57)⟩,⟨(R u121 Z2125 121),(R Z5689 u117 117),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 Z3302 126),Z6580,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u108 Z590 108),Z4782,(R u108 Z590 108),(R u108 Z590 108)⟩,⟨Z1432,Z5349,Z1432,Z1432⟩,⟨Z2401,Z5800,Z2401,Z2401⟩,⟨Z3472,Z6857,Z3472,Z3472⟩⟩,⟨⟨(R u1 Z814 1),Z4889,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u1 Z1678 1),Z5448,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2656,(R Z5868 u127 127),Z2656,Z2656⟩,⟨Z3689,Z7016,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4115,(R Z7526 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1088,Z5030,Z1088,Z1088⟩,⟨(R (R (R Z1923 u69 69) u103 103) u117 117),(R Z5631 u127 127),(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117)⟩,⟨(R u121 Z2955 121),Z6328,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u106 Z481 106),Z4611,(R u106 Z481 106),(R u106 Z481 106)⟩,⟨Z1322,(R (R Z5267 u102 102) u127 127),Z1322,Z1322⟩,⟨(R u108 Z2219 108),Z5705,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3327,Z6708,Z3327,Z3327⟩⟩,⟨⟨(R u46 Z656 46),Z4808,(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R u126 Z1541 126),(R Z5368 u102 102),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u79 Z2440 79),Z5818,(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨Z3534,(R Z6891 u28 28),Z3534,Z3534⟩⟩,⟨⟨Z884,(R Z4926 u102 102),Z884,Z884⟩,⟨Z1735,Z5475,Z1735,Z1735⟩,⟨(R u52 Z2677 52),Z6000,(R u52 Z2677 52),(R u52 Z2677 52)⟩,⟨Z3758,Z7109,Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3829,(R Z7254 u28 28),(R u65 Z22 65)⟩,⟨Z935,Z4958,Z935,Z935⟩,⟨Z1790,Z5496,Z1790,Z1790⟩,⟨Z2828,Z6104,Z2828,Z2828⟩⟩,⟨⟨(R u7 Z309 7),Z4303,Z7652,(R u7 Z309 7)⟩,⟨(R u7 Z1132 7),Z5054,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1997 7),(R Z5651 u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3034 57),Z6428,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u79 Z531 79),Z4703,(R u79 Z531 79),(R u79 Z531 79)⟩,⟨Z1370,Z5301,Z1370,Z1370⟩,⟨(R u108 (R u106 Z2283 106) 108),(R Z5735 u102 102),(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,⟨Z3382,Z6764,Z3382,Z3382⟩⟩,⟨⟨(R u79 (R u71 Z739 71) 79),Z4846,(R u79 (R u71 Z739 71) 79),(R u79 (R u71 Z739 71) 79)⟩,⟨Z1614,(R Z5404 u117 117),Z1614,Z1614⟩,⟨(R u57 Z2524 57),Z5840,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3593,(R Z6936 u28 28),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3875,(R Z7356 u28 28),(R u1 Z45 1)⟩,⟨(R u84 Z1004 84),Z4988,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u52 Z1828 52),Z5591,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R (R (R (R Z2875 u87 87) u103 103) u117 117) u127 127),(R Z6196 u28 28),(R (R (R (R Z2875 u87 87) u103 103) u117 117) u127 127),(R (R (R (R Z2875 u87 87) u103 103) u117 117) u127 127)⟩⟩,⟨⟨(R u1 Z389 1),Z4437,(R Z7741 u28 28),(R u1 Z389 1)⟩,⟨Z1206,Z5217,Z1206,Z1206⟩,⟨(R (R (R Z2080 u72 72) u102 102) u103 103),Z5677,(R (R (R Z2080 u72 72) u102 102) u103 103),(R (R (R Z2080 u72 72) u102 102) u103 103)⟩,⟨(R u126 Z3197 126),Z6512,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u108 Z576 108),Z4746,(R u108 Z576 108),(R u108 Z576 108)⟩,⟨Z1393,Z5321,Z1393,Z1393⟩,⟨(R Z2342 u110 110),(R (R Z5752 u102 102) u127 127),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3433,(R Z6839 u28 28),Z3433,Z3433⟩⟩,⟨⟨(R Z780 u15 15),(R Z4875 u127 127),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨Z1652,Z5435,Z1652,Z1652⟩,⟨(R (R Z2612 u116 116) u122 122),(R Z5856 u127 127),(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,⟨Z3642,Z6985,Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z152,Z4043,(R Z7452 u28 28),Z152⟩,⟨(R u29 Z1038 29),(R Z5007 u102 102),(R u29 Z1038 29),(R u29 Z1038 29)⟩,⟨(R Z1867 u116 116),Z5618,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R Z2926 u116 116),Z6268,(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨Z452,(R Z4519 u102 102),Z7779,Z452⟩,⟨(R u121 Z1276 121),Z5253,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 (R u106 Z2166 106) 108),Z5693,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R u126 Z3306 126),Z6608,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z599,Z4792,Z599,Z599⟩,⟨(R u84 Z1437 84),Z5355,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2407,Z5804,Z2407,Z2407⟩,⟨Z3498,Z6864,Z3498,Z3498⟩⟩,⟨⟨(R u65 Z843 65),(R Z4893 u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1695 65),Z5452,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2660 u116 116),(R Z5872 u127 127),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3696,(R Z7043 u28 28),Z3696,Z3696⟩⟩⟩,⟨⟨⟨Z262,Z4203,(R Z7578 u28 28),Z262⟩,⟨(R (R Z1102 u30 30) u54 54),Z5036,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1931,Z5635,Z1931,Z1931⟩,⟨(R u121 Z2959 121),Z6352,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u106 Z485 106),Z4621,(R u106 Z485 106),(R u106 Z485 106)⟩,⟨Z1331,(R Z5281 u117 117),Z1331,Z1331⟩,⟨(R u108 Z2224 108),(R Z5718 u102 102),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3335,Z6717,Z3335,Z3335⟩⟩,⟨⟨(R u46 Z665 46),Z4826,(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R u126 Z1546 126),(R (R Z5372 u102 102) u127 127),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2463,(R Z5822 u127 127),Z2463,Z2463⟩,⟨Z3548,Z6895,Z3548,Z3548⟩⟩,⟨⟨(R u84 Z894 84),Z4931,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1741,(R Z5480 u127 127),Z1741,Z1741⟩,⟨(R u52 (R Z2689 u20 20) 52),Z6020,(R u52 (R Z2689 u20 20) 52),(R u52 (R Z2689 u20 20) 52)⟩,⟨Z3775,(R Z7132 u28 28),Z3775,Z3775⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42861 ok42861)
