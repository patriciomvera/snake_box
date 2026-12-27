import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s42544 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3506539) (lf 8781397859094644441110) (lf 90117)) (node (lf 125905692565637) (lf 15301640216) (lf 125905692565637) (lf 125905692565637)) (node (lf 4899512329) (lf 1117012562409111610) (lf 4899512329) (lf 4899512329)) (node (lf 9224444022773874507946) (lf 1130531060959739942) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 221195) (lf 954862082686615563) (lf 7010528451209908797478) (lf 221195)) (node (lf 103915460010125) (lf 98967589650476) (lf 103915460010125) (lf 103915460010125)) (node (lf 1728595) (lf 8486529204579442917448) (lf 1728595) (lf 1728595)) (node (lf 1117028512710705334) (lf 666607515399782408) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 7748434236364146507923) (lf 14227767307) (lf 8781532989073698357310) (lf 7748434236364146507923)) (node (lf 31339772698647) (lf 918833288486420532) (lf 31339772698647) (lf 31339772698647)) (node (lf 9224371956933029675210) (lf 8486529214475047567450) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3195157) (lf 8191237149027105013768) (lf 3195157) (lf 3195157))) (node (node (lf 156132597514260) (lf 1026919677798285336) (lf 156132597514260) (lf 156132597514260)) (node (lf 35738356228145) (lf 918834387998048310) (lf 35738356228145) (lf 35738356228145)) (node (lf 128108474425541) (lf 1103492968776024076) (lf 128108474425541) (lf 128108474425541)) (node (lf 3391803) (lf 6124994653782087483412) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1204359) (lf 3408249) (lf 7231979443291280621590) (lf 1204359)) (node (lf 15637733541) (lf 8486313007608072929308) (lf 15637733541) (lf 15637733541)) (node (lf 12175256454401242972170) (lf 7822338327135587500096) (lf 12175256454401242972170) (lf 12175256454401242972170)) (node (lf 131407344877742) (lf 1130511270421233712) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 95118293049477) (lf 12214951990) (lf 8191264187117543702566) (lf 95118293049477)) (node (lf 16040452263) (lf 8633941012189639344172) (lf 16040452263) (lf 16040452263)) (node (lf 8043744303020015894674) (lf 8412679180088710447180) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1941693) (lf 8559964864919107715080) (lf 1941693) (lf 1941693))) (node (node (lf 117110136348821) (lf 119856096591962) (lf 117110136348821) (lf 117110136348821)) (node (lf 1107989974220062870) (lf 123157382692916) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1826911) (lf 136354475212896) (lf 1826911) (lf 1826911)) (node (lf 3277083) (lf 7231790286609372577804) (lf 3277083) (lf 3277083))) (node (node (lf 4228112407) (lf 105557411708952) (lf 4228112407) (lf 4228112407)) (node (lf 14161633475) (lf 123157516910646) (lf 14161633475) (lf 14161633475)) (node (lf 7449927779) (lf 1130514567077117972) (lf 7449927779) (lf 7449927779)) (node (lf 3211591) (lf 7453223277486374420500) (lf 3211591) (lf 3211591)))) (node (node (node (lf 2483134469) (lf 117653515730955) (lf 7453250302382673575962) (lf 2483134469)) (node (lf 58827831877675) (lf 7527172387765978988572) (lf 58827831877675) (lf 58827831877675)) (node (lf 8634004080183119200394) (lf 1026926276613275712) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 2007219) (lf 138004682096696) (lf 2007219) (lf 2007219))) (node (node (lf 1695883) (lf 9329164346) (lf 8560199070791429079082) (lf 1695883)) (node (lf 864788446912544912) (lf 963864886713696300) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 6376054867) (lf 117661971955796) (lf 6376054867) (lf 6376054867)) (node (lf 3219847) (lf 6272640657369000624136) (lf 3219847) (lf 3219847))) (node (node (lf 100065692762246) (lf 15704612970) (lf 100065692762246) (lf 100065692762246)) (node (lf 34638576115739) (lf 918834384642457654) (lf 34638576115739) (lf 34638576115739)) (node (lf 123160269373654) (lf 136355146301546) (lf 123160269373654) (lf 123160269373654)) (node (lf 3260711) (lf 6272586616372495335436) (lf 3260711) (lf 3260711))) (node (node (lf 3422871587) (lf 1026930672914726936) (lf 3422871587) (lf 3422871587)) (node (lf 112713432342723) (lf 981890277923356730) (lf 112713432342723) (lf 112713432342723)) (node (lf 66527500755045) (lf 1130494776270176282) (lf 66527500755045) (lf 66527500755045)) (node (lf 3293521) (lf 909808493555810324) (lf 3293521) (lf 3293521)))) (node (node (node (lf 1122439) (lf 1026906486276390940) (lf 7010510435711887654948) (lf 1122439)) (node (lf 24741897609229) (lf 119857237147676) (lf 24741897609229) (lf 24741897609229)) (node (lf 990904631520952460) (lf 7896161336625625464904) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2023543) (lf 5460866824533992112136) (lf 2023543) (lf 2023543))) (node (node (lf 11879456905) (lf 13422878792) (lf 909831583300042808) (lf 11879456905)) (node (lf 31339638464533) (lf 8043600170231632674868) (lf 31339638464533) (lf 31339638464533)) (node (lf 16711950549) (lf 9150593984532266614870) (lf 16711950549) (lf 16711950549)) (node (lf 3293449) (lf 7231916385199915925512) (lf 3293449) (lf 3293449))) (node (node (lf 32437673615379) (lf 900805692213133336) (lf 32437673615379) (lf 32437673615379)) (node (lf 35738356244511) (lf 8412580088802280210486) (lf 35738356244511) (lf 35738356244511)) (node (lf 15772459235) (lf 1130514566271811592) (lf 15772459235) (lf 15772459235)) (node (lf 3375413) (lf 882782497342423052) (lf 3375413) (lf 3375413))) (node (node (lf 55528894275589) (lf 116556688949272) (lf 55528894275589) (lf 55528894275589)) (node (lf 7822338331541218279556) (lf 1035940071326974010) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1925227) (lf 134701180715044) (lf 1925227) (lf 1925227)) (node (lf 3318163) (lf 7231817313704694988822) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 155659) (lf 3285391) (lf 7453250300183650320406) (lf 155659)) (node (lf 161631833481250) (lf 15704342552) (lf 161631833481250) (lf 161631833481250)) (node (lf 7047028805) (lf 125352782102586) (lf 7047028805) (lf 7047028805)) (node (lf 15906676941) (lf 138000118251562) (lf 15906676941) (lf 15906676941))) (node (node (lf 1269899) (lf 12080021515) (lf 7453277330577507614758) (lf 1269899)) (node (lf 8707655931444491223180) (lf 7084369473998944649260) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6107619411) (lf 8634112164368642523208) (lf 6107619411) (lf 6107619411)) (node (lf 1693419988264484920) (lf 8191020976244990836744) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 46731190542357) (lf 1008923973604081750) (lf 8781650082664010203198) (lf 46731190542357)) (node (lf 93696104730989123407855638) (lf 9150539922645040398388) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9224371956382669815962) (lf 8634112174264247173210) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3162391) (lf 8560199052099731406856) (lf 3162391) (lf 3162391))) (node (node (lf 10537361549) (lf 1116991671687872536) (lf 10537361549) (lf 10537361549)) (node (lf 106115691421873) (lf 954863185017077814) (lf 106115691421873) (lf 106115691421873)) (node (lf 130307766132901) (lf 1130534357749841932) (lf 130307766132901) (lf 130307766132901)) (node (lf 3162431) (lf 7231799298206673846292) (lf 3162431) (lf 3162431)))) (node (node (node (lf 1335435) (lf 3219847) (lf 8781505945485701529622) (lf 1335435)) (node (lf 11879620745) (lf 819740897981153308) (lf 11879620745) (lf 11879620745)) (node (lf 113813212455107) (lf 8486466149786613104704) (lf 113813212455107) (lf 113813212455107)) (node (lf 1076488969238724782) (lf 1130531061630828592) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 7526974222789667537028) (lf 109960491499578) (lf 7453277332776530870314) (lf 7526974222789667537028)) (node (lf 1369129474381414416) (lf 109962706092076) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 1531270608053633044) (lf 981896877409255500) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 8523735103) (lf 7010456377123196321800) (lf 8523735103) (lf 8523735103))) (node (node (lf 954862087519248530) (lf 123154631475296) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 66524279136309) (lf 125356405981236) (lf 66524279136309) (lf 66524279136309)) (node (lf 53332690001951) (lf 9150621013826612281444) (lf 53332690001951) (lf 53332690001951)) (node (lf 3440925) (lf 8781316788803793485836) (lf 3440925) (lf 3440925))) (node (node (lf 15100780689) (lf 136347495383064) (lf 15100780689) (lf 15100780689)) (node (lf 46734412128323) (lf 126456051843126) (lf 46734412128323) (lf 46734412128323)) (node (lf 7986798631) (lf 1130493676490096662) (lf 7986798631) (lf 7986798631)) (node (lf 3342663) (lf 6494019607249497178132) (lf 3342663) (lf 3342663)))) (node (node (node (lf 4630814725) (lf 1105944) (lf 909811792090693658) (lf 4630814725)) (node (lf 10994736881380117200906) (lf 9150503880653881835548) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1679437) (lf 128655746220096) (lf 1679437) (lf 1679437)) (node (lf 2023603) (lf 1130525565012131902) (lf 2023603) (lf 2023603))) (node (node (lf 927837190414745734) (lf 12885426187) (lf 909823886718599216) (lf 927837190414745734)) (node (lf 3959873587) (lf 8634085127377715462188) (lf 3959873587) (lf 3959873587)) (node (lf 14967038103) (lf 1026937271729553492) (lf 14967038103) (lf 14967038103)) (node (lf 3285391) (lf 7231871349203642138632) (lf 3285391) (lf 3285391))) (node (node (lf 13745439023113) (lf 16644104312) (lf 13745439023113) (lf 13745439023113)) (node (lf 1414164371814629402) (lf 1008906378532044854) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1843297) (lf 1130480481410842632) (lf 1843297) (lf 1843297)) (node (lf 3195179) (lf 7453223273088327909388) (lf 3195179) (lf 3195179))) (node (node (lf 12013838499) (lf 954875276826345496) (lf 12013838499) (lf 12013838499)) (node (lf 125907840311491) (lf 12885426234) (lf 125907840311491) (lf 125907840311491)) (node (lf 1621353597059760200) (lf 137999044509722) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3424597) (lf 7453340371076686266388) (lf 3424597) (lf 3424597)))) (node (node (node (lf 40133852209157) (lf 963864887586111532) (lf 792723698129174564) (lf 40133852209157)) (node (lf 1351106279510409228) (lf 126454307012636) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1062970472097415308) (lf 8043744296414825070664) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 8121147447) (lf 6124949611188743929864) (lf 8121147447) (lf 8121147447))) (node (node (lf 1812111379) (lf 963882479772155980) (lf 909834881834975288) (lf 1812111379)) (node (lf 1387139475112755220) (lf 864790088797077556) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 136354475983060) (lf 126458199326806) (lf 136354475983060) (lf 136354475983060)) (node (lf 3244301) (lf 855758700152291336) (lf 3244301) (lf 3244301))) (node (node (lf 85231410240267290920763402) (lf 1053928081825431576) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 69823216705567) (lf 9150449851752004452406) (lf 69823216705567) (lf 69823216705567)) (node (lf 15504007363) (lf 1130534357481406472) (lf 15504007363) (lf 15504007363)) (node (lf 3506485) (lf 1071933684510556172) (lf 3506485) (lf 3506485))) (node (node (lf 11611185315) (lf 14362001432) (lf 11611185315) (lf 11611185315)) (node (lf 8412670172896167501956) (lf 112158642372666) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1630361895557480490) (lf 1130525563267301412) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3424613) (lf 6125057705276382412822) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 548883) (lf 3359091) (lf 7453277321781414592534) (lf 548883)) (node (lf 12282290339) (lf 136347898544152) (lf 12282290339) (lf 12282290339)) (node (lf 13490495625) (lf 15704342586) (lf 13490495625) (lf 13490495625)) (node (lf 69826438324327) (lf 1130514568553513002) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 42334217707533) (lf 864791193341919286) (lf 999890383050047526) (lf 42334217707533)) (node (lf 11879702699) (lf 864785690750566444) (lf 11879702699) (lf 11879702699)) (node (lf 14698586323) (lf 128656283091016) (lf 14698586323) (lf 14698586323)) (node (lf 2056411) (lf 6124994647185017716744) (lf 2056411) (lf 2056411))) (node (node (lf 83417800140907063963435012) (lf 14362402902) (lf 8781695125257353756746) (lf 83417800140907063963435012)) (node (lf 105015642742935) (lf 117659824472116) (lf 105015642742935) (lf 105015642742935)) (node (lf 14832853149) (lf 136354072559706) (lf 14832853149) (lf 14832853149)) (node (lf 3293463) (lf 5534689831825006821388) (lf 3293463) (lf 3293463))) (node (node (lf 14832345237) (lf 918834384642424856) (lf 14832345237) (lf 14832345237)) (node (lf 106115624304816) (lf 9150548930943806783542) (lf 106115624304816) (lf 106115624304816)) (node (lf 9003074085041039229092) (lf 1130494775867523092) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3309887) (lf 693635710233821204) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1597603) (lf 85771235328024) (lf 8560199059796312801302) (lf 1597603)) (node (lf 96768164659336) (lf 100066027552796) (lf 96768164659336) (lf 96768164659336)) (node (lf 129206375243971) (lf 119859653066816) (lf 129206375243971) (lf 129206375243971)) (node (lf 811091) (lf 138001863180344) (lf 811091) (lf 811091))) (node (node (lf 253969) (lf 123154631229498) (lf 1044928579018096682) (lf 253969)) (node (lf 1369129474381414416) (lf 918828890439909420) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 14295916693) (lf 1026932873683042380) (lf 14295916693) (lf 14295916693)) (node (lf 1040481) (lf 8559982879317617229832) (lf 1040481) (lf 1040481))) (node (node (lf 1237015) (lf 1117018061242564708) (lf 1237015) (lf 1237015)) (node (lf 35737953542169) (lf 128654940913716) (lf 35737953542169) (lf 35737953542169)) (node (lf 12913153249393756520478) (lf 136354743648356) (lf 12913153249393756520478) (lf 12913153249393756520478)) (node (lf 3195173) (lf 6493929530858903093260) (lf 3195173) (lf 3195173))) (node (node (lf 15033663632) (lf 1053947873035026456) (lf 15033663632) (lf 15033663632)) (node (lf 55531042054213) (lf 1053942376819408950) (lf 55531042054213) (lf 55531042054213)) (node (lf 135805726941351) (lf 134700241190934) (lf 135805726941351) (lf 135805726941351)) (node (lf 3260747) (lf 8191120062033862934548) (lf 3260747) (lf 3260747)))) (node (node (node (lf 13221568645) (lf 774704907143184412) (lf 7453340374375221149722) (lf 13221568645)) (node (lf 1053937981860438178) (lf 8634031075386093895708) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 1495237412451287052) (lf 12885934144) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1859795) (lf 1130525565414785092) (lf 1859795) (lf 1859795))) (node (node (lf 139277) (lf 954873081494143048) (lf 7453340386469849055280) (lf 139277)) (node (lf 12148170915) (lf 126455380754476) (lf 12148170915) (lf 12148170915)) (node (lf 1108007568553951382) (lf 14228111444) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3350935) (lf 6494019600652427411464) (lf 3350935) (lf 3350935))) (node (node (lf 1261038683667218452) (lf 1032203) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 12953559213) (lf 12214288438) (lf 12953559213) (lf 12953559213)) (node (lf 1859683) (lf 1130493675550572552) (lf 1859683) (lf 1859683)) (node (lf 3375405) (lf 8191102043237306908684) (lf 3375405) (lf 3375405))) (node (node (lf 15235080355) (lf 13690830872) (lf 15235080355) (lf 15235080355)) (node (lf 125908377215173) (lf 954873077803057210) (lf 125908377215173) (lf 125908377215173)) (node (lf 15638257893) (lf 1130514567479771162) (lf 15638257893) (lf 15638257893)) (node (lf 3359063) (lf 8781532965983954173972) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1188989885118226436) (lf 11543085067) (lf 999889283538419748) (lf 1188989885118226436)) (node (lf 130304007577771) (lf 10470015004) (lf 130304007577771) (lf 130304007577771)) (node (lf 130856783569098) (lf 963880279876485192) (lf 130856783569098) (lf 130856783569098)) (node (lf 7986798647) (lf 7010393326728413020168) (lf 7986798647) (lf 7986798647))) (node (node (lf 10403094675) (lf 1053954472319729740) (lf 999910174259494968) (lf 10403094675)) (node (lf 1098981675319574692) (lf 8043645206227906461748) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1794139) (lf 136353804124246) (lf 1794139) (lf 1794139)) (node (lf 3162383) (lf 1044909887320424456) (lf 3162383) (lf 3162383))) (node (node (lf 85232590957989897410068490) (lf 810742494416699416) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 11732696719070832541726) (lf 900819989488533558) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 8634112179769926238370) (lf 1130488178260787212) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3424567) (lf 8781505939988143390732) (lf 3424567) (lf 3424567))) (node (node (lf 125906229436579) (lf 1026940568519524376) (lf 125906229436579) (lf 125906229436579)) (node (lf 6912925763) (lf 116556688949306) (lf 6912925763) (lf 6912925763)) (node (lf 130307900137643) (lf 134701314932774) (lf 130307900137643) (lf 130307900137643)) (node (lf 3178857) (lf 7010501420816051503126) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 1138821) (lf 3506547) (lf 909809593067438102) (lf 1138821)) (node (lf 15503646887) (lf 6715425576528734748700) (lf 15503646887) (lf 15503646887)) (node (lf 1663051) (lf 1032250) (lf 1663051) (lf 1663051)) (node (lf 1648386740300103782) (lf 1130534359763107882) (lf 1648386740300103782) (lf 1648386740300103782))) (node (node (lf 81000834017446539126980612) (lf 981884783653765174) (lf 7453340380972290916390) (lf 81000834017446539126980612)) (node (lf 11745452199) (lf 1053936877918699564) (lf 11745452199) (lf 11745452199)) (node (lf 14430134467) (lf 8486457149184428113996) (lf 14430134467) (lf 14430134467)) (node (lf 2007277) (lf 7010438362724686807048) (lf 2007277) (lf 2007277))) (node (node (lf 117108525670547) (lf 117657073336406) (lf 117108525670547) (lf 117108525670547)) (node (lf 855784546461073558) (lf 119858847760436) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 14832804045) (lf 9150612004428334268512) (lf 14832804045) (lf 14832804045)) (node (lf 3522841) (lf 6272559594774731063308) (lf 3522841) (lf 3522841))) (node (node (lf 8117414155484147122316) (lf 1053942375476805656) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 614467) (lf 8634058111277509328950) (lf 614467) (lf 614467)) (node (lf 1892455) (lf 134700106973204) (lf 1892455) (lf 1892455)) (node (lf 3195205) (lf 6272631656766815633428) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1409359877) (lf 109960491499544) (lf 747682204297248794) (lf 1409359877)) (node (lf 127555161325704) (lf 10469457948) (lf 127555161325704) (lf 127555161325704)) (node (lf 129207314800843) (lf 9150593972437638709312) (lf 129207314800843) (lf 129207314800843)) (node (lf 2023669) (lf 138003608223800) (lf 2023669) (lf 2023669))) (node (node (lf 1187975) (lf 475147) (lf 8560145027595900534826) (lf 1187975)) (node (lf 12953460909) (lf 8265105209906579554348) (lf 12953460909) (lf 12953460909)) (node (lf 14295802005) (lf 136353133035596) (lf 14295802005) (lf 14295802005)) (node (lf 794689) (lf 7010501413119470108680) (lf 794689) (lf 794689))) (node (node (lf 10256777031044749778962) (lf 15436177510) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 11511056563710617616408) (lf 12080627764) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 123710025195727) (lf 1053968765098475622) (lf 123710025195727) (lf 123710025195727)) (node (lf 3326245) (lf 7453160222693544607756) (lf 3326245) (lf 3326245))) (node (node (lf 1335331) (lf 954873077803057176) (lf 1335331) (lf 1335331)) (node (lf 97926681079912863791333380) (lf 900825483422728250) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1108013067185963174) (lf 1130514567211335702) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3490125) (lf 8191147083631627206676) (lf 3490125) (lf 3490125)))) (node (node (node (lf 11074183301) (lf 954848888546885643) (lf 8191264180520473935898) (lf 11074183301)) (node (lf 1053937981793255562) (lf 117658213859356) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 130305886871693) (lf 8043699260418551283784) (lf 130305886871693) (lf 130305886871693)) (node (lf 2040053) (lf 1130531063375659082) (lf 2040053) (lf 2040053))) (node (node (lf 9731940489) (lf 1008916276754251848) (lf 8560199074089963962416) (lf 9731940489)) (node (lf 819754100241744018) (lf 11543756844) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 15101255881) (lf 9150566962934502342742) (lf 15101255881) (lf 15101255881)) (node (lf 3178761) (lf 7453250292487068925960) (lf 3178761) (lf 3178761))) (node (node (lf 32437673631771) (lf 774704900767711256) (lf 32437673631771) (lf 32437673631771)) (node (lf 12684992669) (lf 7527136373262611120182) (lf 12684992669) (lf 12684992669)) (node (lf 7181492323) (lf 134699301666824) (lf 7181492323) (lf 7181492323)) (node (lf 3211569) (lf 7453250294686092181516) (lf 3211569) (lf 3211569))) (node (node (lf 1351717) (lf 1035944469373550616) (lf 1351717) (lf 1351717)) (node (lf 117111747289221) (lf 109959619084346) (lf 117111747289221) (lf 117111747289221)) (node (lf 16712016101) (lf 1130534358689366042) (lf 16712016101) (lf 16712016101)) (node (lf 3473755) (lf 8781695095570539806740) (lf 3473755) (lf 3473755)))) (node (node (node (lf 13490069641) (lf 94567329153068) (lf 8781505953182282924068) (lf 13490069641)) (node (lf 97318390243469) (lf 7822230229749414133804) (lf 97318390243469) (lf 97318390243469)) (node (lf 184723054329872) (lf 119860189937736) (lf 184723054329872) (lf 184723054329872)) (node (lf 16712130743) (lf 5682263782215928414216) (lf 16712130743) (lf 16712130743))) (node (node (lf 12013723795) (lf 1008922874092453972) (lf 1071978764487606328) (lf 12013723795)) (node (lf 1098981675319459988) (lf 8412616116499787612212) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1558297154224275482) (lf 8486511200076538052698) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3293455) (lf 8191210127429340741640) (lf 3293455) (lf 3293455))) (node (node (lf 981870491076804746) (lf 94566456066072) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 12886466734) (lf 8412634131997808754742) (lf 12886466734) (lf 12886466734)) (node (lf 1603338648727339076) (lf 1130500272888872972) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3227961) (lf 8560199054298754662412) (lf 3227961) (lf 3227961))) (node (node (lf 12148056197) (lf 119855223881752) (lf 12148056197) (lf 12148056197)) (node (lf 179227241136194) (lf 117656200593466) (lf 179227241136194) (lf 179227241136194)) (node (lf 9224444023324234498250) (lf 1103492970520854566) (lf 9224444023324234498250) (lf 9224444023324234498250)) (node (lf 3359083) (lf 7231871356900223533078) (lf 3359083) (lf 3359083)))))) (node (node (node (node (node (lf 155653) (lf 3539307) (lf 6494019608349008805910) (lf 155653)) (node (lf 125906229436549) (lf 125352782102552) (lf 125906229436549) (lf 125906229436549)) (node (lf 860233) (lf 119855223881786) (lf 860233) (lf 860233)) (node (lf 15906726117) (lf 1130534359494672422) (lf 15906726117) (lf 15906726117))) (node (node (lf 352267) (lf 954862086377865268) (lf 7453250308979743342630) (lf 352267)) (node (lf 130303739076749) (lf 9150395803058917769260) (lf 130303739076749) (lf 130303739076749)) (node (lf 5839167571) (lf 125357748158536) (lf 5839167571) (lf 5839167571)) (node (lf 2039929) (lf 7010429355525432049672) (lf 2039929) (lf 2039929))) (node (node (lf 1220629) (lf 116557561708628) (lf 8191264200311683235902) (lf 1220629)) (node (lf 65424767508503) (lf 8412670159695316156468) (lf 65424767508503) (lf 65424767508503)) (node (lf 9224371956933029675162) (lf 8634103167064992415834) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3227925) (lf 8560172030501967134728) (lf 3227925) (lf 3227925))) (node (node (lf 1279038238836817932) (lf 1035926877187244056) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 4362592313) (lf 8043735279319965663286) (lf 4362592313) (lf 4362592313)) (node (lf 128108474425509) (lf 1130514566540247052) (lf 128108474425509) (lf 128108474425509)) (node (lf 3440955) (lf 6272568606372032331796) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1335431) (lf 3449251) (lf 7453340372176197894166) (lf 1335431)) (node (lf 11879637129) (lf 98966515908636) (lf 11879637129) (lf 11879637129)) (node (lf 12175328511995280900106) (lf 918839885556187200) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 1076488969238724782) (lf 1103492971191943216) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 112710479093893) (lf 1116992772475125814) (lf 8560199068592405823526) (lf 112710479093893)) (node (lf 16040583343) (lf 105564659515436) (lf 16040583343) (lf 16040583343)) (node (lf 1744981) (lf 9150548943038434689100) (lf 1744981) (lf 1744981)) (node (lf 1810621) (lf 6125012661583527231496) (lf 1810621) (lf 1810621))) (node (node (lf 117110136283269) (lf 15033491552) (lf 117110136283269) (lf 117110136283269)) (node (lf 9076653868811560468630) (lf 9150593965840568942644) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332690034775) (lf 15033417824) (lf 53332690034775) (lf 53332690034775)) (node (lf 3293467) (lf 7453151215494289850380) (lf 3293467) (lf 3293467))) (node (node (lf 6375596055) (lf 116553870163992) (lf 6375596055) (lf 6375596055)) (node (lf 15235375299) (lf 125356540198966) (lf 15235375299) (lf 15235375299)) (node (lf 6913024039) (lf 1130525562193559572) (lf 6913024039) (lf 6913024039)) (node (lf 3227975) (lf 8191093040436098662420) (lf 3227975) (lf 3227975)))) (node (node (node (lf 4630618117) (lf 117657073008664) (lf 8781415875692177211418) (lf 4630618117)) (node (lf 10994520700901422022666) (lf 109961632350236) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 8634058124478226456714) (lf 8634112159970596012096) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 2056439) (lf 1130511271360757822) (lf 2056439) (lf 2056439))) (node (node (lf 1433735) (lf 900825487919087680) (lf 8560289142783976652842) (lf 1433735)) (node (lf 1466419) (lf 8634058105779951190060) (lf 1466419) (lf 1466419)) (node (lf 6376054807) (lf 119860995244116) (lf 6376054807) (lf 6376054807)) (node (lf 3227907) (lf 6494001586253917896712) (lf 3227907) (lf 3227907))) (node (node (lf 117657878806662) (lf 128651921178730) (lf 117657878806662) (lf 117657878806662)) (node (lf 34638576050203) (lf 954863182198292534) (lf 34638576050203) (lf 34638576050203)) (node (lf 123160269373646) (lf 15704506474) (lf 123160269373646) (lf 123160269373646)) (node (lf 3309863) (lf 693631312187310092) (lf 3309863) (lf 3309863))) (node (node (lf 6644097059) (lf 1053952271081603096) (lf 6644097059) (lf 6644097059)) (node (lf 117111478853827) (lf 1026926274868150330) (lf 117111478853827) (lf 117111478853827)) (node (lf 57731273498697) (lf 1130496975293464602) (lf 57731273498697) (lf 57731273498697)) (node (lf 3342673) (lf 999880487445397524) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1237127) (lf 1053928084040663068) (lf 7453232293481722200100) (lf 1237127)) (node (lf 26941055082509) (lf 123155772080156) (lf 26941055082509) (lf 26941055082509)) (node (lf 1062962225558880396) (lf 8043735289215570313288) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 8523817079) (lf 5534653800828964536328) (lf 8523817079) (lf 8523817079))) (node (node (lf 1450129) (lf 13422362635) (lf 999903577189630008) (lf 1450129)) (node (lf 1387139475112869924) (lf 8412535051706494795828) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 16711852233) (lf 8486529212276024311894) (lf 16711852233) (lf 16711852233)) (node (lf 3326217) (lf 7453277314084833198088) (lf 3326217) (lf 3326217))) (node (node (lf 50029859659795) (lf 981870486713761816) (lf 50029859659795) (lf 50029859659795)) (node (lf 69823350956091) (lf 8486367065097252634678) (lf 69823350956091) (lf 69823350956091)) (node (lf 15369789635) (lf 1130525561388253192) (lf 15369789635) (lf 15369789635)) (node (lf 3391797) (lf 909804095509299212) (lf 3391797) (lf 3391797))) (node (node (lf 10773132750418740527108) (lf 981902372551442456) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 8412634141899923931268) (lf 1053954470104891450) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 61030076604459) (lf 137999715598372) (lf 61030076604459) (lf 61030076604459)) (node (lf 3514795) (lf 7453178242589612261398) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 286731) (lf 3309935) (lf 8191120063133374562326) (lf 286731)) (node (lf 161635054706722) (lf 1117021358502264856) (lf 161635054706722) (lf 161635054706722)) (node (lf 4899512329) (lf 1053968763756265530) (lf 4899512329) (lf 4899512329)) (node (lf 15906676909) (lf 1130507971483648042) (lf 15906676909) (lf 15906676909))) (node (node (lf 1400971) (lf 1116991672963498036) (lf 855775192826708006) (lf 1400971)) (node (lf 8707709976289488486540) (lf 8633895976193365557292) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5839151171) (lf 126457259802696) (lf 5839151171) (lf 5839151171)) (node (lf 16712130793) (lf 8559955857719852957704) (lf 16712130793) (lf 16712130793))) (node (node (lf 46732801155093) (lf 1035945571099918422) (lf 8781695118660283990078) (lf 46732801155093)) (node (lf 93696104703966975552176150) (lf 954862085505450036) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 15101305051) (lf 126458467762266) (lf 15101305051) (lf 15101305051)) (node (lf 3211543) (lf 8560289124092278980616) (lf 3211543) (lf 3211543))) (node (node (lf 86322065875085) (lf 98964502642712) (lf 86322065875085) (lf 86322065875085)) (node (lf 12953575613) (lf 8043744286519220420662) (lf 12953575613) (lf 12953575613)) (node (lf 128108474179749) (lf 1130485979774369812) (lf 128108474179749) (lf 128108474179749)) (node (lf 3211583) (lf 7453160227091591118868) (lf 3211583) (lf 3211583)))) (node (node (node (lf 1597579) (lf 3416479) (lf 7453367393773962166294) (lf 1597579)) (node (lf 15637815461) (lf 7084369465202851627036) (lf 15637815461) (lf 15637815461)) (node (lf 120410416455883) (lf 117660629778496) (lf 120410416455883) (lf 120410416455883)) (node (lf 974947) (lf 1130534360165761072) (lf 974947) (lf 974947))) (node (node (lf 7527046280383705464964) (lf 112159514787898) (lf 855777391849963562) (lf 7527046280383705464964)) (node (lf 167130062790700) (lf 7822338316140471222316) (lf 167130062790700) (lf 167130062790700)) (node (lf 1531270608053633044) (lf 123158993305676) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 8523604031) (lf 7231817306008113594376) (lf 8523604031) (lf 8523604031))) (node (node (lf 954862087049461892) (lf 15301927012) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 35737953558553) (lf 1026919679543509044) (lf 35737953558553) (lf 35737953558553)) (node (lf 69825498701855) (lf 1035953267077333092) (lf 69825498701855) (lf 69825498701855)) (node (lf 3490077) (lf 5682272791614206427148) (lf 3490077) (lf 3490077))) (node (node (lf 15101075613) (lf 8456192024) (lf 15101075613) (lf 15101075613)) (node (lf 55531042021443) (lf 1035927978309894198) (lf 55531042021443) (lf 55531042021443)) (node (lf 128108608643239) (lf 1130494776001740822) (lf 128108608643239) (lf 128108608643239)) (node (lf 3162443) (lf 765693304271880212) (lf 3162443) (lf 3162443)))) (node (node (node (lf 9463472261) (lf 1138712) (lf 999883785980280858) (lf 9463472261)) (node (lf 129204227498147) (lf 8043735265026314502172) (lf 129204227498147) (lf 129204227498147)) (node (lf 5167996997) (lf 9150639008433912496192) (lf 5167996997) (lf 5167996997)) (node (lf 2056419) (lf 1130531062570352702) (lf 2056419) (lf 2056419))) (node (node (lf 1187857) (lf 1116998270033264704) (lf 999895880608186416) (lf 1187857)) (node (lf 3959840803) (lf 123156845821996) (lf 3959840803) (lf 3959840803)) (node (lf 16577650839) (lf 126458065109076) (lf 16577650839) (lf 16577650839)) (node (lf 3293443) (lf 7453232278088559411208) (lf 3293443) (lf 3293443))) (node (node (lf 31337759301653) (lf 16643981323) (lf 31337759301653) (lf 31337759301653)) (node (lf 1414164371814563866) (lf 1026920777309962294) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 794719) (lf 1130484879457419272) (lf 794719) (lf 794719)) (node (lf 3244331) (lf 747674507715854348) (lf 3244331) (lf 3244331))) (node (node (lf 15235063971) (lf 1008918473160097816) (lf 15235063971) (lf 15235063971)) (node (lf 125908377182403) (lf 1116998268757737530) (lf 125908377182403) (lf 125908377182403)) (node (lf 13282196222757368004680) (lf 1130507970409906202) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3473749) (lf 7453367392674450538516) (lf 3473749) (lf 3473749)))) (node (node (node (lf 40133852274697) (lf 981879286095626284) (lf 7453277329477995986980) (lf 40133852274697)) (node (lf 97318390292645) (lf 128653330300956) (lf 97318390292645) (lf 97318390292645)) (node (lf 14966972619) (lf 8265105225299742343240) (lf 14966972619) (lf 14966972619)) (node (lf 8523800679) (lf 6272523563778688778248) (lf 8523800679) (lf 8523800679))) (node (node (lf 1812127763) (lf 981896878281670732) (lf 999906875724562488) (lf 1812127763)) (node (lf 103915996995749) (lf 954862082686664756) (lf 103915996995749) (lf 103915996995749)) (node (lf 136353804878024) (lf 9150621006130030886998) (lf 136353804878024) (lf 136353804878024)) (node (lf 3260685) (lf 882780298319167496) (lf 3260685) (lf 3260685))) (node (node (lf 85232590831888008332066826) (lf 10469212184) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 11732417495893935570974) (lf 864791192469504054) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 15504007331) (lf 1103463281961631756) (lf 15504007331) (lf 15504007331)) (node (lf 3522869) (lf 7231979437793722482700) (lf 3522869) (lf 3522869))) (node (node (lf 12148056227) (lf 1117010363385823256) (lf 12148056227) (lf 12148056227)) (node (lf 5839069251) (lf 963886874261880890) (lf 5839069251) (lf 5839069251)) (node (lf 131407546245347) (lf 1130534359360454692) (lf 131407546245347) (lf 131407546245347)) (node (lf 3457381) (lf 6272631657866327261206) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 548899) (lf 3391859) (lf 8191147084731138834454) (lf 548899)) (node (lf 15503515811) (lf 6641602571436743295004) (lf 15503515811) (lf 15503515811)) (node (lf 128106595131529) (lf 1117021358502264890) (lf 128106595131529) (lf 128106595131529)) (node (lf 1648386740300103782) (lf 1130525563669954602) (lf 1648386740300103782) (lf 1648386740300103782))) (node (node (lf 42334217805837) (lf 900819990092513334) (lf 1044926379994841126) (lf 42334217805837)) (node (lf 11879702695) (lf 918828887084318764) (lf 11879702695) (lf 11879702695)) (node (lf 14295916739) (lf 1053952272424058952) (lf 14295916739) (lf 14295916739)) (node (lf 2056429) (lf 6272568599774962565128) (lf 2056429) (lf 2056429))) (node (node (lf 83418980732527781374738436) (lf 14362435670) (lf 8781695136252470034526) (lf 83418980732527781374738436)) (node (lf 135802505322663) (lf 963869284760207412) (lf 135802505322663) (lf 135802505322663)) (node (lf 15101305045) (lf 14630764634) (lf 15101305045) (lf 15101305045)) (node (lf 3326231) (lf 5682263784414951669772) (lf 3326231) (lf 3326231))) (node (node (lf 12684861581) (lf 954863182198259736) (lf 12684861581) (lf 12684861581)) (node (lf 1597507) (lf 963870384271835190) (lf 1597507) (lf 1597507)) (node (lf 9003056068993060733092) (lf 1130496974890811412) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3350935) (lf 7231817312605183361044) (lf 3350935) (lf 3350935)))) (node (node (node (lf 7158066364012550996100) (lf 94567328481304) (lf 8560289131788860375062) (lf 7158066364012550996100)) (node (lf 127555161342116) (lf 819740902544556060) (lf 127555161342116) (lf 127555161342116)) (node (lf 129207314784459) (lf 9150566950839874437184) (lf 129207314784459) (lf 129207314784459)) (node (lf 811059) (lf 134703730999352) (lf 811059) (lf 811059))) (node (node (lf 253963) (lf 125353654517818) (lf 1071950177184972842) (lf 253963)) (node (lf 11879702701) (lf 116559775957036) (lf 11879702701) (lf 11879702701)) (node (lf 117112149942421) (lf 126457528238156) (lf 117112149942421) (lf 117112149942421)) (node (lf 1040449) (lf 6272631650169745866760) (lf 1040449) (lf 1040449))) (node (node (lf 47830836387863) (lf 1053968765970890854) (lf 47830836387863) (lf 47830836387863)) (node (lf 66524816023605) (lf 9150639001836842729524) (lf 66524816023605) (lf 66524816023605)) (node (lf 12913288357932669026334) (lf 15301853284) (lf 12913288357932669026334) (lf 12913288357932669026334)) (node (lf 3227941) (lf 675616913677795340) (lf 3227941) (lf 3227941))) (node (node (lf 15033958556) (lf 12885426200) (lf 15033958556) (lf 15033958556)) (node (lf 55531042086981) (lf 136351656640566) (lf 55531042086981) (lf 55531042086981)) (node (lf 1108016365787996386) (lf 137998776074262) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 3293515) (lf 792714902036152340) (lf 3293515) (lf 3293515)))) (node (node (node (lf 10000375941) (lf 810733704162213916) (lf 8191210137324945391642) (lf 10000375941)) (node (lf 8633859947400709554314) (lf 116558702215196) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 121509793849541) (lf 1116998269160849472) (lf 121509793849541) (lf 121509793849541)) (node (lf 1859763) (lf 1130534361507938372) (lf 1859763) (lf 1859763))) (node (node (lf 3288473609) (lf 963880280480464968) (lf 8560145030894435418160) (lf 3288473609)) (node (lf 12148170899) (lf 128654404042796) (lf 12148170899) (lf 12148170899)) (node (lf 15101255893) (lf 8265123247394833252438) (lf 15101255893) (lf 15101255893)) (node (lf 3449251) (lf 765686707202113544) (lf 3449251) (lf 3449251))) (node (node (lf 1261038683667202056) (lf 1138814) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 12953559197) (lf 1116992771199549494) (lf 12953559197) (lf 12953559197)) (node (lf 6913040483) (lf 1130494775062216712) (lf 6913040483) (lf 6913040483)) (node (lf 3457325) (lf 765688906225369100) (lf 3457325) (lf 3457325))) (node (node (lf 12013887651) (lf 1117004865827602456) (lf 12013887651) (lf 12013887651)) (node (lf 117111478853765) (lf 981894675969933370) (lf 117111478853765) (lf 117111478853765)) (node (lf 136904835915977) (lf 1130525562596212762) (lf 136904835915977) (lf 136904835915977)) (node (lf 3359067) (lf 8191264177221939052564) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1188989885655097348) (lf 11543863340) (lf 1044925280483213348) (lf 1188989885655097348)) (node (lf 103915460059301) (lf 1116978477951549468) (lf 103915460059301) (lf 103915460059301)) (node (lf 6510190665) (lf 8265123239698251857992) (lf 6510190665) (lf 6510190665)) (node (lf 7986667575) (lf 7231754255613330292744) (lf 7986667575) (lf 7986667575))) (node (node (lf 12013707411) (lf 13690830859) (lf 1044946171204288568) (lf 12013707411)) (node (lf 1098981675319574676) (lf 8412580087702768582708) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 52232909905947) (lf 14362329174) (lf 52232909905947) (lf 52232909905947)) (node (lf 3211535) (lf 1071931485487300616) (lf 3211535) (lf 3211535))) (node (node (lf 120407060603027) (lf 954857684640038936) (lf 120407060603027) (lf 120407060603027)) (node (lf 106115691372719) (lf 7822338321638029361206) (lf 106115691372719) (lf 106115691372719)) (node (lf 1876069) (lf 1130493675819008012) (lf 1876069) (lf 1876069)) (node (lf 3522871) (lf 7453367388276404027404) (lf 3522871) (lf 3522871))) (node (node (lf 12148121765) (lf 1053962166686400536) (lf 12148121765) (lf 12148121765)) (node (lf 179226167279682) (lf 981902372551442490) (lf 179226167279682) (lf 179226167279682)) (node (lf 131407411962027) (lf 137999849816102) (lf 131407411962027) (lf 131407411962027)) (node (lf 3228009) (lf 7231862349700968775702) (lf 3228009) (lf 3228009))))) (node (node (node (node (lf 1204357) (lf 3539315) (lf 999881586957025302) (lf 1204357)) (node (lf 8486322024707295297670) (lf 7084360458003596869660) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 50032947060803) (lf 136347898544186) (lf 50032947060803) (lf 50032947060803)) (node (lf 131407411994831) (lf 134701986021424) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 81000834017453136196747268) (lf 1035927978913873974) (lf 8191210143922015158310) (lf 81000834017453136196747268)) (node (lf 12819226795) (lf 11543199788) (lf 12819226795) (lf 12819226795)) (node (lf 14430134419) (lf 116561923440716) (lf 14430134419) (lf 14430134419)) (node (lf 2007261) (lf 7231799291609604079624) (lf 2007261) (lf 2007261))) (node (node (lf 117110136283283) (lf 1008926172627337306) (lf 117110136283283) (lf 117110136283283)) (node (lf 1107989974220161190) (lf 9150566944242804670516) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 14832803997) (lf 1026943868799320160) (lf 14832803997) (lf 14832803997)) (node (lf 3162395) (lf 6493920523659648335884) (lf 3162395) (lf 3162395))) (node (node (lf 2080595991) (lf 12214255640) (lf 2080595991) (lf 2080595991)) (node (lf 13624713411) (lf 119858981978166) (lf 13624713411) (lf 13624713411)) (node (lf 7449944167) (lf 137998641856532) (lf 7449944167) (lf 7449944167)) (node (lf 3227973) (lf 6493992585651732906004) (lf 3227973) (lf 3227973)))) (node (node (node (lf 2483101701) (lf 112159514787864) (lf 7010510430214329516058) (lf 2483101701)) (node (lf 1400875) (lf 85770363158556) (lf 1400875) (lf 1400875)) (node (lf 129207314768067) (lf 1008911878103760960) (lf 129207314768067) (lf 129207314768067)) (node (lf 2056437) (lf 134705744511032) (lf 2056437) (lf 2056437))) (node (node (lf 1433745) (lf 1138746) (lf 8781505956480817807402) (lf 1433745)) (node (lf 11879686289) (lf 8634040091381441675308) (lf 11879686289) (lf 11879686289)) (node (lf 121510330671253) (lf 13691240524) (lf 121510330671253) (lf 121510330671253)) (node (lf 3162371) (lf 7231862342004387381256) (lf 3162371) (lf 3162371))) (node (node (lf 10256777044238889312274) (lf 1117019160754192486) (lf 10256777044238889312274) (lf 10256777044238889312274)) (node (lf 11511308769138242404404) (lf 1116991672091082804) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 123710025162959) (lf 136354877866086) (lf 123710025162959) (lf 123710025162959)) (node (lf 3162407) (lf 8191029985643268849676) (lf 3162407) (lf 3162407))) (node (node (lf 2617548835) (lf 963880277192015896) (lf 2617548835) (lf 2617548835)) (node (lf 97926681115941660810297348) (lf 918839882200645690) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1108016365787996326) (lf 1130525562327777302) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3178833) (lf 8781442893991406600212) (lf 3178833) (lf 3178833)))) (node (node (node (lf 13221666949) (lf 954848892238331932) (lf 8560199061995336056858) (lf 13221666949)) (node (lf 1417261) (lf 9150548916650155622428) (lf 1417261) (lf 1417261)) (node (lf 121509793800333) (lf 8486421118188385828936) (lf 121509793800333) (lf 121509793800333)) (node (lf 2007269) (lf 1130534361910591562) (lf 2007269) (lf 2007269))) (node (node (lf 1187981) (lf 1008916277022687304) (lf 8781560002974881234992) (lf 1187981)) (node (lf 1482805) (lf 1116987274044571692) (lf 1482805) (lf 1482805)) (node (lf 16711950551) (lf 981902374967394390) (lf 16711950551) (lf 16711950551)) (node (lf 3211529) (lf 8781415865796572561416) (lf 3211529) (lf 3211529))) (node (node (lf 50029859676187) (lf 819740897712504856) (lf 50029859676187) (lf 50029859676187)) (node (lf 864795044384964764) (lf 7822284278442500816950) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 6913024067) (lf 137997836550152) (lf 6913024067) (lf 6913024067)) (node (lf 3244337) (lf 792710503989641228) (lf 3244337) (lf 3244337))) (node (node (lf 29140078338083) (lf 1053958868151468056) (lf 29140078338083) (lf 29140078338083)) (node (lf 125907840311429) (lf 954875276826345530) (lf 125907840311429) (lf 125907840311429)) (node (lf 15638241481) (lf 1130494776941264932) (lf 15638241481) (lf 15638241481)) (node (lf 3490139) (lf 6272586621870053474326) (lf 3490139) (lf 3490139)))) (node (node (node (lf 900799099506311300) (lf 98965375107124) (lf 8191237164420267802660) (lf 900799099506311300)) (node (lf 130304007577765) (lf 8043591158634331406380) (lf 130304007577765) (lf 130304007577765)) (node (lf 184724396539920) (lf 981894678385999944) (lf 184724396539920) (lf 184724396539920)) (node (lf 16577781975) (lf 6124985639985762959368) (lf 16577781975) (lf 16577781975))) (node (node (lf 14161207443) (lf 1035944471588290644) (lf 1071984262045827128) (lf 14161207443)) (node (lf 1499191) (lf 109963242962996) (lf 1499191) (lf 1499191)) (node (lf 1558295504352788506) (lf 123159932829786) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3326223) (lf 8560145008904202862600) (lf 3326223) (lf 3326223))) (node (node (lf 119857170497674) (lf 819754091852234776) (lf 119857170497674) (lf 119857170497674)) (node (lf 105565935550638) (lf 8486421108292781178934) (lf 105565935550638) (lf 105565935550638)) (node (lf 1603338648727339044) (lf 134699570102284) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3277113) (lf 8781559983183671934988) (lf 3277113) (lf 3277113))) (node (node (lf 15369412773) (lf 15033171992) (lf 15369412773) (lf 15369412773)) (node (lf 1646665) (lf 1035947767908483130) (lf 1646665) (lf 1646665)) (node (lf 9224444023324234498218) (lf 1130514568285077542) (lf 9224444023324234498218) (lf 9224444023324234498218)) (node (lf 3391851) (lf 7453232285785140805654) (lf 3391851) (lf 3391851)))))) (node (node (node (node (node (lf 286725) (lf 3162479) (lf 765694403783507990) (lf 286725)) (node (lf 8412526040113556504708) (lf 15435874328) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 598025) (lf 15033172026) (lf 598025) (lf 598025)) (node (lf 15906726093) (lf 1130500274902138922) (lf 15906726093) (lf 15906726093))) (node (node (lf 614411) (lf 963869282075574283) (lf 8781415882289246978086) (lf 614411)) (node (lf 6936768500368374268044) (lf 810742499382820908) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 6107603027) (lf 9150611991234194735176) (lf 6107603027) (lf 6107603027)) (node (lf 8121147497) (lf 7231790284410349322248) (lf 8121147497) (lf 8121147497))) (node (node (lf 15944596496403) (lf 981902375839809622) (lf 8560199081786545356862) (lf 15944596496403)) (node (lf 34638307581975) (lf 8486457135990288580660) (lf 34638307581975) (lf 34638307581975)) (node (lf 9224371956933029609626) (lf 125358956118106) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3277077) (lf 8781532959386884407304) (lf 3277077) (lf 3277077))) (node (node (lf 156132597465100) (lf 1053941275965161496) (lf 156132597465100) (lf 156132597465100)) (node (lf 4362592305) (lf 116560447045686) (lf 4362592305) (lf 4362592305)) (node (lf 125909316706469) (lf 1130525561656688652) (lf 125909316706469) (lf 125909316706469)) (node (lf 3473723) (lf 675621311724306452) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1597575) (lf 3539321) (lf 8191210135125922136086) (lf 1597575)) (node (lf 15637815463) (lf 9150395794262824747036) (lf 15637815463) (lf 15637815463)) (node (lf 12175328519691929477130) (lf 116561118134336) (lf 12175328519691929477130) (lf 12175328519691929477130)) (node (lf 131407344681134) (lf 1130514568956166192) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 112711552966797) (lf 100064887291958) (lf 8781559997477323096102) (lf 112711552966797)) (node (lf 8781505959783715651750) (lf 864785694911365164) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 186922681647172) (lf 119860458373196) (lf 186922681647172) (lf 186922681647172)) (node (lf 1126034063100707004) (lf 6272586614173472079880) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 810733704834072708) (lf 15033171979) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 35737953558581) (lf 1008905281033994292) (lf 35737953558581) (lf 35737953558581)) (node (lf 69825498701915) (lf 1117015861346893920) (lf 69825498701915) (lf 69825498701915)) (node (lf 3326235) (lf 8191020978444014092300) (lf 3326235) (lf 3326235))) (node (node (lf 6375858207) (lf 119852807700504) (lf 6375858207) (lf 6375858207)) (node (lf 1017928978064244931) (lf 1026920779055136822) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 7986864231) (lf 1130534358286712852) (lf 7986864231) (lf 7986864231)) (node (lf 3260743) (lf 747678905762365460) (lf 3260743) (lf 3260743)))) (node (node (node (lf 2483200005) (lf 119856096296984) (lf 7453277323980437848090) (lf 2483200005)) (node (lf 10994736873683535806474) (lf 900805695837372444) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 8634058123378647646346) (lf 126456722931776) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 2023651) (lf 1103492972131467326) (lf 2023651) (lf 2023651))) (node (node (lf 1695879) (lf 1035933476740448320) (lf 855780690384846896) (lf 1695879)) (node (lf 3691421747) (lf 9150566939844758159404) (lf 3691421747) (lf 3691421747)) (node (lf 12618104422856248672278) (lf 123159530176596) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3252619) (lf 747672308692598792) (lf 3252619) (lf 3252619))) (node (node (lf 963870385950048390) (lf 128651317035019) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 32439015923739) (lf 963870381587251254) (lf 32439015923739) (lf 32439015923739)) (node (lf 123160269340878) (lf 1117021358905032810) (lf 123160269340878) (lf 123160269340878)) (node (lf 3326247) (lf 7453178237092054122508) (lf 3326247) (lf 3326247))) (node (node (lf 11208532131) (lf 13422362648) (lf 11208532131) (lf 11208532131)) (node (lf 125907571876035) (lf 1035933474257109050) (lf 125907571876035) (lf 125907571876035)) (node (lf 66527500755017) (lf 1130500273828397082) (lf 66527500755017) (lf 66527500755017)) (node (lf 3375445) (lf 1044916484390191124) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1368199) (lf 900814492802809900) (lf 765702100364902436) (lf 1368199)) (node (lf 1351106279510458404) (lf 125354795368476) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1062970472097464460) (lf 8412670170690432434248) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 8121147495) (lf 5682227753418909384712) (lf 8121147495) (lf 8121147495))) (node (node (lf 1204243) (lf 13422911560) (lf 1044939574134423608) (lf 1204243)) (node (lf 1387139475112869908) (lf 8633895980591412068404) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 16711950537) (lf 125358687682646) (lf 16711950537) (lf 16711950537)) (node (lf 3178765) (lf 8191147077034557440008) (lf 3178765) (lf 3178765))) (node (node (lf 50031738740763) (lf 1026906483658555416) (lf 50031738740763) (lf 50031738740763)) (node (lf 69823350956087) (lf 8633941017687197483062) (lf 69823350956087) (lf 69823350956087)) (node (lf 15369789603) (lf 1103509461182251016) (lf 15369789603) (lf 15369789603)) (node (lf 3424565) (lf 999876089398886412) (lf 3424565) (lf 3424565))) (node (node (lf 10773348923200854310916) (lf 1008923970718318616) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8412670170696942895236) (lf 13690830906) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1630363545429098570) (lf 1130507971080994852) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3375461) (lf 8191048005539336503318) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 548875) (lf 3342703) (lf 8781415873493153955862) (lf 548875)) (node (lf 161635054829607) (lf 16643981336) (lf 161635054829607) (lf 161635054829607)) (node (lf 7047028745) (lf 15435874362) (lf 7047028745) (lf 7047028745)) (node (lf 15906480301) (lf 1130511270018580522) (lf 15906480301) (lf 15906480301))) (node (node (lf 1663115) (lf 98965375664180) (lf 882796790993584166) (lf 1663115)) (node (lf 8707709974640019669132) (lf 100067101294636) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5839151123) (lf 9150620998433449492552) (lf 5839151123) (lf 5839151123)) (node (lf 136905708437736) (lf 8781316786604770230280) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 46732801187861) (lf 1035945568885194763) (lf 8560289157077627813956) (lf 46732801187861)) (node (lf 105015642841255) (lf 8043744285419708792884) (lf 105015642841255) (lf 105015642841255)) (node (lf 14832853205) (lf 1035947769519194202) (lf 14832853205) (lf 14832853205)) (node (lf 3227927) (lf 8781650052977196253192) (lf 3227927) (lf 3227927))) (node (node (lf 10537312397) (lf 100059450884120) (lf 10537312397) (lf 10537312397)) (node (lf 12953575601) (lf 8412679167994082541622) (lf 12953575601) (lf 12953575601)) (node (lf 130307497435301) (lf 1130488178797658132) (lf 130307497435301) (lf 130307497435301)) (node (lf 3244351) (lf 8559964871516177481748) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1335443) (lf 3383707) (lf 8191237156723686408214) (lf 1335443)) (node (lf 15637717129) (lf 7822239228152575868956) (lf 15637717129) (lf 15637717129)) (node (lf 129206509478091) (lf 963875881829974080) (lf 129206509478091) (lf 129206509478091)) (node (lf 974931) (lf 138001460478008) (lf 974931) (lf 974931))) (node (node (lf 7527046286980976582794) (lf 116553870163979) (lf 909820588183715882) (lf 7527046286980976582794)) (node (lf 167129056116752) (lf 8265060173910305767468) (lf 167129056116752) (lf 167129056116752)) (node (lf 186922681532436) (lf 8486529206778466173004) (lf 186922681532436) (lf 186922681532436)) (node (lf 69826438225983) (lf 7453178234893030866952) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 7822230220957683957892) (lf 15301640203) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 66524816023607) (lf 8634112153373526245428) (lf 66524816023607) (lf 66524816023607)) (node (lf 69825364451415) (lf 128658162139236) (lf 69825364451415) (lf 69825364451415)) (node (lf 3522845) (lf 6051207673089068548108) (lf 3522845) (lf 3522845))) (node (node (lf 15101075601) (lf 954868679756480536) (lf 15101075601) (lf 15101075601)) (node (lf 46734412161093) (lf 128655075131446) (lf 46734412161093) (lf 46734412161093)) (node (lf 131407277777063) (lf 1130496975025029142) (lf 131407277777063) (lf 131407277777063)) (node (lf 3195211) (lf 7231889370199221420052) (lf 3195211) (lf 3195211)))) (node (node (node (lf 10000343173) (lf 136348770959384) (lf 1044919782925074458) (lf 10000343173)) (node (lf 129204361715875) (lf 8412670146501176623132) (lf 129204361715875) (lf 129204361715875)) (node (lf 5167996941) (lf 1053947874377547840) (lf 5167996941) (lf 5167996941)) (node (lf 2056403) (lf 1103512763341062206) (lf 2056403) (lf 2056403))) (node (node (lf 1140957193) (lf 105562445430848) (lf 1044931877552980016) (lf 1140957193)) (node (lf 3959840787) (lf 9150593961442522431532) (lf 3959840787) (lf 3959840787)) (node (lf 122609976631447) (lf 128657088397396) (lf 122609976631447) (lf 122609976631447)) (node (lf 3318163) (lf 8191102041038283653128) (lf 3318163) (lf 3318163))) (node (node (lf 31337759301641) (lf 16644137080) (lf 31337759301641) (lf 31337759301641)) (node (lf 1414162721943142426) (lf 1035927976698921014) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1843423) (lf 1130485978969063432) (lf 1843423) (lf 1843423)) (node (lf 3260715) (lf 7231871351402665394188) (lf 3260715) (lf 3260715))) (node (node (lf 11476983971) (lf 1026932871938015256) (lf 11476983971) (lf 11476983971)) (node (lf 117111747322053) (lf 105561572507706) (lf 117111747322053) (lf 117111747322053)) (node (lf 1621361843598311496) (lf 1130511268944838682) (lf 1621361843598311496) (lf 1621361843598311496)) (node (lf 3490133) (lf 8191237155624174780436) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1188963496839159812) (lf 1035922481624170540) (lf 855774093315080228) (lf 1188963496839159812)) (node (lf 103915728511147) (lf 1053928083168247836) (lf 103915728511147) (lf 103915728511147)) (node (lf 16040714443) (lf 8486466154184659615816) (lf 16040714443) (lf 16040714443)) (node (lf 8523800663) (lf 6493884492663606050824) (lf 8523800663) (lf 8523800663))) (node (node (lf 82814444134824463330082835) (lf 1008918476045942860) (lf 1044942872669356088) (lf 82814444134824463330082835)) (node (lf 99517816152213) (lf 981883680853540916) (lf 99517816152213) (lf 99517816152213)) (node (lf 136354475983048) (lf 1035945570495938646) (lf 136354475983048) (lf 136354475983048)) (node (lf 3293453) (lf 909801896486043656) (lf 3293453) (lf 3293453))) (node (node (lf 85232590957989897477251082) (lf 1116978477548142616) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 11732696719620923932702) (lf 7527172402059630149686) (lf 11732696719620923932702) (lf 11732696719620923932702)) (node (lf 15772442819) (lf 1130484879725854732) (lf 15772442819) (lf 15772442819)) (node (lf 3359031) (lf 7453340366678639755276) (lf 3359031) (lf 3359031))) (node (node (lf 15369281699) (lf 117656200593432) (lf 15369281699) (lf 15369281699)) (node (lf 6912811075) (lf 1035944469373550650) (lf 6912811075) (lf 6912811075)) (node (lf 131407546245323) (lf 1130496976098770982) (lf 131407546245323) (lf 131407546245323)) (node (lf 3506533) (lf 6493992586751244533782) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 9518817198302440800260) (lf 3424627) (lf 855766396733685782) (lf 9518817198302440800260)) (node (lf 12282355879) (lf 7822194192156302082076) (lf 12282355879) (lf 12282355879)) (node (lf 15638012041) (lf 128651317035066) (lf 15638012041) (lf 15638012041)) (node (lf 201218077835366) (lf 1103509463463952426) (lf 201218077835366) (lf 201218077835366))) (node (node (lf 80999653353768227677749252) (lf 900819985864507403) (lf 1071947978161717286) (lf 80999653353768227677749252)) (node (lf 12819243183) (lf 963864884029112364) (lf 12819243183) (lf 12819243183)) (node (lf 14295916691) (lf 136352864600136) (lf 14295916691) (lf 14295916691)) (node (lf 2056413) (lf 6493929528659879837704) (lf 2056413) (lf 2056413))) (node (node (lf 83418980840614172431630340) (lf 117656804900950) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 135802505322647) (lf 8265123228703135580212) (lf 135802505322647) (lf 135802505322647)) (node (lf 15101305037) (lf 1117012562812010586) (lf 15101305037) (lf 15101305037)) (node (lf 3408153) (lf 6051198665889813790732) (lf 3408153) (lf 3408153))) (node (node (lf 14832345229) (lf 981884780365135896) (lf 14832345229) (lf 14832345229)) (node (lf 565315) (lf 8265123229802647207990) (lf 565315) (lf 565315)) (node (lf 9003074083391570215076) (lf 1103478675661520916) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3547567) (lf 7453178241490100633620) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1089541) (lf 98965375057944) (lf 8781650060673777647638) (lf 1089541)) (node (lf 127554490237064) (lf 864776894657544220) (lf 127554490237064) (lf 127554490237064)) (node (lf 120410416439491) (lf 981890280339488832) (lf 120410416439491) (lf 120410416439491)) (node (lf 679987) (lf 138002265882680) (lf 679987) (lf 679987))) (node (node (lf 148436083146762) (lf 126453166161978) (lf 7231979454286396899370) (lf 148436083146762)) (node (lf 106114751783085) (lf 9150539918246993887276) (lf 106114751783085) (lf 106114751783085)) (node (lf 14832804037) (lf 1035940072937799756) (lf 14832804037) (lf 14832804037)) (node (lf 991329) (lf 6493992579054663139336) (lf 991329) (lf 991329))) (node (node (lf 47832447000599) (lf 15436144742) (lf 47832447000599) (lf 47832447000599)) (node (lf 66524279119897) (lf 1053941277307781172) (lf 66524279119897) (lf 66524279119897)) (node (lf 12913288357382577635358) (lf 1117018060370149476) (lf 12913288357382577635358) (lf 12913288357382577635358)) (node (lf 3260709) (lf 7010438364923710062604) (lf 3260709) (lf 3260709))) (node (node (lf 123158188490896) (lf 105561572507672) (lf 123158188490896) (lf 123158188490896)) (node (lf 46734412128261) (lf 12214845494) (lf 46734412128261) (lf 46734412128261)) (node (lf 9076870068535266394278) (lf 1130507970141470742) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3342667) (lf 7231916391796985692180) (lf 3342667) (lf 3342667)))) (node (node (node (lf 11074117765) (lf 85765799510027) (lf 7453367395972985421850) (lf 11074117765)) (node (lf 1053937981860438154) (lf 9150539909450900865052) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 130305886871749) (lf 7822338331533634011208) (lf 130305886871749) (lf 130305886871749)) (node (lf 1728691) (lf 1130525565817438282) (lf 1728691) (lf 1728691))) (node (node (lf 139273) (lf 963880280748900424) (lf 7453367408067613327408) (lf 139273)) (node (lf 12282388643) (lf 1053936879261270060) (lf 12282388643) (lf 12282388643)) (node (lf 14430150857) (lf 8486484176279750525014) (lf 14430150857) (lf 14430150857)) (node (lf 3514795) (lf 7010528434717234380808) (lf 3514795) (lf 3514795))) (node (node (lf 1269787) (lf 136348502573176) (lf 1269787) (lf 1269787)) (node (lf 12685058221) (lf 100064014319670) (lf 12685058221) (lf 12685058221)) (node (lf 7181475939) (lf 1130496974085505032) (lf 7181475939) (lf 7181475939)) (node (lf 3522861) (lf 7010528436916257636364) (lf 3522861) (lf 3522861))) (node (node (lf 15235113123) (lf 981901273039798296) (lf 15235113123) (lf 15235113123)) (node (lf 125907571875973) (lf 1026930672914726970) (lf 125907571875973) (lf 125907571875973)) (node (lf 16712016103) (lf 1103509462390210586) (lf 16712016103) (lf 16712016103)) (node (lf 3391835) (lf 8560289130689348747284) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1188989885655154697) (lf 1116987274916986924) (lf 7231979450987862016036) (lf 1188989885655154697)) (node (lf 95119232770189) (lf 6715425585324827770924) (lf 95119232770189) (lf 95119232770189)) (node (lf 6510157841) (lf 8412697192288196706376) (lf 6510157841) (lf 6510157841)) (node (lf 16712130791) (lf 7453115184498247565320) (lf 16712130791) (lf 16712130791))) (node (node (lf 14161191059) (lf 13691347020) (lf 1071967769371164728) (lf 14161191059)) (node (lf 1098977826827436180) (lf 8633941016587685855284) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 52232909840411) (lf 1117010363788755030) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244303) (lf 7231979435594699227144) (lf 3244303) (lf 3244303))) (node (node (lf 85772310036618) (lf 1053936877918584856) (lf 85772310036618) (lf 85772310036618)) (node (lf 105565935550638) (lf 7896125297933001785398) (lf 105565935550638) (lf 105565935550638)) (node (lf 57731139264581) (lf 1130494775330652172) (lf 57731139264581) (lf 57731139264581)) (node (lf 3178809) (lf 8781532961585907662860) (lf 3178809) (lf 3178809))) (node (node (lf 11611185285) (lf 14630469656) (lf 11611185285) (lf 11611185285)) (node (lf 179227241021506) (lf 14362001466) (lf 179227241021506) (lf 179227241021506)) (node (lf 131407411765419) (lf 1130507971215212582) (lf 131407411765419) (lf 131407411765419)) (node (lf 3309929) (lf 7453223278585886048278) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 1335429) (lf 3252619) (lf 1044917583901818902) (lf 1335429)) (node (lf 11879637157) (lf 7379508363183486566428) (lf 11879637157) (lf 11879637157)) (node (lf 58829979623499) (lf 109964048269376) (lf 58829979623499) (lf 58829979623499)) (node (lf 131407411994799) (lf 138000520904752) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 112710479126669) (lf 1035927979182309430) (lf 8560145025396877279270) (lf 112710479126669)) (node (lf 16040452267) (lf 94566456180780) (lf 16040452267) (lf 16040452267)) (node (lf 14698569923) (lf 9150539935839179931724) (lf 14698569923) (lf 14698569923)) (node (lf 2007229) (lf 7453160220494521352200) (lf 2007229) (lf 2007229))) (node (node (lf 99516339626117) (lf 1053962168901124186) (lf 99516339626117) (lf 99516339626117)) (node (lf 1107989974220161174) (lf 981883683269722164) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 14832738461) (lf 126458870415456) (lf 14832738461) (lf 14832738461)) (node (lf 3195163) (lf 666609714423037964) (lf 3195163) (lf 3195163))) (node (node (lf 4228112411) (lf 1116992771199516696) (lf 4228112411) (lf 4228112411)) (node (lf 14161584323) (lf 9150566945342316298294) (lf 14161584323) (lf 14161584323)) (node (lf 61029942616103) (lf 1130507970007253012) (lf 61029942616103) (lf 61029942616103)) (node (lf 3342661) (lf 738671706507608084) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4630585349) (lf 116553869885451) (lf 7453232287984164061210) (lf 4630585349)) (node (lf 32438613270563) (lf 7822284264148849655836) (lf 32438613270563) (lf 32438613270563)) (node (lf 8634058124478226456770) (lf 8634103152771341254720) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 2007267) (lf 138004279394360) (lf 2007267) (lf 2007267))) (node (node (lf 1695889) (lf 136348770959418) (lf 7453367404769078444074) (lf 1695889)) (node (lf 106114751766673) (lf 117659287601196) (lf 106114751766673) (lf 106114751766673)) (node (lf 9003002017000365523092) (lf 1117004866230616140) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3187075) (lf 7453223270889304653832) (lf 3187075) (lf 3187075))) (node (node (lf 10256777044239291965458) (lf 126452293746699) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 11511308769138242404376) (lf 864791188308705334) (lf 11511308769138242404376) (lf 11511308769138242404376)) (node (lf 122610245099727) (lf 15436071014) (lf 122610245099727) (lf 122610245099727)) (node (lf 3211559) (lf 8559964867118130970636) (lf 3211559) (lf 3211559))) (node (node (lf 2885984291) (lf 981894675969933336) (lf 2885984291) (lf 2885984291)) (node (lf 97926681115943859833552900) (lf 954868679756480570) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1108016365720846502) (lf 1130534358420930582) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3211601) (lf 855765297222058004) (lf 3211601) (lf 3211601)))) (node (node (node (lf 13221798021) (lf 963856091493089308) (lf 8781650062872800903194) (lf 13221798021)) (node (lf 26941055131685) (lf 8265123215508996046876) (lf 26941055131685) (lf 26941055131685)) (node (lf 130305886822541) (lf 112163608428616) (lf 130305886822541) (lf 130305886822541)) (node (lf 2007253) (lf 1130534363252768862) (lf 2007253) (lf 2007253))) (node (node (lf 11879456909) (lf 1035937874518523976) (lf 8781650074967428808752) (lf 11879456909)) (node (lf 31339638579237) (lf 819754092120686644) (lf 31339638579237) (lf 31339638579237)) (node (lf 16711868617) (lf 8486511197877514797142) (lf 16711868617) (lf 16711868617)) (node (lf 3227913) (lf 792708304966385672) (lf 3227913) (lf 3227913))) (node (node (lf 50029725442067) (lf 85765799510040) (lf 50029725442067) (lf 50029725442067)) (node (lf 1564735) (lf 7896071254737473241142) (lf 1564735) (lf 1564735)) (node (lf 7181459523) (lf 1130507969201946632) (lf 7181459523) (lf 7181459523)) (node (lf 3309873) (lf 7453277316283856453644) (lf 3309873) (lf 3309873))) (node (node (lf 55528894275619) (lf 14227767320) (lf 55528894275619) (lf 55528894275619)) (node (lf 125908377182341) (lf 963882476215304250) (lf 125908377182341) (lf 125908377182341)) (node (lf 16712016073) (lf 1130496975964553252) (lf 16712016073) (lf 16712016073)) (node (lf 3211615) (lf 693636809745448982) (lf 3211615) (lf 3211615)))) (node (node (node (lf 1138699) (lf 864790093830291508) (lf 8781650068370359042084) (lf 1138699)) (node (lf 103915728511117) (lf 8486313016404165951532) (lf 103915728511117) (lf 103915728511117)) (node (lf 184724396507152) (lf 123158724870216) (lf 184724396507152) (lf 184724396507152)) (node (lf 16577781943) (lf 6272559592575707807752) (lf 16577781943) (lf 16577781943))) (node (node (lf 12013756563) (lf 1053958870366240852) (lf 7453367415764194721854) (lf 12013756563)) (node (lf 34638441930791) (lf 112162266251316) (lf 34638441930791) (lf 34638441930791)) (node (lf 121510733373595) (lf 9150593986731289870426) (lf 121510733373595) (lf 121510733373595)) (node (lf 3522835) (lf 8781505937789120135176) (lf 3522835) (lf 3522835))) (node (node (lf 1286173) (lf 98959939239960) (lf 1286173) (lf 1286173)) (node (lf 12819284142) (lf 8633995060882726027318) (lf 12819284142) (lf 12819284142)) (node (lf 1603336999258325028) (lf 137998104985612) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3309881) (lf 8560289126291302236172) (lf 3309881) (lf 3309881))) (node (node (lf 15369281669) (lf 123153758814232) (lf 15369281669) (lf 15369281669)) (node (lf 598085) (lf 1053962166686400570) (lf 598085) (lf 598085)) (node (lf 9224444023324234301610) (lf 1130525563401519142) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3441003) (lf 8191102048734865047574) (lf 3441003) (lf 3441003)))))) (node (node (node (node (node (lf 548869) (lf 3244399) (lf 7010528442413815775254) (lf 548869)) (node (lf 1368103) (lf 126452293746712) (lf 1368103) (lf 1368103)) (node (lf 7047028745) (lf 15301640250) (lf 7047028745) (lf 7047028745)) (node (lf 15906726061) (lf 134701583368234) (lf 15906726061) (lf 15906726061))) (node (node (lf 1155211) (lf 963869285632622644) (lf 792724797640802342) (lf 1155211)) (node (lf 8707709976289488486564) (lf 819749694074175532) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5704933443) (lf 1026930674659786824) (lf 5704933443) (lf 5704933443)) (node (lf 8121032761) (lf 7453151213295266594824) (lf 8121032761) (lf 8121032761))) (node (node (lf 29139004497941) (lf 1008923973335646294) (lf 8781560010671462629438) (lf 29139004497941)) (node (lf 93696104730989123407855654) (lf 116560312827956) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9224362949183415074970) (lf 1026940570264436826) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3293461) (lf 8191264170624869285896) (lf 3293461) (lf 3293461))) (node (node (lf 10537361557) (lf 12080021528) (lf 10537361557) (lf 10537361557)) (node (lf 4362543153) (lf 9150539923744552026166) (lf 4362543153) (lf 4362543153)) (node (lf 130307766132933) (lf 1103509461450686476) (lf 130307766132933) (lf 130307766132933)) (node (lf 3506491) (lf 7010438369321756573716) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1204363) (lf 3187075) (lf 8560145016600784257046) (lf 1204363)) (node (lf 15637733513) (lf 810733703289798684) (lf 15637733513) (lf 15637733513)) (node (lf 12175328519691862294538) (lf 954868682575216704) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 131407076245678) (lf 1130525564072607792) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 6346382602072256233604) (lf 105562444922938) (lf 792726996664057898) (lf 6346382602072256233604)) (node (lf 1450033) (lf 7822320301741961707564) (lf 1450033) (lf 1450033)) (node (lf 186922681647124) (lf 9150566957436944203852) (lf 186922681647124) (lf 186922681647124)) (node (lf 8523800671) (lf 693629113164054536) (lf 8523800671) (lf 8523800671))) (node (node (lf 954848892909928580) (lf 15033524320) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 31339772813337) (lf 8634103146174271488052) (lf 31339772813337) (lf 31339772813337)) (node (lf 69825498701911) (lf 126459138850916) (lf 69825498701911) (lf 69825498701911)) (node (lf 3375389) (lf 8559955859918876213260) (lf 3375389) (lf 3375389))) (node (node (lf 12953297041) (lf 475160) (lf 12953297041) (lf 12953297041)) (node (lf 1613893) (lf 8634112154473037873206) (lf 1613893) (lf 1613893)) (node (lf 7449927719) (lf 1130488178931875862) (lf 7449927719) (lf 7449927719)) (node (lf 3293511) (lf 7453232284685629177876) (lf 3293511) (lf 3293511)))) (node (node (node (lf 4630683653) (lf 128652189450264) (lf 855768595756941338) (lf 4630683653)) (node (lf 10994736881380184383498) (lf 112160655638556) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 8634058124478159274122) (lf 1035933475868033088) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2023635) (lf 1130514569895690302) (lf 2023635) (lf 2023635))) (node (node (lf 1695919) (lf 1053947875249963072) (lf 882802288551723056) (lf 1695919)) (node (lf 3959857203) (lf 981879285223211052) (lf 3959857203) (lf 3959857203)) (node (lf 14430134423) (lf 125358553464916) (lf 14430134423) (lf 14430134423)) (node (lf 3260675) (lf 7010510420318724866056) (lf 3260675) (lf 3260675))) (node (node (lf 117659959222406) (lf 128652189614186) (lf 117659959222406) (lf 117659959222406)) (node (lf 1414164371814629418) (lf 981884780365168694) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 122610177982670) (lf 16644030584) (lf 122610177982670) (lf 122610177982670)) (node (lf 3162411) (lf 738667308461096972) (lf 3162411) (lf 3162411))) (node (node (lf 11476967587) (lf 109959619084312) (lf 11476967587) (lf 11476967587)) (node (lf 117111747289283) (lf 1053947873035026490) (lf 117111747289283) (lf 117111747289283)) (node (lf 66527500738633) (lf 134700509626394) (lf 66527500738633) (lf 66527500738633)) (node (lf 3391829) (lf 1071938082557067284) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1122313) (lf 954857688331354156) (lf 7453250307880231714852) (lf 1122313)) (node (lf 1351104630041640972) (lf 1026906485403975708) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 8707854107422429315212) (lf 116561655005256) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8121147479) (lf 6051162634893771505672) (lf 8121147479) (lf 8121147479))) (node (node (lf 1543675923) (lf 109960223506504) (lf 1071961172301299768) (lf 1543675923)) (node (lf 1387137825643986964) (lf 100067638165556) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 123159665344712) (lf 1026938371241181270) (lf 123159665344712) (lf 123159665344712)) (node (lf 3195149) (lf 8781442887394336833544) (lf 3195149) (lf 3195149))) (node (node (lf 50031738707987) (lf 1035913683047514136) (lf 50031738707987) (lf 50031738707987)) (node (lf 69823216705591) (lf 105565330604086) (lf 69823216705591) (lf 69823216705591)) (node (lf 15772475619) (lf 1130531058946473992) (lf 15772475619) (lf 15772475619)) (node (lf 3473717) (lf 1044912086343680012) (lf 3473717) (lf 3473717))) (node (node (lf 10773348927598900822020) (lf 1026938369496236056) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 8412670172895966150788) (lf 1117004865827602490) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1630363545429098538) (lf 1130514568150859812) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3391845) (lf 8781343815899115896854) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 286739) (lf 3482023) (lf 792716001547780118) (lf 286739)) (node (lf 1324114369164140578) (lf 1032216) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 15638012101) (lf 126452293746746) (lf 15638012101) (lf 15638012101)) (node (lf 1067481769849749676) (lf 1103492970789290026) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1155085) (lf 100064886734902) (lf 909818389160460326) (lf 1155085)) (node (lf 8707709976289488437388) (lf 819749698637578284) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14430150867) (lf 1035937873914544200) (lf 14430150867) (lf 14430150867)) (node (lf 2056427) (lf 5682272789415183171592) (lf 2056427) (lf 2056427))) (node (node (lf 46732801122309) (lf 1053959969877868630) (lf 8560289160376162697290) (lf 46732801122309)) (node (lf 105015642841239) (lf 8265105214304626065460) (lf 105015642841239) (lf 105015642841239)) (node (lf 14832853197) (lf 128657491050586) (lf 14832853197) (lf 14832853197)) (node (lf 3277079) (lf 8781695088973470040072) (lf 3277079) (lf 3277079))) (node (node (lf 12684861589) (lf 864791188308672536) (lf 12684861589) (lf 12684861589)) (node (lf 12953559217) (lf 117659958689846) (lf 12953559217) (lf 12953559217)) (node (lf 9003074085041039229124) (lf 1130493676355878932) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3277119) (lf 8781325800401094754324) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1597587) (lf 85763786211339) (lf 8560172038198548529174) (lf 1597587)) (node (lf 15637815433) (lf 8412535038512355262492) (lf 15637815433) (lf 15637815433)) (node (lf 120410282221763) (lf 8265123235300205346880) (lf 120410282221763) (lf 120410282221763)) (node (lf 974899) (lf 134703328297016) (lf 974899) (lf 974899))) (node (node (lf 7527046286980775231620) (lf 119856096297018) (lf 999892582073303082) (lf 7527046286980775231620)) (node (lf 167130062790672) (lf 112161729380396) (lf 167130062790672) (lf 167130062790672)) (node (lf 14295916741) (lf 125358016593996) (lf 14295916741) (lf 14295916741)) (node (lf 1040505) (lf 8191047997842755108872) (lf 1040505) (lf 1040505))) (node (node (lf 954862087519248516) (lf 15301959780) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 66524279136281) (lf 126455917625396) (lf 66524279136281) (lf 66524279136281)) (node (lf 69825364451359) (lf 1053967665586847844) (lf 69825364451359) (lf 69825364451359)) (node (lf 3178789) (lf 6272568601973985820684) (lf 3178789) (lf 3178789))) (node (node (lf 12886179984) (lf 1026926274868150296) (lf 12886179984) (lf 12886179984)) (node (lf 55530505183301) (lf 9150639002936354357302) (lf 55530505183301) (lf 55530505183301)) (node (lf 131407143526567) (lf 1130500273559961622) (lf 131407143526567) (lf 131407143526567)) (node (lf 3244363) (lf 7453250299084138692628) (lf 3244363) (lf 3244363)))) (node (node (node (lf 11074084997) (lf 9329164312) (lf 1071941381091950618) (lf 11074084997)) (node (lf 783720904639398026) (lf 8486457122796149047324) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5167947789) (lf 136352327729216) (lf 5167947789) (lf 5167947789)) (node (lf 2056371) (lf 1130534361105285182) (lf 2056371) (lf 2056371))) (node (node (lf 3288473613) (lf 918844284475113544) (lf 1071953475719856176) (lf 3288473613)) (node (lf 12282405043) (lf 125355869110316) (lf 12282405043) (lf 12282405043)) (node (lf 135804653068439) (lf 136353669906516) (lf 135804653068439) (lf 135804653068439)) (node (lf 3326211) (lf 8781397851398063046664) (lf 3326211) (lf 3326211))) (node (node (lf 31337759285257) (lf 1106046) (lf 31337759285257) (lf 31337759285257)) (node (lf 12953559221) (lf 1053942375476838454) (lf 12953559221) (lf 12953559221)) (node (lf 1843421) (lf 1130488177992351752) (lf 1843421) (lf 1843421)) (node (lf 3309867) (lf 7453232280287582666764) (lf 3309867) (lf 3309867))) (node (node (lf 12013854883) (lf 1053954470104891416) (lf 12013854883) (lf 12013854883)) (node (lf 125907840344261) (lf 918844280247222330) (lf 125907840344261) (lf 125907840344261)) (node (lf 1621361843598295112) (lf 1103492969715548186) (lf 1621361843598295112) (lf 1621361843598295112)) (node (lf 3539285) (lf 8560172037099036901396) (lf 3539285) (lf 3539285)))) (node (node (node (lf 9740205143287027277828) (lf 1053936880133685292) (lf 909817289648832548) (lf 9740205143287027277828)) (node (lf 97318390292621) (lf 136349911810076) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040845519) (lf 117661166649416) (lf 16040845519) (lf 16040845519)) (node (lf 7986798679) (lf 630578718380752904) (lf 7986798679) (lf 7986798679))) (node (node (lf 10134659219) (lf 1035940073810214988) (lf 1071964470836232248) (lf 10134659219)) (node (lf 103915996881045) (lf 1053941275965210676) (lf 103915996881045) (lf 103915996881045)) (node (lf 136354475966664) (lf 128657222615126) (lf 136354475966664) (lf 136354475966664)) (node (lf 3326221) (lf 999873890375630856) (lf 3326221) (lf 3326221))) (node (node (lf 85232590957988797898440714) (lf 85770362912792) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 11732696719620923899934) (lf 109963377180726) (lf 11732696719620923899934) (lf 11732696719620923899934)) (node (lf 15772442787) (lf 1130485979237498892) (lf 15772442787) (lf 15772442787)) (node (lf 3408183) (lf 8560145011103226118156) (lf 3408183) (lf 3408183))) (node (node (lf 125905692565667) (lf 1008926169741606936) (lf 125905692565667) (lf 125905692565667)) (node (lf 6912925769) (lf 1117009263874179130) (lf 6912925769) (lf 6912925769)) (node (lf 130307900334283) (lf 1130500274633703462) (lf 130307900334283) (lf 130307900334283)) (node (lf 3539301) (lf 738672806019235862) (lf 3539301) (lf 3539301))))) (node (node (node (node (lf 1106053) (lf 3473779) (lf 882787994900561942) (lf 1106053)) (node (lf 15503581351) (lf 94568469331996) (lf 15503581351) (lf 15503581351)) (node (lf 127556839309448) (lf 16643981370) (lf 127556839309448) (lf 127556839309448)) (node (lf 201219084509286) (lf 1130531061228175402) (lf 201219084509286) (lf 201219084509286))) (node (node (lf 81000833945388945089052676) (lf 900819990360948790) (lf 7231979452087373643814) (lf 81000833945388945089052676)) (node (lf 16040468655) (lf 981879282807029804) (lf 16040468655) (lf 16040468655)) (node (lf 14698602707) (lf 13422805064) (lf 14698602707) (lf 14698602707)) (node (lf 2056381) (lf 675614714654539784) (lf 2056381) (lf 2056381))) (node (node (lf 99516339626131) (lf 117656200593419) (lf 99516339626131) (lf 99516339626131)) (node (lf 135801968320663) (lf 8634058110177997701172) (lf 135801968320663) (lf 135801968320663)) (node (lf 15101304989) (lf 125359358771296) (lf 15101304989) (lf 15101304989)) (node (lf 3490073) (lf 6124985642184786214924) (lf 3490073) (lf 3490073))) (node (node (lf 103914386137229) (lf 1026920777309929496) (lf 103914386137229) (lf 103914386137229)) (node (lf 5033730115) (lf 8486484158687564480566) (lf 5033730115) (lf 5033730115)) (node (lf 9003074085041038983332) (lf 1130500273425743892) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3178821) (lf 8781343814799604269076) (lf 3178821) (lf 3178821)))) (node (node (node (lf 872488965) (lf 105562444922904) (lf 7453223280784909303834) (lf 872488965)) (node (lf 127555161342088) (lf 954848888547131420) (lf 127555161342088) (lf 127555161342088)) (node (lf 129206509461699) (lf 123158187999296) (lf 129206509461699) (lf 129206509461699)) (node (lf 1666396739890462770) (lf 134705073340472) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1187979) (lf 128652189450298) (lf 7453340383171314171946) (lf 1187979)) (node (lf 12953460911) (lf 8043744281021662281772) (lf 12953460911) (lf 12953460911)) (node (lf 14832803989) (lf 128656551526476) (lf 14832803989) (lf 14832803989)) (node (lf 991297) (lf 738665109437841416) (lf 991297) (lf 991297))) (node (node (lf 10256632915856673923090) (lf 15435874315) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 66524816023577) (lf 136351522422836) (lf 66524816023577) (lf 66524816023577)) (node (lf 123710025195735) (lf 128658296356966) (lf 123710025195735) (lf 123710025195735)) (node (lf 3309861) (lf 7231799293808627335180) (lf 3309861) (lf 3309861))) (node (node (lf 15033958544) (lf 918844280247222296) (lf 15033958544) (lf 15033958544)) (node (lf 97926090784102505085681668) (lf 1116992771602710582) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1071984270166999206) (lf 1130511268676403222) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3457357) (lf 7453277320681902964756) (lf 3457357) (lf 3457357)))) (node (node (node (lf 13221601413) (lf 900805696709787676) (lf 8191237158922709663770) (lf 13221601413)) (node (lf 1053936882281627786) (lf 954848891365916700) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 112713566560397) (lf 7896125307828606435400) (lf 112713566560397) (lf 112713566560397)) (node (lf 9224480056518695862450) (lf 1103509465611436106) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 401425) (lf 981894679258415176) (lf 8191264192615101841456) (lf 401425)) (node (lf 12282388627) (lf 136350985551916) (lf 12282388627) (lf 12282388627)) (node (lf 16711868629) (lf 119861129461846) (lf 16711868629) (lf 16711868629)) (node (lf 3547567) (lf 7231889363602151653384) (lf 3547567) (lf 3547567))) (node (node (lf 17044376608787) (lf 136348771008632) (lf 17044376608787) (lf 17044376608787)) (node (lf 12685058205) (lf 7379562420672666271798) (lf 12685058205) (lf 12685058205)) (node (lf 6778806339) (lf 1130500272620437512) (lf 6778806339) (lf 6778806339)) (node (lf 3178801) (lf 7231889365801174908940) (lf 3178801) (lf 3178801))) (node (node (lf 8338730055520019054755) (lf 1026937269984591896) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 125908377247941) (lf 13422362682) (lf 125908377247941) (lf 125908377247941)) (node (lf 15638257865) (lf 1130531060154433562) (lf 15638257865) (lf 15638257865)) (node (lf 3440987) (lf 8781650059574266019860) (lf 3440987) (lf 3440987)))) (node (node (node (lf 13490004101) (lf 94567060717612) (lf 7453340379872779288612) (lf 13490004101)) (node (lf 130303739125901) (lf 7527082324569524437036) (lf 130303739125901) (lf 130303739125901)) (node (lf 1513262256455483408) (lf 8486484168583169130568) (lf 1513262256455483408) (lf 1513262256455483408)) (node (lf 16712130775) (lf 8190984947447971807240) (lf 16712130775) (lf 16712130775))) (node (node (lf 10403111059) (lf 981901276328181844) (lf 1044957166320730168) (lf 10403111059)) (node (lf 9002857884217955877012) (lf 105565196386356) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1558297154224275530) (lf 8412724223781565628506) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3260687) (lf 7453340364479616499720) (lf 3260687) (lf 3260687))) (node (node (lf 119857237680266) (lf 11543085080) (lf 119857237680266) (lf 119857237680266)) (node (lf 12886466742) (lf 8043699250522946633782) (lf 12886466742) (lf 12886466742)) (node (lf 57731139018789) (lf 1130496974353940492) (lf 57731139018789) (lf 57731139018789)) (node (lf 3211577) (lf 8191264172823892541452) (lf 3211577) (lf 3211577))) (node (node (lf 15369347237) (lf 1117012562409111576) (lf 15369347237) (lf 15369347237)) (node (lf 179227241136200) (lf 1117010363385823290) (lf 179227241136200) (lf 179227241136200)) (node (lf 129207851638955) (lf 1130511269750145062) (lf 129207851638955) (lf 129207851638955)) (node (lf 3342697) (lf 747680005273993238) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 1597573) (lf 3375481) (lf 1071939182068695062) (lf 1597573)) (node (lf 11208532105) (lf 8412526031313100505116) (lf 11208532105) (lf 11208532105)) (node (lf 58829979607107) (lf 900825487046672448) (lf 58829979607107) (lf 58829979607107)) (node (lf 131407344877774) (lf 1130507971886301232) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 112711552868493) (lf 12214919222) (lf 7453367402570055188518) (lf 112711552868493)) (node (lf 12819226791) (lf 8043645201829859950636) (lf 12819226791) (lf 12819226791)) (node (lf 14698569875) (lf 8043744298613848326220) (lf 14698569875) (lf 14698569875)) (node (lf 1941725) (lf 8191029983444245594120) (lf 1941725) (lf 1941725))) (node (node (lf 117108525670533) (lf 14630871130) (lf 117108525670533) (lf 117108525670533)) (node (lf 1107986125593821334) (lf 8634085131775761973300) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 8265136760400524181660) (lf 128657893703776) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3244315) (lf 7010429357724455305228) (lf 3244315) (lf 3244315))) (node (node (lf 6375596059) (lf 100064014286872) (lf 6375596059) (lf 6375596059)) (node (lf 15235326147) (lf 981884782781349942) (lf 15235326147) (lf 15235326147)) (node (lf 7047274535) (lf 1103492969312894996) (lf 7047274535) (lf 7047274535)) (node (lf 3162439) (lf 7231862348601457147924) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1409392645) (lf 116557561364504) (lf 8191102050933888303130) (lf 1409392645)) (node (lf 58826892337187) (lf 864776898818342940) (lf 58826892337187) (lf 58826892337187)) (node (lf 8043708269824413548682) (lf 125357211287616) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2007251) (lf 134706147213368) (lf 2007251) (lf 2007251))) (node (node (lf 1433739) (lf 9060728890) (lf 8191264189316566958122) (lf 1433739)) (node (lf 12953460881) (lf 9150548925446248644652) (lf 12953460881) (lf 12953460881)) (node (lf 1761367) (lf 8043744303011894837332) (lf 1761367) (lf 1761367)) (node (lf 3195139) (lf 8191093033839028895752) (lf 3195139) (lf 3195139))) (node (node (lf 118209782145171) (lf 15704342539) (lf 118209782145171) (lf 118209782145171)) (node (lf 11511308769138242387992) (lf 900819985864540214) (lf 11511308769138242387992) (lf 11511308769138242387992)) (node (lf 1008928926708973774) (lf 1117019159881777254) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3227943) (lf 6125012663782550487052) (lf 3227943) (lf 3227943))) (node (node (lf 2886000675) (lf 1008916274136809496) (lf 2886000675) (lf 2886000675)) (node (lf 97926681115943860034904068) (lf 963875879145439290) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1908841) (lf 1130493676758532122) (lf 1908841) (lf 1908841)) (node (lf 3244369) (lf 882786895388934164) (lf 3244369) (lf 3244369)))) (node (node (node (lf 7231862348606289805445) (lf 981870490002604060) (lf 747687701855387684) (lf 7231862348606289805445)) (node (lf 26941055131661) (lf 8634058096983858167836) (lf 26941055131661) (lf 26941055131661)) (node (lf 1062970472097464516) (lf 918844283602698312) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 2007221) (lf 1130534363923857512) (lf 2007221) (lf 2007221))) (node (node (lf 1187977) (lf 1053952273296474184) (lf 882809985133166648) (lf 1187977)) (node (lf 31339638579221) (lf 7822239241346715402292) (lf 31339638579221) (lf 31339638579221)) (node (lf 15101239497) (lf 123159664394326) (lf 15101239497) (lf 15101239497)) (node (lf 3260681) (lf 7010555456314998652936) (lf 3260681) (lf 3260681))) (node (node (lf 50031738724379) (lf 864776894657298456) (lf 50031738724379) (lf 50031738724379)) (node (lf 35738356244535) (lf 8043645207327418089526) (lf 35738356244535) (lf 35738356244535)) (node (lf 15504023779) (lf 1103492968507588616) (lf 15504023779) (lf 15504023779)) (node (lf 3326257) (lf 855760899175546892) (lf 3326257) (lf 3326257))) (node (node (lf 55528894341157) (lf 1117009263874179096) (lf 55528894341157) (lf 55528894341157)) (node (lf 8412670172896167502018) (lf 981896874993221690) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1117020816129425608) (lf 1130500274499485732) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3277151) (lf 7010456384819777716246) (lf 3277151) (lf 3277151)))) (node (node (node (lf 106507) (lf 900818890849321012) (lf 765703199876530214) (lf 106507)) (node (lf 130304007577741) (lf 8633886968994110799916) (lf 130304007577741) (lf 130304007577741)) (node (lf 1513262256455483408) (lf 1008916276150272072) (lf 1513262256455483408) (lf 1513262256455483408)) (node (lf 16577650871) (lf 6493920521460625080328) (lf 16577650871) (lf 16577650871))) (node (node (lf 14161240211) (lf 14228185172) (lf 8560172060188781084734) (lf 14161240211)) (node (lf 34638441930775) (lf 9150503893848021368884) (lf 34638441930775) (lf 34638441930775)) (node (lf 122610245001371) (lf 1008926171754922074) (lf 122610245001371) (lf 122610245001371)) (node (lf 3178773) (lf 7453367386077380771848) (lf 3178773) (lf 3178773))) (node (node (lf 15944730714125) (lf 900818886352863256) (lf 15944730714125) (lf 15944730714125)) (node (lf 1581121) (lf 112162400469046) (lf 1581121) (lf 1581121)) (node (lf 1603338648727093284) (lf 1130507969470382092) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3359035) (lf 5682272796012252938260) (lf 3359035) (lf 3359035))) (node (node (lf 125906229502117) (lf 1053967664244621336) (lf 125906229502117) (lf 125906229502117)) (node (lf 7047028805) (lf 14630469690) (lf 7047028805) (lf 7047028805)) (node (lf 9224435015574619766954) (lf 1103509463195516966) (lf 9224435015574619766954) (lf 9224435015574619766954)) (node (lf 3457387) (lf 8560036930209727168534) (lf 3457387) (lf 3457387)))))))
set_option maxRecDepth 524288 in
private def p42544 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a5c349868f016e02ec1bc82bd01b60a2c899c28f084b071c12c4251a232386412891cb1c56097c6c480db223238648e58e2b04a2097c6c4808704ba37ac02a8e410106029c055818d1b4a06246ec913302fa1092899c0551c561a5434986910c96190c0a78d69045a450472f845f043e035c89985b31c06167c685442584a2446470c91cb1c56097c6c4808704ba37ac02a80a7031a369404180e9238e10946de819b238a476e09b91d98e1a475e36286a78dea02d2212d1c704a2446470c91cb1c56097c6c4808704ba37ac02a80a70156020c21291331cb613d472e84c90d22151c3538540a267112434884571ca60e541fe87b11cba11ac2a185470a9212fc89951d1904e1e7a3d8c19f016a1bc437a86bd0d8a1eec3d184770a460fca212ce2b04be36240c68da501d2020c2128e5b0f6239740cf91d0a3ab1c748e9c8290de51ec6348846b23711096715825f1b1206346d280e90892020c348868f084a1ec4364872102de09044f9442581061a442128241134947460b591cf8e3a1b048e6c6f30169472e14a91c9871a0de28e3d1c906f20a548e351c9871a471e06b8e2aa38b390417d830106fa0a7c7014815816a205437c51c18d2246ee0448176a36b193c321806300ca0c7c8d24ac78e1e20243a04ac181a625e609b806d10f31c2443bc8270db113ce414870084a31a441288ac709e61acc54f425189e6446470c825106f22a9405d80c7236a390443b8ac112f206dc19b84db15b521de43c91b31bb221dc348868f097e151c72e84f51cb6111c0178142a36b0de414f83772343193c321831ea32f20b440844f3871a0dfc88c8e19010646d427951198d1e2ae604591ba84a3020c12891b5071a0dfc279d1af1c550946128837706f20bec18882950536380c7158e19037e082439d86bd0eae1acc1554251a36a1a446de84f31cba09441bc80c70536151c70c84bf15720394075919684a346d41bf8251052a0a6c7158e191577020c8d7425186fe13cc72e8dbd236a468456786910d1e193c321837d05f6390418f821104a2386455d8dd901d6470488c83930732396c8a6c08d2299446638586c10d7e1c2435e86e501d6020c88c8035002a06f46f5805900aa087c6d28d891ad203340bf8094a3831a4409e84bf0a9a150288cc37f0e121c2c35e86c10eea1afc8e28205223247046f581dd002947161bf864f05b6458419c821f029a35a28e0c205223207846f551198d5e0cea55dce410d2e1a44327863b011205ec00d80e501e23694179814b040a04dc6f5870905c21af43ba833889e736f48da91a10d2e1a44327863b0a5a13cc04284f51bb202240bd91c1003600b407280f11c32369455c837f15760df417d813d1c820bcc38482050d7a37ac39781bd05c201140f14abb81121a440bb91b5052a38ac8d680cf0312362255cc37706f20bec14f813d1c062a5638881bf102b0824369c6cd0e8513ce292852d0a42468456786910d1e19343218e5b011a47042688e1915722a5455d85550bca1ff4369881509e637640bb817b005e111c353c0c703560de2279c4f3068a1a9c88c47fb90561fea8e1c743016a1b3437c51b38d2246ca8e0c68f23770a6c12a51b5a3760de41c691b51c5546de04491b2a36b46ec1bc837f06fa0bec05980b10d221a3c15487570eb21af4360873b0dce46dc0608255236a386472e846b1cb646fc70183111b7a066c6ec8177030e06246d28d89089a00fc04c51bf837e08228dbc691236e37640cd819f1b7a39748dec4c90a8d46de3488089236e46d42a18e5ca3771a4405f80c7236a39748dcc54d0a8546de34881ab02ed46d634881a3033e36f46ec91b381ee05ea8d8c8270de146be06b91ad855246ae3ab91a98d7a1bc405a51a780a6029a8d2c0c306f9468e05d837ca3434674321863b0bb21a328cfc4b90255467656b919b8d5e2b628ccc64b0c8608642da5197a32637628cac1fb22c1464e3489189811205ea3b9c2a306f11b5e36b877283a346243bf41cf839e074432b409d813a11a28c8c15f03011d8e4158762a31f197c16782f2a31b031c2a2518b839200ca3b6c82d0ed946264168760a30f12142535185826a0c228c1c8150c6d1f26394871790461f2236ac6d50e2d1f6e3ed87e30f0d1f4e41687d28fa31f1441687d0a3030b948bfc7690daa1f34253517da2ea195a8bdc2e522f31ca43b2c8230ec945de24484f8a2eb00b40178570a2e70d4c35251718536093a8b7c29904a545b624184a4a2d7006c01783e0a2d3022c0e3829b04a509ce0e38273049d459e28981b0a2cb14540d8516385da03cc09251618cbe0d3c178515f81de04928aeccaf19721704659515b8e76456641387568f13209c3c4515786a21a928aac0bd0361454e03080df00f545463d2914f90121c3a0e5c0c1018a00ca0e4c1c90396195a8a6c46b088d452e33b8540a293037c0d7514788de0322250c0f50941451628a8464a287037c0d8514181be44fe030841100f544f60778126a277145423451398d1e305289bc38f226b038c160513387e644c623b879f225f209c3dd512d852e189a895cd6109ea358a894c20303e200ca893c51d06b21a92892c51d0d49448e14e8254a243073412747e790561f9a88fc60d223b1454352511b883a13ea88cc5550c6d445e24984950065442688485a7213544560e682990435) (ReplayFast.packedGroup 6 0x2d40cf8abb1c4d48b64e78def02b646849158e05037e021c91486910d1e193c325864306fa0bec8da80db063e082406491b30e7e371436286f5016a067c713846b0b7a38942d385e318160594684522b810e37bc347829b04aa09d41be825905f6007401181b901b608c411982090e8601ec36683fb08261e9c71083950b4e0fd2914c68f0102020c6e28e0523260a6c912c02d04b148766d780b50dea1b1439f921d24431a3c10491bf0372381414d8258a43b0c0470e5203a3d6480a8d0c15b139e37bc34891c71af2446403f8e0523420ddc9109225016a0df4063921d1b5e480c0d191c11c4e489e0d58542a43b06fc8d98dc5033e169c713921d041548960df86f50d8a1cfc911c5a7041548860688d78a43f014403d51a1939e056c6f791c7223238140df82fb04121cfc36286f51af201fc06880b5234246cc6e2819f243a389a8d9c0892365487603f873d0d821eb455d846b1c4a178c22692158732108a55dc691237129f62a681b6939f056c34a86930d221a3c14f8a7d238e485455d837906fa0c4410c921d1af238746d79203034647040c38e270356365c2a1814b08d6389423285e3089a273a90ed21f04be1a3c568921d15a5487e3478d7d1ade066c6b891c1030e35b40a58ddf940a283c3088a089577056c90a808314fa471c14f837906fa0dfc17d83110432377c90f8d7d1ade2aec12e8d73043e484c6a4521f86fe48626efc0831af238746d780d1016a486c3798d570d82087c3a48ddf04c206f41228ad1243b184456c521b806e03340a691f6a433020c12f9217819e46b290aca7d238e44647028d77242a033c03f829f06f20df4704837f05f60c446d691ad2426098c6aa821f1bb9485653e91c7223235dc14f86950d261a441bc837d062238246d69201034647040c38e130356364c2a1814b08d61194708844d13a1484e069814d016a1bc437a86bd0d8a1b64386921180da000c09b520f812a0aa4373920d90521d62905c68f16a22a341208baca413207438652078d1e31446248611188938a63868a85903a1bd253ec29f01b629f4043825100ca056c1bc837d01920dfc18891eb150a096c714475d8d9a1d72714c6910d1e38a4058920124060aa43ab86bd100a48142359207033636e42f18c1102ca343a903cdd10bc61854110859b1bad48168ee8dd30346369a8eec19b033e36ea714c2fb23ba37146d780eb1c3a087c1108d571c5205342cd8407026e1c2438786bd0d921b643d2807323ff001c1fa51dd958246ba6c7c5e31b712b0604080831b852a160e28055010e1a5c349864f0c9a192c31d80ab234e0bcc0808205039608841e4858e94fb0a7c043825100ca056c34b86930c9e18ec14391dd06f20df41bf82fb06220bc406d80c923d6469c5608d8f14fa47fc1708db31c3a2a146e451ff9b2e362c6c68a85833647fa53ec68f150a29fc10c861114f947fe04091ae9b1f36fc8ff8d8e95832b048ff920104ba480e6e2819b1b5d48066e1819b1b5947fe6d4819b1b7d2b0634b8693050e469c327863b05e20dfc8ff8ac11b7e363e0408d8ea3ff37146ef8daf1c3a365c07591fca34f021c0c691a6a3fb0b840a58339026e47ee8fc87749583021c12e8dc31b5a382407591fb014e00d4029804b1b262b046aa51fb831a364c170814b130d363e34b8693050e021c327864d1bbe36a46df8ddd1bc603ac8fd80ab014e11240c681011b1e072c0a58393085204dc6f3870b0bc61b043d68422a3f700d4029804b1b1e3544560c14b158147e64138708a3ef01b48fac0b5236346c436c51f390121c828eec29f04220df2128c68f23e5056e34b86930d1e09448ee808702b647b414f91cb050e47ce0e68258a3db056c6f58e030376094412d86970d2647b405891cb1c560a1c14d837d06f247c617d837f23c547be8ad82a8a3db09448f68e2b052a0ae41bc51ed82b637ac70181bb23ba021c128825b0d2e1a4c34782a7050e0a6c12c802d2326376404080d723d302d48d686f506fe1b141bb873f238b0bec1045199a37e0dfc17d837690ef21dc39d415ba3ba094413a8e19233205f48e08dd9238a09e4715808304b61a440d7837f235e056c0ac8bfea34b066c09b5199a34a0bec8ee825104f238ac8cc8d6904ea38648e2825b23da0de414f8e03237e1cec35e91e91c8147b68ee91eb1bb2469417d825104f238ac8cc8d6901a609d470c8083238a096c1bf8e4123d21af439d91ad237e066c70183111b7947ae0c491c0a3d3034c36c875705520dfc0d7818d23d146968ee825104f238ac8cc8d6901a609d470c825b06ee46941be837f053e390470181bf05521d5c3ad86bd0d8a1cec36e8209060236f40a080ef23d336948f2c039029e01b28ccd1dd04a209e471582751c32096c10f8e03037e46641bb837f045a397c8f4873b0d7a1d5c8f251e98b3e082a8ccd1dd04a209e4715821f1c0609d470c81bf00c2020c04391c504b61a44347864f0c8618ec17d831f236608246ec873b0e7a07dc11686bd0d82397c34691990eae1c743a4824523d203241b99149031a02946d2844322ba03a472d841d02d602c415651e9a3ba094413c8e2b04b6031c1bc91e786fe479606b82a8a3c70aa48ad8208a3c3209c39d51df90521c728eec251238e0a541bc82510572471e34b86930d1e1096145828f01160a6c21251c584a2)) (q (ReplayFast.packedGroup 6 0x193c321831f06ee487c1bf80c70536496c6f680830d7b02d437886bd0eae0aba297c23d02b61b244e786910d1e193c3258643236a0c7c8d1921f017e031c14d852f088e16f400f802f07260e6c8c98ac31b6e36b42d38abb0e861b343d383f507f6100403d8d4c95872b045618e091b9206fc2d3819b0d8a082a561c3010b4e2ea2297c9cf047a487c14d80bf0c86193c18f837706fe468c8da852f02b61b2434b86930c9636e471a8ac3060206fc104873b0d7a1d5c6d482af01a6033c6b08d83045a0a1c0eb926a9b53192c32185b5243639625ccc2e303a20d223bfc82d0efd2b0e9298e108d8306fc12287470e921af436087570e7a46641544a7f8e9227ce90682ac8a5f29fc0ad823d0d92273c348868f0c9e190c18f83772346487c1bf80bf018e0a6c9008dad1b66178c29792191ade47ac6d38ac304b609746d48055014e06ac2a18dbb09ea27cc5cc4ac3810a479a4f9c6970d221a3c327863b031a27cc1798327162d14be0ad823d139e487c14d92011b5a178c06386430c9e0c7c1bb86c90d221a3c91391c123d606ac8e38d6f0a86097c6dd8ad50a5e2b0a913c0b102b608f44e7921f053648046d685e314fe021436492671b4d48064e7823d243e0a6c06386430c9e0c7c1bb8a7f02b61a3c930819b0346489c18092792402178c5d652798d221a3c8c991c101e206ac2a18e131b46178c938c14b1331489e3488dc9244e38e2930c9cf047a487c14d86430c9e0c7c1bb837f0d92498470492191afa47ac6e4815b139e08f490f829b1c12178c53f80850d92035c9335261939e08f490f829b0c86193c18f8a7f02b602143648301242649849388d55237e1b1639f86c50dea49de06b80b4a4e3487c14d80bf0c86193c18f837706fe468c8da84190d2e1a4c325822d050e075c9359270a4eb09746b95273809a454a938c22d010a38042f1926f9bba35dc936c263235d49ae327864d0c9647ac02591a701560404019807b07820e92930c64b0c8616d470085e31c2e486e2ce8ba89c031a3c5d64a7f82b6021411e86c9139e1a3c32786430c7636ac9298ded0bc60c7c6f983772346487c1bf80c714fe496c90d8d53045a380434686871a81486e069814d016a46b490d86f104b635d435e91a70db2364492fc03900d9496e348819b034637046fe9227a44e470253fcdf31bda1a5c349868f0c9e18ec1438ddb05e2097453f8a8b064e25d2929c29b243f193c321831f06f908f64e7868f047a022c14d825504b2487c0f48233082a494a8d0c5a71bf508f68d091b302b61b244e78ac124b6498c92f80d7047a1844930526990521b9a930c6911a2630641208165235746ac156423d939e1b2406b815b0b3638044e7868f0d221b2411e82ad0eae1af49308d0e847b1a3c348825d1bb608b46a98df31a1e3044202823d192249742ee86bd1a821b643ab8075066e0aba933c1bf0d221a3c6878c1124ba059435e80b50eae1bd415786c506fe1cfc1bb926585f646fa931c5a71b8149863788747048a091c0de81651bb602d411680d31aa5497e0ad85a7234149763788747016a059412451e7837e178c12287470e921af436087570e7a46fc17d91e706ed465e31b91970fc9496e8d0815b139e49662d38deca4af01540535253a38e018c0259252a4ab020c0df8abb248b091439e922f90521d22542ca850e7d468636480d72342273c8d9922f0d9146864e786c92342487c6f68d5501a649146bb8405249d492637888270dc949168d089cf243e35542029248a43f1a3c045829b04aa49148e351a1a342018c347921f01160a6c12a8259238e0074929c0d900f54946043804b014d4936031807b24771a5c34a922b809601340cc521fa3662b048d089cf0c86192c2de80630d921a4406b8d0b181a322c91583fd0176487c70651a1939e190c32585bd2366056c364869107f646848e39119158249346bb8ded019e493c6aa8d0b181a281420a923b2455493e01b91ff00e2082c36c80130d7a1e7c1fa524da366273c92686c8a3430fec4e791b30d924684924924d81ae48ba925c7a90da302d436886faa3ff1cec3a186bd0d9a1b643d391fea493273c92286430c9616f48d992430d91491e39f819f23ad4916043868f0536095413a8230a487035c3488ac11b8635546858c0d02ca490605a86f10dea1af436286d90f4647fe8ff8070a3430fec4e786430c9616f48d986c90d22468491789371a163034208922b0536370c7068165247f0e5405a83f50dea48f640e87a2a4770a6c321863b0d1a34ec704832f066e2ea41b99206a45746cc1bc837d06fe0bec15787570d7a1bc439d80b5041a48aa91cc27504a948de1ca9235957648ce1fa92318e861f843d3522f8c86192c2de922d81061a443478d371a16303412082ad0eae1af4378873b016a2aec915c1651b81468606b86c89c4306e412c4abb837e082a364c9cf02b637bc8d08abb01961b24031922b1c0a06fc916804b00f60fec2d3820b0e861b343d383f5072a4504710522d81aa355a914c18d035d1b264e78def02b646849158e05037e36bc55d80b10d22193c3218e1d063e0c041be91eb0412031c6e2874101d61b24387813d097e151c2618e26a43b090460652038732130c1fc4abba342021c4e78def02b648a49158e05245a031c55d920324392aee0df92232366371439f86c50dea) (q (ReplayFast.packedGroup 6 0x2a2e165868f15160ae45694a8b85962a2c947837895172b943478a8b1b962d941b18d4296cb2b945458dcb16ca0ae459a82b30c9e190c5d7821906352ebe3478621240e37625b2c68f15a52cd63478b3506be0d9c6264b358d1e2ec41b18b6496671acc6a14a8ba366022457286910c9e190c347831d16660ae456a8a8b06ce05ec6da8e2d01e236740a5897496671a3c624864f0c860c74572868f16660d8c1af8bb09667193c321831d0d1e36d45d68e2d0d2e18ec32786430d1e0c04192832d1bea087411282f116652b9634b863b0c9e190c347913915320ae41598bc706f22b948d9831d169e0d946da8e2d06020c946fa8aef043a0bc2572cdcb15ca3722596c2fb0f67207439f91be85970b2c3d94b1f86ca2d3a58bc21d06352b9689c86970c76193c321868f06ca2d3c18d821d044a0bc43468aef0666304a3d9c68f18210d2e55d83038b32187a165c64f0c861a3c181928f059646cc4a1831f0432472c1a542cb84b60c0c88c8dc3059609743b8d1cb1b890b2e12d83032232370c94782cb1b7e1dc41be8379062237048df87430fc21ecc1c6825b22322b046e191b5251e08f46e2825f1ae2021c02a80db01560324224846d242a37423b8d28f0c9e190c347837d063e086410e834b8c4208f2183c2c705c50c0e165834b1b96096c3808b171c150b2e1a582cb0f06208c3b882fb05922b948d989431b6a2cb47168303163e0c1a596c2fb128646cc6da8af5860238b2380c0890d1e2cb2183d1b305f6250c6da808904b618ec321868f1bea0c1c57a8de5043e0714110821d1aba095c3468e1f2532053470580d304be01b46bf86db252e20a46ce870101ce4a6c192832918952bd68c9864f0d2e18ec0ec82f105f6250c044825b0c861a3c01680f104ae367470582e104ba2bd470f832d044a2cce3468b32963f0bec4a1808904b61a5c3478e2d06020e446fa82b7043a47ac12a8de51afe09847054ae585f60d2c6e58943a51e0df21a5c25b0d1e2c7c1a582fb06ce251c4a18ae51b86095c01681cd1b820c140a08da695cb1a3c4a3825b23662b94596c257005a464a572cdad05fe38221a5cb1f06ba096c34b86910c9e190c347834b06c62b9404491b3063a2d941c882b702f609540788dad1c1249c46c94ae584b61a3c6e18b2d01160b321a5cb1f06ba096c3478947069646cc6e18b2d059b06e412b42cb859a0d7458f834d05960b241638b2d2366022434b863b0d22193c321868f063a2b9417980f102f52cb612d86910d1e370c045825704aa00c40e680c70522111c6e08dc51ba2082404287430fc21be406b80b506d2350a58fc35d163e351459a8363165a096c31d864f0c861a3c6e48d8d25220874115831b0d1a2ebc19a8998a5231a5c34783911891363634b863b0c9e190c3478d8d07222bd45b281fb063630f410c822118861a346eb920b8b82312a6c6c64f0c86087418d920a965b096c34b863b0c9e192c32186930d1e36fc12e82611b8a35c4178929106360864112868d1bae16446c68b27165a17045994d8d9b92096c6c652919b921a3c5728d8d85c2363259ac35d0d1e2ec49488dbf04ba371434b863b0c9e192c32186930d1e0c6c1788225166a16440ef8d2ea5230d7434b864f0c861a3c18d8dc9043a37141c883811899351658f868f06ce0d7c6268d4506ba1a5c1c88dc9043a0bf46e04d458c76193c32586930d1e36fc8b08b3503be34bc2c885d91b920ca46a24b1f963e0d9c3478d42963f0d7458bd1b304b6193c321831d24150d2e32786430d1e0c745d842cd8d2e18ec327868f06920d2c16682c9058e2c5c59a82f305e249ac6e5928f163e4a4c6a74b1f84b608a46e2825f251a35c258bc25b252a4a7c9488d4f162e35c4130825f1b7e08a46e24b17810e03649288061251e1a5c31d86910c9e1a3c1bc80c923964a340d5823d05e62c7c2378b170a4a374a6c6d28d1b194a7e12d8dcb1aba4a746bf80d90312494294ec26104be37941148e1ea52b1a4494a8dcb011246cc6da817b23d603c46bf8d9d019a052494c806d0db21b6c41388290e761c048df8df5253635fc130825f1bca087470f529b81121a4494b8d9d022205f40bb529781121a4494b529981121a4401b80391afe367494bc0f1031605e294ad28f25224a4e1bc838d04b6371412f8d710d2e18ec327868f1b924a346c682f3029e2612948c6970c76193c347926b236649ec17991cb1b2e36bc70e814b13094a3e1518295047949ee8d9864f0c861a3c153823d05460df493d831ea51b036c8d3528b9b86178c6e8512ba256353a944c68f250f11bc312527f854e08f4151837d223249f4153823d0546193c32182fb063e0de41bf80d724fd4a163478624a4ff46cc93f528385c2078a93fc2a90eb6207439f8ac10d1e49fc10692818b32188293fc68f1b82189423791ad033e37f293ec2a7047a0a8c347837d24f7086431052798732005293ac0d924a149ae0789192a4cf1a3c3104b99858e2e62930c6f70169496e05a91d30e91494e41387469b6f36dc93a8d76a44f022c14d868f04aa096412d81b923d1486e2d3820ca43302d454291bea403207439f51e7829204da8ccc0d3019e35226dbc26304be3772561c81d0db91b362f18dfa8d9302d4714813c8a5f1a44561423d939e1b2411e852f0d992b0e25f84c30a8e37f2366cdab01ae) (ReplayFast.packedGroup 6 0x37f40dc81c71bd200ec03886d9104e1aec00a816325d94c06202839901aa0204347819d016a1bd440e87a325f34a041fa52eb8d1e09640e392d91bd135e606980cd1af147a6069859f25791ec63d882a1018e02fc27a819f01021a4434791e925d64be297fc7bb08f14be63478dfb01aa06fc95dc303254949e61c282ae8f634be48f492ff09ea067c3d880810d1e4b7c07580d5016a1bc4379882710521b643dd871d0e9205a431280d5018202f420292bb24f2090a97fc7b123d24be43478625010213d406a819f016a1bd440e87a30de620a43a4871d0de2209c3dd86d900c6030405e84052576090c93c816901ca004497ec3f325df12fc0a1527982fa1a54349825b24f2029c056805708bd49e634a869308ca360c0498be90a4a11da8f4c19f25dd1ec60b2816723d21ec497e82a324f2392297ecdbb010249e4724837d05f6472c71392131c714bc690380948f630204348868f25e202342368443088e11241c987b0a5f311b494252f1a5e213d48f4816501024b7c72382a306fa0bec8e58e25242638d28f4c16702ca47a493c8e4905460df41888dfd05460df417d837901aa4bb604092ed2432384a976c0810d1e022c12a92270572389a93cc0810d1e0d0c709808b053a4bcc12c8e550372071c6f4803b01aa02d437988290d7e49e28f4c16509ea4bc48f480810d221a3c97692f8a5f711b431252f99c8e0a8c06a837d05f60c4490c8dfaa5ef0a8c31251e980c61a5434886930d1e47a4046846d08864bcc2238e0b07360a8c23492f581b603228f4c0810d1e3844723808b0536276c12a837901aa09646fd825b037247a415c8e24a5e7022c347829d04b200c4348846d088d4bc61a1816525df13d404086910d1e4ba4976c08d08da4bae221844708920e4c97552e98d1e3844045829d01aa4ba2975c0810f63035420287b0a5d3096420281c71bce4b6605a803b25b14b9e72e84c31b794b96326864309a21a447058dad1c26386426186ad19b54b8e1a18170a5c31bec05a52c186861a3c96052df9b7613d46dc52dd903a1b0a962c447258a0e6c7214a9995821a4496e8c0302e203ac54c52dda5220d0c6d68e130d5a130c29a52db816a4b66378882725af1b6403852d58892110a969c44908ed4b460a48138a59f00d403852cd898636e2965c17725163762964c5e3084d4b1e05a92c58de2209c36c803d080201c2961cac30f7d4b062f186a918294afe1a18011002605c420f8248a57b101c92052bb800a01c295ccac11b864ade0df92a4a56b169c55d52a5a386082a415d2a50169204e41588130c6d2b5604a8ad50e852e7e3488b9f06be0d946014c358d222d7c61a836717814ace1a1836aa5632b0c3ad52af897e15242a052ad807601b2955c5990c514aa670c91391bd54a9e72382ff1c6925e690887e10e860824007800512f14846370871124212a16542820c973f1a445cf8363168d4a9637b92a390121e3a950ce1f060a36ba94fc29506f94a6e075819b01060d0c1828169189a482438f51d3802a02d48e986bea52f1f843a7529581de4a4a948d2911bb144e60e39138a527018c2648142a5230d0c70c527d833e1b4290ac19d01024852938c81d0f351ea63c987a8a493021c347826f04a9491614b8624a42b0dac0b4879124171f843915207a49202d28eac343236302d48ea8168a25f02d423e912f0de1456604589daa2731a3c045826b04ad38863578d329baf192c32185b89b1b03346c64d978292366a6c6c09500de351656186e8989b03ac09b4c438912148c27c4c3d852a0de2609c08304852f1e34b86930d1e0a3c1468bb1852209624edc68f13b51e064158780975f20243a64b658f861e4c3774b35848a2c7e04a8ae58e9e2b563f086ec94a3021c06e827924ad1b4636887c293b7073414c825892d325a4083810b14a125a64ed810d12d12a863f086ca953336ec3568dbc93e702d48d8806e8fab20ac3ea49478df202d2463cdcb236636d23e3cda724d6362a360cdb3236637221b0c82b0f8d0b2e16382e4840f0b1c1a4417785962a2c3608207118e0d8470f869102f605dc8f580f102fa35fc6ce807f019e00fc04a894593e61b9a1b0d1b30d2e25141b0864f0c860c724a2c64f0c860c741bf868f128d081e360868f1b96081c4a2837f128f2cd458f9138928b1b046e5820715161a5c1b0c39106c11d1e3a3915905510d863478360840f081c360864f0c86085418d4943837e094692291be840f1b0454582cb04a2081c6e042519b96231c34b868f04a2250c10c894515322b541b18391154125166e28dcb0d2e18ec32186930d1e0a1c11081f71b920e443468dd7070230f49058c42928737146e586970d1e37241c8838106c32cd45e3420795161b0434b820707220d82463c6970d261a3c0458087051621ba1b0ca8b1b8a1b046e5868f06c22f1c1c08dc886c31b046e08a8b1b8a372c16580d7166a0bec34788c706c60d844a389430e861f8437c89450169250e3478942918f1a3c46382a90eb6207439f8943a37e08247108dc28d834a3c1bc8a8b0596250c6e2927d1b8249fc8e38087047a4a3c347837f236a036c1be80c905f611b46e8808501ae1b041548dc30eb6096440e81b90e7e08224a1d28f0d2e193c32186930d1e02248d9894324d6464c016831f04b247ac93e828b12ea36bc6cb814b1c39)))) (q (q (ReplayFast.packedGroup 6 0x4cd49998d7302c611bc2d0815d0d1e4cde2f18c10a667058c2358d7326664cd68e58e46a66702040b18165016a37de37a881d0f461bc441387bb1bed05760b1846f1ae605749999159139e382a999c16308de05742028d730b4211ac06380c102aa192c321868f0b7a490c12a825b0e5e0594998d32118191cbe040872f23563892921c0671c0a37b42d3924282bb35cc0ae9159266105766b9816308de1684235864b0c8616f40ae932f17c64ccc6b991cb1afd2f8e34a8693011e11342328be2a65f46846064be38d1e2f8c5f4861117c105766b98163010205940af932f265a0574999d2492663472c705415d9ae6058c23785a108d605746bb532f9ae6058c23785a108d60574708532d806e0e6422680970dd21b9c40e88290f461ef46ed532b860a178c5a7532780ca0a4c06453179c3249246c44d7381aa1a440b18d7308d6023434784470726110c224819d010202d437886f5104e20743dd87a31bb54c462058476a59f0234348868f088e0e6c01284430d260a4c06480dd22754afe347932aa33f0a4c942436d833a02041b64d739ae6467c1a186a918314abe0038070a473468495b519f82c61a3c8cf92391cb611bc995519f9ae602040ce80b50dea207439f81630d1e467c72d8dfb08de0d2a91ccd730102067405a86f5103a1e8c37988290e921c7437888270f761b641a181630d221a3c95f84051bb60fcc224841d089a12fc96788b7048e151c12d80bd08de02ac6c4519f9ae602040ce80b50dea20743d186f310521d2438e86f1104e1eec1a18163257e1a442028ddb07e6107425f82490a8e06fc2378e029bb71a4420283f3255e11da6b9c19d02c602046b9869108d6023434784470726492c6ed4d73833a058c04080b50de21bd4413881d0f761e8c6b98e51a2b238446fbc6910732101423e92af07e5376e3488dda9ae748e40b19327011602040ce80b50dea207439f87a30d1e1cbc6fd91a1041608340dc801305f60c1412c83f91b72030c728472f810202d437a881d0f461a441cc8d730e5e031c6edc547097e4c5a397c08b0de620a435f86f1104e1cbc36c80810d1e095412c825b003a00b40dc81c71bb600ec00a81e300e203a416d84011b22467c6fb4d738732022c05a86f5103a1e8c348868f0b4e0fe425f8547018e09640dc92a482bb022c34782912272492412a825904b606e404080b50de620a435f86f1104e1b946b9803b264a37ec6ba839902b935ce37988290d7e1bc441386e50102379c9888d7282bb057404a53278102067405a86f5103a1e8c7088ded0b4e4c0291cc163264e396c70c819d010202d437886f5104e207436c87a31bd70e64202808b0d221a3c1f98071097e00dc01d85471b1237ac063923893b71bd440e873f1c32022c4ed8e030d1e4aa414881bb04b20824011802d05f60c140a08dbca6570a843125329860a25e2993c19d010202d437a881d0f461a442378547097e4ba41cc9317880a0fca981c46f248b1a3c922436d81d60c14364416382c60db49819323262e3922992c5a725494c8e06a8081033a0d0c72e840524824c863478c19263f18446085315888a4c4e2248478a607058c1b68e5d260602340408e1313b637f42d380d5262a39240ce930aa607058c1b68e5d1caa4c0c06980cd1c4e36148e58e4924924c4a98ecdfd1cba4c6e32586430d1e4c662de85a7181549261489248a6070db472a93031c92058c98bd1cb04794c56347808b13b60a6c88c8dfd04b20df41bc825b03720bec1bf82090e76209c3ab82a92396389a981c16306da3974981915926274b04709530382c60db472e8081033a02d437988290e9237f49818e130bc60d0c0df8248a6070db4040819d016a4c4c71380b50de2209c981531381161bcc41486bf0de2209c372836d01021a3c148924904aa09646c2825b03724c4601b9307012a106c0aec15d00290db606a931106d94b4e202808d0d221a3c96953118102067c987c0b50de2209c3dd86f5103a1e8c986c08d0d221a3c202847d08f2148c22483f307261112969d2ed07ee0e4c29192d308894c2e20292409c9f035405a46f98736037423445a585fa39022d0c15b1c9d0d068ac8e190d5a30648ac8081033e02d437c87e110163864356868f0682185c2d085a50c6e205c40787ff0bd2350a983c037013149e62d392409ca312fc0a3478f844a16ca1b6c16309ea0db43c78e111ca24a3c7234e5189ea4c1a3d8ce5b0d5a0d0c32586430b7a4684607478f8102067c06a80b50de2209c3ab829b0522391c93c8e2486db13d406a81631cb6067c04087b11ca2384405a86f50dee2074404873f0f1e0db49838e472396273a983ce5b06861ab460c436d9bf60db472388bfa4ca0df21b6c19f06861ab446088bf06da032407183851c493946347808b13b609646fd81b923424a923d8c47102c71a4434787b102c6023423684470736394401e8401260d4c26561874aa60f020406a928505463924982c19d25b54af606992bc82c71ec4040868f01aa058c06382a105460a746fe8e491c2606fc0ce92baa6071d5c93c41638d1e058c312530187324bb620283f482c71ec472a80d50d1e03041cc8405260239241be82fb02c6384c97691dd062237f497cd1bf250247fa976c4050f6239541cc868f25f20354040924a82c70df417d837901aa020434789db04b2) (q (ReplayFast.packedGroup 6 0x2d437988290e3a1bc441386d902ba05546b980710b4e000c2d0929102e11cbe1a0868f018e03040aa84050a6a2ff412a825904b600c404080b50de21bd4413881d0db21eec3d18e4b08e21cbc6f58e5a9c971014348868f26292ff6321864b0b7a490c70c4535818e10141a0868f08de14d40cf934f1bfa389c1bc837d06fe0bec5fe92f91c252ff606380c10d1e096412a81b904b6478a29ac535018e2f4c1be82fb08da020405a86f5103a1cfc4ed91bf1bf5276e04080b50dea20743d189da8a6b2f4c1a080810d1e031c060840506f20dfc29a825504b602d437a881d0e7e46b4063837d05f603049108dee8a97152c23e4bd388da031c040868f269602d229ac68f1bda4a046b943f18d220d0c3568c0286830fc4149806502ba020434883410a6a06748e580e3269e0324043808d115e35fc7238159265914d68e5834107e245640ae80810d2210145fe8bd3016a1bcc41487ad0a6a382c2d08e491532150c9678e468a6b1bd440e87a30de620a438e83f122b2057404086911c96151c2a184bf259e0fcc29a801125c5392e9918e1297fb0d041f8915902ba0204348868f17fa02d437988290f5a392c70585a11532391c04692c49c970d041f8829322b201940ae81550d22038c06488af12421ab49484bfd86822f4e8cf83f08683472c1a04a9987324b2252fc3f300220e6409e8db893b71a3c9754341a69a0fc48ac815d01021a443478405068206749a78e0b0b4211ac72383990bc62a645fe87af02b220749968a5f0dba35fc0c68d9d1c5a00e40a7806e86834d340ae8081016a0d0437988290f5a276c72485a108d6391c1cc8a9893b70fc404080b50de620a438e86f1104e1b641a0840502ba4d1c8ac8e1308d614d637a881d0f461bc441387bb1ca10d069a683f101020d042d0930b0b3608947254341810202d437988290e3a1484238840501820574348868f06820d0c60192c717a605b40b886ad1ca605f407280e907363694222805b079a049a1a0c6f710121f7c20c83f102ba276c29a84c106814d36237934d269f06740cf8e48a69b020405a846d07e20a4c347934ba5021bee37a881d0f461bcc414871d26024bb437d8e4687e3472c1f84a85950a02d26edc5a11bea1a4432586430b7a169c685479f86861aac60143f19bb637d41f886912696151c2a19245097e1524202879f24f14d2e0ae808108de11ac2d08e470b4e0e649808a990f424c8641487ac9bb70fc46ed9320a68b022c14880c8a6431a442a384bf248a02040ce80b50dea20743d19278a5df02342215279880a4c826edc19d07e20574040846f08d602d437886f30dea209c414881d0f761eb43d192791bf6380c1cc93451bb549e6202864308de192c2de80c50102067405a86f5103a1e8c37988290e3a05743489279068605c45fd80e5002203ac2d383f325de36f293cc081033a02d493c89daa693038c064534786864d060b8800300e135ce05a86f1104e1b6403880052549343607181b095334b242108e0b089a49246bf45338a9614ca29ac6ad0a690fc60ae80810d22192c32184051ae649142de83f11c9237d42d0819f0b4e02d468686f10dea209c40e87bb0f4611f4293932087e335cc922840502ba02040aa86910d1e067405a86f30dea1bdc414881d10121c743d187df264212fc07183f1011a111c012802f01920a440a18a9887e31bd440e87a30de620a43d686430c9616f40ae808107e24bb49a091a10b4e10849a2d2c9089a4d0e6f692491ae94d0637a881d0f460574321864b0b7a0fc497686f310521eb420280810d22396c70189db0842167c1a1844b1cbe2f4c2078e5287e31a441cc83f11caa396c992c6ad1a194c861f983f707260e6499c91a11cb535ce202815d01021a4432586431ae639246fa819f264216842de85a7016a343437886f5104e20743dd87a308fa149c1fb5321818e0204347846d1c8e492c975d281260148b66bf92491c1535ce2028081033a35cc23880b5264212fc9168081033a02d437b88090fbe1bcc414871d018e03040ae81550d1e2a6497392eb04b2130c0dc93251b554c8637a881d0f461bcc414871d0de2209c3dd819d017a0304202815d01021a4434783f307260044222816b089205f423b92e98a9206c26b9c19d010235cc05a522d818a38a632786430636051a6b9c46d018e1a3c37986f51052207438e87a30df64a0497646fb833a05740408011073205c41a192e882bb03540ae443d816a38a409c4163816a1bc437a8827103a1b643d192af07e50576348816302ba150c2a48547097e35cc0408405087a4afc2d0847d0f7e1f0c40e87930f461bec1fb80b502ca4c8221ec4050d22058c0ae85430a92151c25f8d7301024cfc2d0922d02ca02d46fb843ca45b4c84916533f880a4a14151829d1c1637d40df933f07e60e4c1cc93391c8d4cfe34787a70fc21d0c181820aa67b0c441be533b8b3248b299cc6910d1e4cce0468446a45b1e7c1fb443d8d221a3c37886f5104e20743dd87a308ee0fcc1fb8449072610f48d0479f8f3e209c3dd847c82bb35cc0b1846f0b4211ac040868f080a0574999922d139e391c2f18c111a86059405a86f1104e1eec99ac6b108f948b60b1846f266635cc2d0815d08d602040aa864b0c861a3c2de922d0bc637dc05a8165182148b671291a124594cce6b9816308d6) (ReplayFast.packedGroup 6 0x4a1414e85331bf636e46d08305029225e24f9c0c30d2246e45e9493da3d635e2299c399010a1a44044817b01e203948d980b50de21bcc37a88271052207436c86bf0e1a1cfc299893d0a5f36ac6c8852f25a124f6348808902f603c407291b3037e005401c8d8b060a46fa299c691011205ec07891b30a651e3e22180c31ba24afc20f80c31b8a1a448dc80c31b824a1414e8dc3037e0214069868f17a64aea221c0c701821a44221817b01e246cc061846f17a6499c2cc878e8df30354299cd931b5a052492f4443818611bc5e980d5018e2e7c6e8441f818605dc348868f083e110c6e588c70b4202240bd9299005e03c46ce81490a66020c2f18e47088e11ac06a8e49080a068c4f94533888630d41488e0a8887107c34a86910d261a3c299893d22b20a4c72891e7011a110c22386f9264d297e8f58d768def030c5e98691011205ec07880e52366386468780830e1e202437b8d8f016924f629986912372190c20f864b0b7a14cc06186910d1e2f4c52f808d088e00bc1c9839b232637346ec8dd324c6100435683f5127a1e8c40e86f51c9d363e06691dc94bf107c0618bd30a6605dc348864f0c86035452f8089236605ec728832301ca03c414887df1b76020c05a86f5103a1e8c38692791a1e130c6c74a5f81aa030c6ec8dc11ba2169c52f4e518d2239428f3c0c32595467e04186c88fbf190c32585bd1c26392c3ef4d0f9b7a36948f38e028f1f101406a80c70182297c6848db91b42020c01c814913e514ce321841f0a6646cc68580c50d2203040bd802d0c96031c3c78d0e9a17031c34780c10d2205ec016825901e203948d980c302ee342c235919f244306846de8db923db178c6d6519f81aa14d60618177233e392c04180b50dea207438685350b4e36f46d291e7860a479a8cfc0d5018e030452f8dfb1a1236e48cf8da09a1746cc32786430646031c34780c10d2205ec016825901e20394017840501aa030c5e98471088a11246dd8d0b25ca020c8f1c0b50de2209c97f51dda3d636226ddc0c317a6384c6fe8dbb1b46467e04183050292476a685c0d51a16392c041930e9c97496470c4d0b8c86192c2de80d50fbe020c68547df9c3237b46d686ad060a2eaa299c0d5018605dc6ec8e4b22b22b04945846b17a6374c05a86ad0de21bd437b8827103a20243dd87a30fbe4c342994e4b8186376420280d502ee1a4432586430b7a37042d3919f251611ac6e98e4b2649467e0619249249e35c2725c0c31bb237042d386430c9616f406a8bd308e2374c356893d1a1702d437886f5104e20743dd87a325a5107e0618691052e035420f8dcb011205ec01093490186231c6e58691011205ec0788d9d02924a64236846f1c8e39241cc8e4a883f1a3c14b8625018611bc5e9846d0182107c06a82970d22190c3268d0b1a12374472a8083236605ec6dc84d101ca130c66d8bf306ce1b22729c4c325a1343e3278643063a086a685c0c308de2f4c06a8d0a883f035414b80c30d22343c6e5808902f600849a480c3118e372c348808902f603c46ce8149253205dc236846f1c8e107c7244e51811205ec01093489a1f1a3c14b80d50c4a030c2378bd308da03046878083052e02d437a881d0e1a030c3488b9f1ba239548d9817b1b72039407884c325a2368220fc41f1c971014261806f1bef0fcc6f5d1d10db130d606186910d1e372c70580891869343e92280d5052e030c060846d08de34245e98d0b852e2e7a684c0c30d221a3c6e88e11186b48940bd4bd3834206946dd91b31ba52e7e347928114bf021492593008187035406149db9bea1684348864b0c861a3c2de85a71a111bee0be81ae8d9b2e7c61a45358d9a380a1a0c25b05510c0e1a18305168d0b3612d82cc82bb1a443568d1281870d040ae864b0c86030c18189cf23da16f45fe4303818614d4202815d0d220c0c0ce934f0b42151c2a18bfd097e152499d430381860c0c8ac815d0a6a101404086910d1e02d437886f3104e20a43dd87ad0df616847058a99123e11e496a8e468df7030c1819159010202d437988290e3a1bc441387bb0db2057429a84050df60d0c52f46fb8d223864689847d0d5a15242a18e128607030c29a815d0102192c32185bd0606342c05a43038c86192c2de84050d221bc437a8827103a1b643d1873f24f212fc2a38bfd25ce018c25f8e0325ce01c4002820905f6051a061c5350d1e4bdc29a92bf0d22030c0ce934f0a8e12fc99f40c38a6a1014040868f060602d437886f30dea209c414881d0db21c743d1873f14be0d0c6fa8d73237e01c403a859905f6001c31483f3018612fc09a81471b690c0e29a840501021a3c05a830325e60a7495586fa860702043478ded060635ca29ac34102ba1a44347853522b2276c4e78bd3033a4d3c2d08e0b08d6391c2f18d0e97a7057420280810d2202d437888270f764cd46894a5f82ba02049a049db8a6a031c23789db269e4cf48ee49db88da11bc29a80c717a60df417d8311080a0d0404080b50dea20743d1870d14be1cbc4ed8e39242636ea4edc9db25991cbe71384c31b5d14d60ae864b0c8614d42de872f1a1706742d08bfd8d221a3c6898d0f0c22342a397c3410a6a08f429a872f0476020405a86430c9616f42028deb17fa37f46fa8e0308d60d0c6fb932e9bd708ec0ae8bfd1bea0fc47014bfd8102))) (q (ReplayFast.packedGroup 6 0x13441a1873b25be1b046fd8e55060a130c5a2473b8d222d1c5f989a5026a1c166d582fd1b651b0634a86930d1e4b7c27a8dfd060a2d3c20e8b41088f119439d845e8607193c321832301861a446a98d4d1aba44ac181441f8c9e190c1918e0b1c2237b46d683051b5a1a44321864d2606134470984c309ea2e2a1f8c447083e4b2c36083f088eb0adc06443f188ea1a441f88e471bb613d48de8e4887e3190c32585bd06860fc46fd8e5b0b4e30321f8c691237a0d0c34783f10bc63054356931c87e3190c32585bd1cba13d411783f08d83107c22384750e0a02f4031864f0c96190c2de86c10a76450c0db817d06fe0c6c0a080e50f5a391c6fd8e5b02ba0d0c2d38b4c8f5b190c32585bd0d1e1eb46fa85a10f63169c2f18d368f5b1a3c1a19215266e16962d28e028f3f0c6c0a046c1845e1b0472387b11ca91b063608e491cba0d0c2f1931c8d83190c32585bd09ea0fc44ed85e30b410fc6348834307e22fec701859f1cbd11d6061864b0c861a3c6a98d5d1ac235a41a185e32631107e92282970186192c321868f08ea107c6a7447588de038c223806301861a5c31d864f0c861b0423a8e491bfa358c1a187050ee20dfc18d8e3902820bf407280ef131a48546d182f3020e2b72360c0e3018635847238dfb0e0a1dc4360815d0f1f1ecc3c64771836e452426c924c8d830dfc0ae92b288eb038c14b84471582192c321868f09ea1b0441486f30f421cf43ee80b508ea1c1425f85310a92450c926841506951c160318e2888eb13d403180c30d22354c6ae83430732300c23a8531097e49940a344758a4e11d2360c4f50f5a1c143608399084211342258d7f1c861cee02591408e0b13d406186910f3e357223ac47507e51b0627a86910f3d111e2238ded1c16193c32586430b7a392c18d8e0905fa2ea2223c2970186355432586430d1e107e117834b8b7218820aecdfb05fa38d2061c15d2396111c0ae86c124f6030c0ae841f139e1b04044829f00ca47041bc837d034e03242378311069636bc0d18e268d830574061829f06fa0c448ac834b240a1cbc8f340c3883e030c223c15d047a057434782a325f5030e061841f02ba111c11e452f90121c12223c15d23660a8c90f40c3883e0d2c058815d01861a3c6e08dc5088e022c88c829b04b2096c1bc837d037247c2223c0c31ba2057434791e71b860a8c1be82fb237e1d0c31087e10b321e9c980434b82ba111c1a5841f0e76273a1a5c447083e05741a5823c888f0574223852f239624f2223c15d088e0a7c3488771011205ec93580e50d8202d404180851a111b060ae829f06fa0bec37886f5104e207436c870d0d8204dc0a68d968d83057414f837d0622030c3e391e50d811dc60ae8447053e0df418882fb22b2030c5608dc91b4e107c9098dc4888f05743278643088e14bc8d9893d063e4a7a297c0d302ba030c3b8444782ba111c94791b3243e0572223c41f018637146e080c31ba202140ae80b5244e1bd48f38dc3103a0a8c39f88be883f472c0aec0c30d221a3c20f815d1b96231c044817b127a00bc2978e47088e1114063846b089230d4724808303461f7c05a472f88de4afa297c085018605744638dcb0d2202240bd80f11b3a05248e0817d083e24f494c925f0db620a437391eb1afe113404b4443904e1bc404280b482bb107c06184430a5e01948ac873b0e5e1a3c348808d0f1e05740bd893d005e111422487df016a020c03f8a5e8fbf1bc441387bb080a11e20aec0c30d2237146d38ac101a602d437886f5104e20743dd87a302ba4ce41c9839b1b9a10041f984bf0986151c6e9478f818646cc6e28ac101a602d437886f5104e20743dd87a302ba4ce401783930736373420092fc82bb030c6ec8dc501a611ac6e9930d02b91cee23692be8a5f110c061852f0e5f2f4c23589f28a5f107c221834b0d1e1a44046852f02f600bc68584468a5f0d2c0618dd91b8a370493180d3257214bc99c839b1b9a100437ccd7323fe14d6005820a8a5f030c6ec92630f1e37021a5c68f018611b49799339005e0e6c8c98dcd1b8a37046e1803d0802034c03886d9104e1cec1a544438886107c06181770a5e45648f391b3127a48848f38691011205ec07891b30a6a1be47088db91b42020c01c814923ed1be604280b50de2209c36c80c302ee46cc348808902f603c48e0817d0df24cb42f191dc8a6b479c348808902f603c407291b3018605dc29a8085016a1bd440e870d0dee1cbc2f192e725a23692397cd931ca6384a37bd1ed1b7914d67088db91b4239540418149098610f2299ce251c0a178c715452f8886107c5cf852f1a1627ca297c41f08862e7c348808902f603c4072802d236624f429a91b90886107c5cf8089236624f4348817b005a039407885350e5e02d437a881d0e1a14bc221841f173e46cc3978691011205ec072864f0c860c8c49e85330dee1c0412d91aa8e5f193432184d10c9616f40428e5b1b7239548d084c312191bde71292a11b5e1cbc04286c88a672e7c04491b3127a1a440bd802d01ca03c429a85330fbe1bdc04192388a6b1a3c06382590a692e7e321864b0b7a030c6ec8dd11b82169c5cf8c0d06d234f25cfc5a7010a030c6e280d3150a0bf46e4478f81161a3c06382590372082c20291fe8887110c95f84430f1e46cc4f9841f127a1a44044817b01e2) (q (ReplayFast.packedGroup 6 0x2696061872f225524f60618d61139e35a2455c02322b20fc40ce8ac101861a5c31d864f0c961a4c6aa8e05044e087c70b8591072238241438ddd05e20e04937804b251a364c1708af30aee450470643f180460fc449e8223018635849608d6887e3008c06183f1004624f4111834313e6038c06186970c76193c32188ab010e08746ad868d05e228a44d28a5f8d222f04600833315d928a632786970c76087417880c31ab6354404380e30d220ae4993928d08de352c89582e115d927ce149868f0b5a1882455c0c301c61a5434886931a92119422688ab17be2696895846f264d24f601191590186088c6aa47718b42178c8ac8e0b1c3e030c6ae86970d261a3c10f8de5050e0974569471d99fe1acc61746f5843e0a1a2d2c2231ab90fc61118d60870b496c12440238d2e193c32183030046372c6e2831b072237241c085a48487022c89140238606030c34b8081004635747238e1f070a035c1f892770de20e4441387bb04850fc62d08df50c96190c2de8bfd0b4e059460643858d2228a470f86970c9e190c72484f506360e449a780c31aba037c04092770de620a438e83851b6a03ac37d816a870b037c0308771028d090e06f8061035e06dc91d854913e5008e01183030c9e190c4d2824307e20c6c1c285a5979231441b38b6687e3269432786431bde0c6c70e82fd070624f2166c3f106c62e02121c19d01021a3c7158e0301ae02d437986f51052207438e87490e7e090c04585a51c820e048d782cd041127ce03d83fb08f9090e0618d6901be06740408e19252206fc121825b04be3624928928d02fa27cc6d24a358d1e276c1b3931f1819276e5d486111c01273e061868f1aaa0d0c99b49a58d2e0e4249ec6a916d5057604586970d261a3c899825480470c0c0ce80810d1e0574045829d04aa096c0118e2501ae2a4c71a40238d261a5c181868f02ba022c14e825504b2071c14780db0046096c0ce8081019211bc49e89cf09ea38e406b8a928e77175c03d434b8c96190c347834a82bb0c0c34b864f0c861cec7128e1106860c6c1c88e3502ba0e0459e47c780c21f1a49ec9db1c4d1cee181819d01021cec49e8ded1bde035c1a18a3508de297c4d2825b1be62a4e1c091ac94bf37bc6f686970d2a1a4c14584651aea113412f8a92946b276c6fe493d86061cec348893d145311bc8dc49a58096021c06f80610d2a192c32186930d1e02ac22f807b082616e430f493d833a24f44d28343037e276c06f80811c4e035c05a86f310521c743a4824304b64944946817d1b4627ce0748168934b276c709493d8d2e1a54349828b08ca24f41a189a51b0a276e27a89cf8d2e193c321831b07221b324d2c691089a2a4c5ef825f09ea389a49ec6910c9e190c6bb8e1309ea11345ef8ca906ce0c6c5bb47c789b201ea39dc19d0102030c6a98d551aae035c1a181bf016a1bcc414871d0e92090c12d825f04ba35246a8808700aa4a3406d8d4b014e03a40be8168883f362472f844d22b90fc6348868f169e2d1c20e8b4086070c0c20f83f11bb237046e88dcb24921a54327864b0c861a4c2de85a70e760c8c6d3830508ca1f1a20fc3030476107c91691391bca010472380810d1e022c148825903720e6439d8db501d6066c00a86bf1052243637980d101691e7e3e38e010c222ed220fc3f10606193c32586430b7a1cec191879f1bf636e472d91a1060a107a3cfc6930d2a4924232808b05221a3c12a825b04b2190c32585bd037208ec3cf890d127a36ac17f8df2927b1a4c34a8465060a35bc2268be30b4e0d9c65a490d84761a3c3e385a7121a4d0a3e3c6910d1e1f1c5cb490d889a2df43088b808f8f2e9c20e8b7a8f3f02046de9317255203ac3e3473b86061a3c04582910e7609621f8c3030d1e022c148825924921a5432786430d261934232879f08de0fc46e98dcb1ba237046b8873b089a0c8c6d384d1060a130c5ba43f186061e7c23786930d2a4924232868f01160a4412c823b0d22190c32683f11c8e48b4724873b089a13d46da84d10986327a3cfc68f052218921f8c08107e21a3c181808b0522096492493030e761e7c6fd8db91b06395418280eb0fbf130c06886c88f3f4c0c321864f06460204924868f01160a4412c81b904aa096c89c879f01d61f7c27a82b90d991f7e6f48d850f8f0e64020844d01a2026400a92dd0dd11e7e349869508ca1a4496f8d6f089a2f7c654836716ed1cee01680230c9e190c3cf46c1a40e0262181c64b0c861a3c18183f1259606747238df51c1616842f185bd13b6169c0b28c0a87e30fc46e5930317a50fc6981934e86071b04181864f0c860fc4191864b0d1e16f439d8e471bea16846da85a70bc62bd45d3473b8c860c0c32585bd0d824b2c32783f106460d0c39d8dfb1b72396c8d0830516991cee36083032596193c32183f106461cea3d6ca2906ca28d239dc3430e761eb43e392c11c051f1e1828dbd0dee4c6a3d6c6430c9616f43478b4f169a178c701859f045e397a39dc0c30d1e354c6a6932b1ad11b06181864f0c860fc41918e0b1bda36b41828e190c96190c2de8e4b083f1aa45d543038c9e190c1f883230606372c6e08da7060a190c326930309a2374c26186ab17250c0e1f8841f0c9e190c19186910c9a4c0c26883030d82391c6fa8e491b6a130c27a8af517151b0632686432606) (ReplayFast.packedGroup 6 0x29c36c817d104e1c6c0b5472f86d21cbc84490831d9640f47fd85330f451f7e04180870492091c0de825b24ae418a3d1c0eb033a034c1a180830f4605c40b4817d0fbe428406d86cc8fbf1b241b8c52d10560dc23d1c0830e3e1c8440e88090e1a1d3462682470292096c9468fa68e5f0da4299872f1d5a41148208fe301a6020c0df81a1237e25e439f8149103a3e543a5928d04b60912397c0810fbe1cbc85446cd8a9a06c21b4c7a306d21b3484490831d9640f47a780830686034c0ce825f24b6091a3c8c37f118d1b3618286cd1fc50da63c887a306d202040ce88ab2112420c7658ffb1e9e0d0c06980eb006e097c123874b0e921d3c40e88290fc21c343c586ed027a4acc1b880950a5a0dfc0be90a1118f15340d948ab833a02044558ee321523d741a181bf019a0e12455c0810e5e1f7e1a181bf0f6b09243d9c7b30e951cbe0ce90091db21cbc85647a3a132434482890b71dee408c7b68081037e034c0cd825f0f3f496c1224791a07a41147a2904100fe097c4a1478f84921c065d787208d9b0674040830520223a7480480d3068606fc1c2436986d21b340ce85330e0242248418ecb1ff6423c1c080d3029a4acc90887718fc21e42380c19d0e021dc477190111eba053406689788ee306741c0870520123b64397c0d3029a25e2382c19d0f1e4aca380c19d010242b480c834301d646fc0b8920b0e851bd635183908d9b42648688ef720464384069814d0d83066c2d2c30112f116868548381215914ce20f8ffb05fe423a20fc30505fa40621b4d03d20a23ab482290491fc60c14069814d034225e2166c527156d05ee3c987b482ef472c011415d904e1c6a011c0c30d2e193c3218693004605548d982cd07220c740bb83691ac2391c7128e351b724a9c1c08b3d02ba456470882410dea1c120aec64f0c86008c8d9831d059a1a5c1c883691b724a9c7128e471c6a0e0459e81a1018635840aa817701121a446fd91eb238205ec6c1818701ca033c6d0841f23fa38446f3815d045a0a746d48e5a883f46fc12091ee86d3008c0aa864f0c8646cc18e8177059a02240618691010a47ac8e0817b02fa061c016802106d2231c6ae8e1f1afe367406f80cf007e107c8ac8e0b0bc6097c2d0809505421ba4064821b103a11bc2cc87a32406392220fc02323d60da46bf91c1030e367401f8155118e0b3470f8e2d01863574348808902f600b40be80850c9e190c8d9831d0c961a3c6fa8301083e382c3808259178e0a7411685a10b6a276c5da441f819e46fc12f8ad486d3008c8e0818723d602140aa864f0c8646cc18e8177059a1a5c1c88693083e1b3420e853322b20a2c1b481a10b4a087c6db870505fe378c6cd8d7d008a033c360470595122a1c1b18a8e8b4b008c8d982cd0d2e0e448f591c1030e05543278643063a05dc366841d0a660da434a86931c3a0bfc2d243698d2e1a4c8ac828b010a36cc6d78d8b1ade36b41c0803f019e097c5528a9106d21b02299c02302aa193c32191b3063a05dc1668697072247ac34a86930a66169623285a48dcf00545508742883f02148e0818702fa47ac8d980c31aae35348cc8d491a96068401f841f012a1b9c37bc8290de649da20fc0c304b6097c3808d54859b008c8d981550112030c348864f0c860b348ac8a8b043a088c18e8d5d1ac235346aa8d5b1aa206842f182ff23d6038c6b491c102f61c140c380e506fe47f46a54323805e0f9a166c0232366055404480c30d2e18ec348864f0c860c8c8f591c102f6061c016878d059a231c6ae8df51afe36747058229253a38b41798de5178e0c043cf42cd81121a440bd802d0f1a03948e0818701c647ac0aa8177236614cc20f87050a661a5434984650ee20b3471a8db90296368220fc63b236605540bb91eb01121a440bd802d0f1a190c8e081870e5e08bc346864b04521a4c2c8853301ca0dfc15b834b1bae107c37b479f85c229d220fc6950d26119420f46f78a6638d46dc8da102961bda20fc79f083d1e363478bb08ee31a543498465059a38446dc8d830106068409b80d123b11c16348808902f60394010815502ee46cc34a8693052e0324232846f17a616947088db91b06395404187de8b4b169436645338a661c12397c0c30d2a1a443498d531ac235346a58d5b060a052c4ca841d08ca264237bc1a10c96190c2da81370e1e1c34404881d0e821e341b78a351c0646fc70c42cd8d9a1bdc20e82cd060a37b42f18e028b4b1074166453385fe0c146f942cd859a2d621f8c59f2549008e06186970d26008c8ac83f11b96353c6e192cb054214cc6e2821f25120e446e48dbf050e374c1c0825d0d562a92299c3f10046030c1118d4e87e3008c8ac80c30d2e18ec348864f0c861a4c1f88d5d1c8e382c2998e1f044e087c34683911c5a379414382f104ba169427a8e490e5e1dc22d2ca7b158a0ccc54f4533818616921f8c02322b21a5c31d864f0c861a4c1f888ab068624f4113821f0d1a0e4414382f1139e269439785330c76190c346864b0b6627cc1c08bcb15d20cd44d049f3a6623902299c68f0a6630424e7ce251c6a273c6f349a58c9e1a5c31d82f106861a444d289f309ea2a5c52f825d1bc527ce71c8de9139f0e0412e8a90934b389c70e84f514bd24f6455834307e2008c8ac80c30d2e1a446ab893d134a0e446ad83811781))))) (q (q (q (ReplayFast.packedGroup 6 0x2bce032911495df030c6b44aed8186358a574c0c31ac12b760618d5a94f7030c6ab479f818635523cdc0c31aa51d3e0618d508e93030c6a447478186353a39fc0c31ab91c8e0618d668e1b012c380c18d152d1bc6082903c84a30a0435241058096036403080870336422484180831bf22a5c03d817d07f6041412d80ab0892478a082c19b01060414002908f04a2475c0a580eb03361c0c3868111064a3132128c19b23590416041879e816b094408280b521310da63a38244816b42dc0df9051010243445608fc9016a3db4067825f007e05fc59a40b595823f2482883691dee434485b8063028e1bc401c80d301d206fc04080b48de729d41024369810242dc8688063028e035c1b486f1833e132488146c58b3e48da1b4c0630096036c03d81bf082a0fc4882410584a20da43628105208a42248548f5d010206741a181bf04921d3c3f087230f3504160828a7a8dbb053c85643ed833a02040a0d1f524bd02d605a92a50de21bcc41388290db21afc03883ed00290416560808302823e5481e8ead1e8a00e40df80d304be09143a5874f103a1f8436e86ed15420254082873e82832b04031819d06861c040a08083068606fc124874910521bcc0ce80e50f1e2b5406980b495ab3a1c0bf8e748e03020c7a78fa704be03a40bf82470e0205a2362c2510d8a411484490a9037e018c0a0801b01ca03bc4b446c586d209443628a7ba08229ec76c4ac58ada00ca560c0ef13b52ade30286a494f7018c0a080ef1f5e00e40ce808101a602d437888270db229ea54fc7670ea7203c3a946c586d2094454f86c49543034c92f4a9f837e036c041808700c60504016801b01ca03e407789691b9e3ab47ca80d300722a5c0c9873f048a4124179825b04ba0bf40a780ab206e266410286050ac217fa39fc1bf01061d2c40e86c30dba1cfc00a807107da2aea54bc0db010e02a405381af14be18341a8828692d3036c04383430f1e05f405480a7036206bc306851506a21a9432f865d0c7a367c2ff896915dd1b161b482511d9640f41a1819d01b6018c0a080e501de3e9c3628a938072034c041837f035e05f40b4871f1517207436e8a7b880a01c253ac6090d491b16072801b068606740698df901b6020c36281bd20c6297c0be91b094bf036c04380a9014e06c4306828122391b16072801b0686020c04382490f1e1d240be8829014e1d641a0436984a20da48229089215202040ce8343037e09243a787e10e461b147ae879b93b6020407280ef02d205fc7db46c5a15206fc0318721028205f4072878e86d309441b4879b0d8a410251ac3550c1a0a1a362c19d01021b124f9c37f13e51b1636281bb20ce08b485685a121820bf406b8a29855e1d6c40e873f0b3e0832362d0ad05fa1b1410449f389b206da4edc06302811e6e0df808300c6037c0a080e501de1e6c4ed8f451f2a033c12f803f0df709143a4874f10521f843ac86ed055202541bf86fa93b706fc3c7817d22920dfc38282fd1ec605fc7e049cf84be09747a4479b80c6050400d80f901de0394013802d037e1c840be819503261e3c3cd4991834a132482c479b9b9e018c06f807b037e020c82482f305fa46fc39f881d0e96091406f825b04ba02ac81b82050c120f3c22f478f810606741a1878f02d11c8606f914924a20d441c84369a10640f40ce834306d11c3e906874886d3020c0318141005a009c00d80e501f203bc7d383691e9e033c12f803f02fe2c7c123436980c6037c03d8df906d245248a1925101520d4488f436987f6037c0418df902fa064c0b4871f0e422074404879b0e9a09241238013000a06f412d90630156112417982050ae60f3c1dc909e84a30da4128909921a2414485b9023037e03ac0cd80810e1e3db412f82450e96207439f90e1060246fa387d0e1037e0c048df874110121cfc387881d026e1d2c0a582451f92096c94649438b3e4952128c251208a42248549011010206741a180eb037e0c1412487490e9e20a43f0878b0e464acc0b4837f0e1305f48a442518e12250c128904120123d64040819d060a033c4c89067060a067404089a5845a43044cac59f1509264606788ab83762052128c083037e09444558fe284a30c140df808313223d1412f825093230c143dac1bf01060d0c3da4943a10640f47fd8f4f010606741a180eb019e097c12387490e9e20a43f087590e4605a43a1c17d01be0aa438dc37f035d1c2638d874320824024384804b01b2021c856814b1f5e063494691410152459449ec60d08bd1c263d18709104e1d5c2d088c781ae0aba3a1c8c71fc606841828743037e020c06c91bf0e7e20743a5824504b641240a5893c8e8706fc04180d9237e1d0c39f87e1103a1c443a58137048a039c12d893da34e3e52463c1bf010622ae1a182490e96207439f882b8a6646fa3d1c19d060a313238dd03d01ae3fec075908306861c6c0be85330e5f423c1c092148e37036492887df04b61d24414875905521bde1c0908e86d30da4397909921a2414485b8ef7204602040df819b0e3605247e480db0ded1c6e38d819b01a606fc04087a31f92036c8d3825b0f3d1e8e06981bf0102497c36c882724b91c6e0cd81bf0102036c38d81491f921bde8d3825b048a1bdc3a4471b81d6066c06981bf01021e7c06d80d30102021c12d825d251a41dc7e4805524be) (q (ReplayFast.packedGroup 6 0x33c12f824706fe2f8c05d8bfb1ff603bc0a18a8b00b206cc269913c97f700dc0a686f717e70bec1bd4be3806e06bc545c17d012a2a2c3744247806e033c12f80830552208c3ac8757245e091c0ac91a897bf033c12f80df17be06bc0be8be324a609140028945928a02525f1c0cf0eae0ab25efc0cf04be020c1bf82a906d21d64002922f1046091c0ac91ac97a7033c12f81bd14ff29fc12246f18326065435241058de2041405a4bc990f21a925e0c39f073a195a43cc05505061174055425185060942082d08f10f23e9c3da906300aa036c6fd8df914be064c0ca81051d96053c5cf410581ae423c43c8fa70f6a418c06d8af5213e015403d8395008e0fec6fc8dfb14be064c0748083020a3fec18782f3178206dc2a4854d08fa49f48504bc7833e46a25e0c05514be06540c9808306fe0abc352875b05061b0c0dc86f29763036c5cfc6a516fb015414180ab0c0a282243ccdfb1bf22eba37bc06d10f22d3a378c6f11d9602d46fd8df90dee423c01c80d3029e01b4370875d06ee0dfc1574b35833646a237bcbaf1f4d1bc66fd8df90e1a3e9c84786f7032606543da9063134a3fec06b86f0934b012c4ed802d01f20bcc414c6f305061a92379c0db0de602aa3dac25d008a070237bcdfb1bf2012c54b41c1837a0b8412281e30e661d2a05ac023016a0bec37b81c10f6916860bf8b748387033c02082631045070601180b50dee070c82081c11eb2033c85b819d01020bec41491c3004642dc7ac83191db242b42d08037019e383c17d8209037206ec83389a51046096c5be8faf01de01640a1867f06360bb459a8205031e064411b85890d492df6067819d0102053c8fa8aa0934b05f40bf8b9f1f5d20a60679041216e067404087438dba269483346dd819e01040dd826304121cf48f092690eae1d0c04a432186fe45220e1c6f7037e070401180b505f6070c7a2825f0f6609120e1c1bf06420924122834304be3db20e0c6f7004602d417d87b510521bdc01180b516fa410476c90b7033a020470782fb00462ebc7d78bb1038607040dd906700aa297c0be86dd007203a406990b7033a023c55086d90db61b840ae91e109e61d740b4816b041a044c088848517821d443b083070702099c1544bc18b521b3a5d8c0d310291c060698e0f154201b47d780350e012ebe029870096fb1bdc414802316fa02d25d3c249245e1e2a5cfc0ef166a2e5e0a18b8b8cfe0c6a5bec1bf05f62df477b91bf0e7a1b4c91786e1048a096c9468fc91542053c8704b7d85f606fc8df873d0da648bc3708249048a0d0c12d8ead251a3e545508b7b829e41225bbc59f21812dd6074878e90531bdc01180b505f620a43dad0d1208a1ed48544a9384920c863a5920104110c6618c8649064120a64149041216e035c2d08a929533096c22480aa9527067404086bc905b105411948298dee008c05a82fb009603640df91bf0e7a48bc122825b015611248f087570e8a1f0c03d83fb01ae1cbe157837f036e1c862a4847e8def008c05a82fb207a4264841908906861c847a7825f048e1d3495186f716d51c8684c90832112008c05a82fb0e423b2c81e819d068620a4397818d1f4d1cbe81e8343033a1cbc414c0db035e1f7c1bf88278e9a4a8c1b5472fa07a03a406d819d068605f454992148e4340f484c9083068642246fc8023016a0bec390870d02fa3e9c074872e904701fc907481d80fe49b240dc08525791cee031873a903303549884817810a2a62407c07f1b19203628e91649017146c8b3434b818e0d2a404c07f260d2016061912a82d302040b4409980fe026204dc07f01350916041824482d702040b54171810205c204ac07f0129108e042842282db02040b64421810a108204bc07f012d09260418248884f021421342478106091a0b7c08102dd1fce41191828fd3208c3f446c3903a1b0a3f1c81d0fe51de640e87788e6720743994703903a1c0a35dc8270d751eae41388048f2b209c3d540ed8f2a03b23b5c7950ed51d563ca87548e5b1e5439647198f2a1c623e6c7e30f991ee63f187b88e571f8c39547ff901e1ffa3dbc80f0f6d1fae40787ea8d9f20b436747f9905a1fe23c9c79310191fde3c987f68f871e4c3e1479d8f261e723f0c7e110151fd63f087f48efb1f843be47378fc21cda3bdc8090ef51afe41486be8f3320a43cc473190521cc231bc81b0c6d204640c86368dfb205c31b46cf902218da076c6fd01d9005636780148d971b2c00a46c78d8e0052361c6c300291afe35f80148d771aec00a4b6b868606741b54b4f81d646925a3c08b22dd2cf60459170966b01648b14273811609ca21fc08d087d02be04380ae8157021c05545918cb6164217ac65f05e90bde32f82f6888302342204445811a11122fdc68f0bf5086e032821a84b3022c12c424f8116093a129c08b04a509560458254963f022c89042578116095a281c6910a0517fe34785fe8a0b1a4428245078d22141a280c6910a01051e031814680f7018403d40a9810e02a2053c087014d02b604380ac828b018c0a2414380c6050a2c7c65b0b1d165e32d85968b27196c2c945958cb6165225ec65d097917f634785fc8c031a3c30045f98d1e17e2179c65f05e50be632f82f885e3197c178468d8cb21a320bac08902e905e604481788a131a44284478d81161e3257ac0512281) (ReplayFast.packedGroup 6 0x113c04b4d6984be2b926b3c3e50c124512082d03d020a420a6b1c0bb06f1352e01883e296fb19643524a0b898604f23b9c11703d600ca37dc2a30c4d1bb62648146851317fc2b0856f04090a0e1418289020a02d437d80bb01a606fc3b98a0b0dda020c5be4a0b837e282c06986ec8ee7034c0df8773189a1b648f092530412091417d825f15823542626c40500e91dce0df89990db2478461a820905f61dca61ac1bf185f478452fcbf3041126660698aa100da00dc79146fb85060a2408280b51332034c0df80830df6297c5becf63029a3ce456080ef05f64a4c8df92471eed297e0df86fb1b02034c06189cf1e9201646a88ac101de0c5418782fb028646fc36986e100da01d401e83fb1ee62f0426384b90cae16141f2499985060a2408281bf0df63c8c4cc82fb237e1b4c3708a0b1541266608281bf05121bec1418a0b13311bee069808304be00dc37d4a0b9e46053c7b14999816a04143b981b7035e145c0cc86a106b20d5c4ba837504be0a8c7b185fd1362266419289848ee7034c03381bf01060dfc1c58369189a096c12f8f231aa23d8c55089db0db2006c07c8d0f23c20bcc1048447046e0ca42c485830bfe2612265c5190d49111e4ed802d040a08dc2ec85890b0617fc50542838512034c08281bf010602d406d84cb088e036c06980c300ce06fc04187730292053c80c8e33185e41bc02a828114be065461a81b70a92153487886a5033e0a0c43c91a901562df48744c3580aa297c0ca828101b6020c1bf83690d4a096c05586091802343c18a830f02860bcc2638bc9839208123b9c0db01a6030c0418fc11b3e352c0a68fa11f1601541408a5f032a1dcc0db85490a9a3f4c352819f050621e48d480ab1f962df63dd844910311dce0618d9f00aa297c0ca828101b6034c03381bf01060dfc1b486a504b621e40558fcb007a300420582fb00e221dc8df472f958601c2265c0db01862df402a82810e5e1dcc12d928d014e065426586d30dc22a8461a8d9f1791132e02a80db0ee6096c053819502fa02ac9468281099530d60698aa100da00f47e544cb837e082417d8d0901a6019c26586db0dc213cc3ae8c011f1603a401c8111064a0aba600c9db1a1e182422f858b046d132e0618aa11b3e132c7c5477381a606fc600824506fe1d2c56187728e5f01544e780c3037e020c7198baf14be3f040be872e96fb019c11849cf81a609745fd477381b62df40d78193031a06dc28b80c31542367c352472f81d22a8401c86d90db6478492986bb09e6082455d82490ab604440898671068a0c1c24386cf0ec10a2608280b505121cbc06b81bf0ee61bb473a477381be273c027807b07f608b461a825f1ef23d8c6a6874523c21fdc3ab82af06fe0cdc2e6859d0ee63dea6b0c59f2469352e0df825d048e091419587b28e5f035c3974d0b8b3e43ca397c0db051204143978ae91abe2ebc7438c2f1d7a01541408a97032a342c12d80ab1dda052c74e84491abe2ba426582fb237e1d148f087c30eae0abc6b1847a8997276c0a380fb01f2343c26586090cae161422f4d0b837e020c12283690e964804104832b1dd930be0df825d14fd1cbe05a81051a1630d412d804b01b602ac224928d045a0a0403d83fb185e04c46a58d610b9e46fc3a291e10f861d5c3974d638a920dfc0db45cf85f60cac19789db055e343c3ad85730fc6173a6b0c04b01b602ac2249275032a4a34140807b07f638d471989a505f646fc3a28d5b8f8611e26a9c02d028530be0df80831aa6356c074814b206230bc6aec0470b3e0e543738aba9ab7020c7c58d5783360c0490c4d53a1e640640cd83f09a17036c685428981ae0a225d8c39507e927ce063837c870f181c1434289820a02d41c382888ddb097c53f4289837e020c1448e7504be09143a5929724021bb410482fb13e62b0474e819b128d27ce73a8ad517623a1a144c0df051249cc4e7822d186a097c6a88f7901de35340a191e10eae27cc1574d4f8e821dec19c428981be0a244e7804f00f6353c1168d5304be3d8c7bc8d4d23c21d5c157837f036e145c0cc835709ca28346aac333130d354e0df8083048a0da43a5837f240247144ba4d519ec6342479c4d4f81be06fc04181af06fe08b41b4825f1ef20abc3ad92011a9b167c55d4975836e25d428b81990d42327c2fe49cf837e273c53f4c4d8106091c1b4825f1e912ec601f8094851306fc12d8a7e850b0a243508284870f04141c381bf0106036c223d28d031a096c38d8368870f041406d84471d0e3bb43da8ebd00aa0e1c12d80a7032a0a046af8ae917610e1e0df8083070e0da2140c05501b60a040c980a6888f313402580db04b602ac93a81951a162df42234d4b845a012c93a81950326020c72c8e572062269417d8315061e46fc17986d30de600b40e48143099a443c0cf89469a93167c1fb4d0f805a03e417982049a17012c416807a9a130c0467fd1bf158e2d3a654c2a30191327e1518374989b041461ac1bf14fd30be57a902a982b47e45a74c0b86fe0dd2601cac300e9300604182a906d21d6c0028bfd958601b25fdc1bd00760914984806c97c7181c1454bdf808206f4572c09515ca09125e9c25b02fa49d2123c08304ba06f41b44105816a04147a780cf04be091c7d3817f007e2512545c14f211d091e7a7908f17be3b2c01b8bd320c6))) (q (ReplayFast.packedGroup 6 0x2b040778f5d05f64a4c06691bf248e435a0abd08902ae0a241f84157a11242a41448f5d2112133404090c901be01ec1fd86dd20221bcc01389db02860bec25f91bf0e8a1b4c3d4894707ee055c2cf822d21b11bce844806101021bcc0cf815721ae08b422390d921b6167c3a1cabb0e1b18543c987448de706fc4a392a5252e167c12290d904c208b483546dd8102355a144c0d9009601ec85481bf0102388c7128baf1f6e03a457a841521aa357486c41c3820a411484490c9016a070c1448ee28d8b03bc0a24289a1523424808828901aa06fc04086c51eba00dc03686d90db64784929926909e646fc12282fb04c22b048358fb701d205fc35d8113012e0e4c25184490752435402e83e08d8b018c0df808701b61b1436e90d7088e169c86d46dd8102067c8e691a9245e1b64122806d04b600e49468fb68d8b495455d825b0da64a34370925f1f6d160e8f08aba851303541fd8d092022018c0df808100ea1b6436d91e124d213cc8df8abb05f62b047db80e900721aec1c982891eba05fc5ef8113012e41ac25184490752435402e83e70b3e162c86c42898102021c06d85a72352436c0cf844721ad070e082828903860fc60688f5c861f09840e041c3820a42a48649089208a342480880df016a06fc7118e2500961c3454b81c300f63edc0be8193032a0bec18783fb01d20bcc8df873d0e8a13cc91787a905060914835825b045a1bcc86c802d0d890a2608290a9219242248228d092022037c0df808105123d74266807b07e20fec0cf90d702ae08b486c86ed05f646fc39e87450da649a4279922f0f5209240ac81610b063edc07786c5828612fc6a44583807e1b2c089809707522bd486a4157a11206fc040906b046601041308bdf082609140ab90d5252e0e5436544cd809a013c7db906b02fe2f7a1f8c08107e20bec90c43f1837e02045608fb702fe2f7c835822d07e24362144c1052152432484490451a12404405a81bf0102388c712804b0e1a2a5c7db817d0326065407481c305f60c5418791bf05e61cf436984f3245e091412d8947033e435c141906b0de600b40e484cd02850a0e022828185c204420e1c04b1c4a388c54b819503261c3406f828300f5041605a81050502383c7089041215a020414481c31db2034c0a6814f20123ebc5d78ac101de3d6417d8315061e050c9498037098e42fc32b819f23d2251c8d490c10da61b64104807103760fec2009067217a01642c184b90b9f2f041f241c381ae037c85690410d8a3d642e7819f033642fc80481c30dba419c11690c114520dfc53e45cf9eb242b482087432012070c36e9067045a430482080811329070e06f82fb0656276c560814700363ebc03d817f007e0fec0e1882320ce096c11687c7218206dc1c585ce8e8702040a58faf15ea49cc85e83fb089e478a362c0df00961b1403d83fb105a08b4860859f0f6a0832380c301169d0a2606b8105050241043a187011eb226640cf8289217d1626105801307e90d0623786fa851342b476c86c120120a2400d9292851342b476c803700da1b6c27992690db247843609009068208240dc800f0376419c14492951f5d0a2676c803702fe044404a82db04b6081411b85db0b12162c14490bd0816270a4ccced9006e01b44bac6d9010246a21a0ced9006e01b4370875d0db613cc85682fb13b62b040728faf02fe0444170834120cd1c06140810520821d0c3804829862a0c3c32b4701a15a3b643609009022a38447078701175e2a5c36c86db0dc23ebc0be8193032a4784279875d01d200e408882db05c2419c1a08209037220a2223c2a3228d0eae2b085fe86830b6c17d832506520d042234115810200d4029805500ae01b47d79067217a1b6c07481bb05c213cc39886bf022a0eac0f34743816a041414090ad2082037c4cc8f59134a1d0c0cf819b217e402403d83fb12ea2b0407782fb02861b7425f9067045a2ddc10689cfa4620fda4bad041215a3d644d280df00f60fec7d7897501d205fc01f822d21821bb417d8b77041a1cf43a291e109e61fdc3ab8111055e0ccc2e649a5806a01340278faf20ce03a40bf826305c2025408887030dd11d0e14089991eb202d40829041010226944e78ac105f61d0a4e7d0ad0102402418091d9169d269606f9041010225d435e837f035e06dc28b81990d420d641ab8289141125d68208f591f5e05fc06f9067050a098c0e186dd12b20dfc17d89749333037c1408e111c1e012c54b807b032606545cf882c8f6b47843ab87450f860ab454c84788d8b383c708870d0096037c85682fb0602402454b807b03260654141c9a510590a060828083037e0a0412f80cf048a1d2c90086c5050641241b4832b237d1b1608281bf0502097c122874b24022b0c067808f01060a0c8248369237e0dfc17d83011fc62b047ca8999007e3ab43848d68850304141418f4520920a046e78dd101b62ebc7ca814f0f6a3ab481b804b00f62bd411683fb20aa1b1482d428185063d146e78dd1175e0a0c7a28105209235dc75689cf206e0a0402a80db037e3e5455086d923c2494c8df824505f60c0412d8fe3014e02ac0ca8c009aef036c8248dcf1ba2012c3868f950f6a40dc1408a97032a2e7a6bac0ef13b6049417d82db1a9f353c8df4d738ef61d025efc26117bd2b9601b80cd15c935c616383469adf) (q (ReplayFast.packedGroup 6 0x156c141811102260b7c2c18f59012a09943a8877f0fa60d1c0b4816f033e121427b4583a08242b401c806d0db613cc2ad82830fbe419a2adc03900da1b6c398817d02fe3d6406e811514a2029c833825b03764a0a1f6c0e3035d0e0e1f881412082041405a90b7215a0bf42ad9067070608ac8604383a16e42b417e83ed1f5e160c7ac803700da1b7c3bd83830d0e0cf22c1c2fd0ab6419c13c928c8ab706ec956848790ee08221f8c141020a02d42438ed920820fc47ac90ad052a0384114822f20ce43040dd80410ab640241c685831f5e03bc4ed82fb16ee083c39e92690e122f4a2c1c0410376020407482e102fe0a0c37f87070a5e1aec39b86eb0726079c04b85730aee112485e805108220f8a2adc22920ce06ec117858321810fc6820855b1db208bc11490670376012c85680e10b421c241f88faf01de01ec0a189db07f612fc17d8b77139e083a1f8c1bb052a0fc2360c2cf05e1168676c822f218208a483381bb215a40242c1c3010e021c44369859f041d156e76c822f21823844707822920ce012c0708389057249d4055851d0d4a1814304845d217a15dc4ff4487828242dc05a8ed920820414856848705fa067404088aa850703a414144878452419a0a0c105016a160c0a08295071a30d436c8c4c87530bec1be4345804e276a0a0c583028204141a290511e8a00dc03686d923c246fc17e9048868b41440df904905fa46fc39e86d3245e1b84122806d04b600e49468f94861300dc205844f00de05866a2809682b316847b141418b0604140df8083016a1b040988141033a0c247b6803700da1b6436d91e124a649a427991bf1576092412282fb02b205841308ac1012e1aec83b8fc908920e4c08984a3075243f402e83e70b3e162c8824309833a06fc04182a7011e2fec9468fc901d200e403686d90db6478492986bb09e646fc55d8249048a156c338834502b2044c24386cf0c6e1d4436b8309050609a20a0c1050b0606fc04181411aee09241a18f6d1af300dc8fb4d778106496a4bac2970581050605a81050b0625d45fd814092f318142ff414181064a340a08fc892eb06fc1c2c08306860e1238fc1bf0e0a0bf417d8f63158216862d08fc08d8306fc360902306861c7c124817d0e962b0c956806d1fea00dc6bb46c18d8225d44bc830521c135de5288f3897f7096c13c8bfb20ed160e05a91cb0b0535d614a81bf1aea2fcc8df4d75852a352639e922f1a9109ee352827b0581352614482449a1315842c74a959fea34248374a5f8f8e050a3d9c1bf01061a9c9008a5e8b0702d40718105016a160c8288ead0f6605f43a08f4517be08a481b474182fa012c0c68f9520920bf454a8fe3045240dc8df82e10e7a1d04279877b05060ce4072837f02862cb63e381b6952b412417e818d1f2a068454a47b3837e2b547a28229206e412413087b2952b039c54a813695ab06fc93a825b20921ece12282fd0f65160e08280b50b0606fc4138ad51dee0d0c2d0929b04923a1c74e874b165a2b0256acbdf1aee06fc1a1878f049203943a59201105649944ed4827811e06fc0be817f18023bdc56a834304921d349518826980330047e4804d21c23424811914906fe35d2600c1bf06860674124874d254645241bf8a2906d60bf47e04583980204140df85831dee39d41a1878f049203a43a68e8725460634413ca29035d160e6008105037e160c7b683430f1e4a6c12480e51e721d2c59689da8b0701846008105037e020c05a80870096160c6a4818d032635a48708fc90e061d2c122825b0156032411482f920ee1a9c170819f130a440c302846f0bf9160e05a8c01020a0a5c413818d1ad243848838fc901d208a41179077220a0a0c2ce85830dfd1c0e07490e10e060a0c6bbc22920ed35a60df83430f1e0924074874b1f82480417e91be9abb0ae493a4c0182fa04140df80831a92300477b4d5780c603226a4c105037e020c05a81571eda30061a1819d0709055e0ab927492eb06740cd90228f4748243d14827816a06bc0df837f056a25d47b68f630686067417e8827049125d693a8ef71dda0a0617e8704820b02d408282811e9e25d4765838d01c62a5c14a80cd006e2a8436d926917a70a2404a4b9f8aa615f2550c0cd006e01b254bc17d01c629f24bad03d020a3b2c1408f4f019a00dc0369099033a03344ba4a2986fe2dac17d8ac10a651c7e38f86d900da000c002878e8e3f0d0c0ae92531532003c1244281816a03740828ecb210640f454b908f0e3e42641c687df20c600ec06a82808fbf0e3414a80dd04f20b02140c06d0db613cc0d7818d1f4e03a4140471f9d961f7c0c68fa701d200e454c8a290e3d2a661a1819d02d12a5e05a80dd020a420c81e817d0fbe426453ec38d035d1f7e7658a5120c600ec06e83430fbe1d2c514cac3134b0354036499989962656093812f01e60bc2486c6270c4a1ed62b385fe8de70e541f94105816a472c082430f807e0c3a36ec4bf0285133614481c087e303a4170804505061c1c39b81e30513096c1604105a10640f405a9099020a3d3c0e1822920c5070e0ce8343010206f4124922f12190416841903d2132423c05a822920c604147d3928d031a055e15c9148820b06f407480450f1e2f4c0e040b5816a041484490452152389471190c90102070c0ab8ee3029a053c8088fb7175e) (ReplayFast.packedGroup 6 0x6ec820808102b203447ac8197215a05047d741598452419c0dd80e1208242b40ac8faf009a065c7ac822f008243040e0900901de2b040a182fb038642dc1c68b2c838702040ce881483830204075830115ea42f42cf83950dce083a0acc22920ce02040a0c0e9008a0b8457a90bd0452419c11781412181055e0ac80d502ad06ce0c6841f035d055e0ac80b502ae06cc75681970e8106ce0ac80cb016a06cc0ab827b071a06dc0d7818d038603bc0a184d924e6034473a415782b2032c05a81571d5a3e548248229038109161c681b682af05640d980b50b4202d40d9855b04520e0c05a81b30ab608a40ab817d032a064c17c82de8387070c0ac80cb036606fc05a827b052a0e340d7818d05120c0c1808244838706cc08280b52396156c0e19023061e40620e1c22f04fa052c0e1430381a23ce2144c0d11ec509ee2ad82290606063411785830a6505be2b78ac482b305bc0d98105016a05645bd8f9501c606fc13d870320a20a540d7817d031a0a247a2470384f6038c04181b720920bf48df86d30a9a41640d2894684f7020c1c690512092053417e8fe3237e03bc36981431322251a0acc0b5020a06cc0b78159239609ea190c5710cad0a261448ae484f7038c1908083036e09ec870814d204615343818ac084f706fc0ce830f04f50c860df8083064243840a6902301de2b04949870385f6440c92391be883f0e3c071928d031a014c13f82790152265428c865d099905668e5870302b2030c381841f037e038c0d7817d0f1e03a413e441f837e0d0c124874d254606741bf836b05f60bf420f8fc113b603a400d89688e0743840a78fc887e3146c35241c3837e342c8708abb0686070c39e430f837e0fc213dc38521c105be05a80e3036606fc0b7830f15d23ab46af8703035e05f40c68191031e39d45ef8ebd0ab60a5413d4703871a3bdc190c343174e28a2187c1b3016a08a41178321206e416c0cb830f1e890c8605a822f009a08a407181b3060605f40c685830a660a541c681b706422f7c38187071fe91c0e0cd87b286430e3414a80e3037e3de46a48d4c860708bc11480e3032e0c0c53e853286070c8418145339eda41dc882830f84c2250a181c71f0a661c120b7c0b501c606cc0df83031d5a0c3c0be816f052a0e340db854d1e0e067c3d9430f81c61b340d78f07071a067c1c28ef6860702d4071822906063e5482481c1a06e0b8402281c1061e2bd412d8f4520aa012c93a8195032602ac11782f908be1d2c82d4303816a08a40d980e30e120c0c1c18295071a1c0a181c0b503661c240be8229032a064c17c91cb05bf02d4117804b0452038c0d981bf060609f4074878f20ee4384882804505c20b7c0558af508be43f43a5c6050c1215dc59347098452038c0ab8a7d070506ce0d98ecb01aa06cc7658405020a06cc765908f029a3fec05a8a8b1f4e03bc94990a1028640f40cf84bf0e12472c84c470981060e1497080130dff1ea41f94283810647520d9c1b3016a0a0c7d3819701a23d3a141c0b504520a0c83143cd86ae0bc20e1d22f049106ce05a810501c21bfc026908f00f608a483181bd1bf640f46fc81971e9e010413081c321320a541c681b7035e145c0be818f012a1ba435284e50e66078c1608331066a181c625419781c2013403d8229032e4a340c6827f057226540d980a9079a145422f46ff816a08a48318fa7050740f407481bd010608a48318045211e08bc17090a315ea427c0a0c577072a079c08ac7370d95041608a8141020a035476c41058282045408280d11eb104160a08e111c1e045406580b5009604140cb928d031a09fc13c89990151041605a8105022a032c0a090ad20823ebc384829504520e3483381bb229205f41418c2f0dfd1c2685690b705fa3ebc384914902fa08a483381bb050608248f086fe8e133ebc856804b1c22383c1c78d5d032a1334114827f20ce0be405582e10c0a26120a0c11501aa0502266c38f0d4909f60df8fc907e23f020a0c115020a02d40a08ead0e821c2482880cb04fa1c2482880cb1f2a08a481b8045052a0e3426690488e131c243a0c0d11e891c26065874115a9050608a8105016a16840a0470781de297a13ec38d2451065e13e819724e91c0e0db851703321b5e1ac91368b43032c1c68d74848b35248df41418282041408a82450b0603447b64583837e0d0c124874b240220ac8df82fb15810916081818d1802156a0a0c105037e02d408a80cb028205bc181824504520e0e0ac8fc91eda4384187907682b306fc1a1838302b109160df804b1ad239147e490e10e061d2c122825b24ea02ac0ca8193045241dc17c82e1156e26120b7cef716ea3a1a0a0c55b0452156c0be8827028205bc8a4837f1aba1c7c7b6455b837e3bdc77683f186860e0e17e8a9285bf03a40df825b048a1d2c90091bf05be41dc0e090e085bf06fc17e8eed009625a20b7c1bf152a05bc6a8804524ea096c12281c10e9643843d1901882df3bdc74e830519fd05066008e86822b050405a810507e20e0c08a8f59006e01b454b86db24d2025412d829501c60e34160411582de3ebc0c6816f1f5e42b48208e111c1e037408a8a51014e02a4833825b04fe09f40dd803b255a1b6436d91f90e621c040f1900905b603bc265812c82df42b41ae9041054e03a401c806d0db21b6c0ae926909e6)))) (q (q (ReplayFast.packedGroup 6 0x2dc0138019011613842728127106201ec09a8f83200a053c749485b89b6217405b808d0056009c00c808b0282218427084e510b6049c418885700f60f9409a83b11f123a6c422c14f202d20ee6f384db068a2114278815f0112021c6e5809301161384272854f0a9a37b444c88eb11e223a441d8241026a3f6a475c08d010e00ac00c8d6708c1226605b801900f60234015808b011217840a08dcd016a0f94474883b026a37e2422cde709b606ac046808b011222644768241016a23e427084e5011a022c0a08345010e00ac00c83e511ee1454285890511d6211409a8e0091ef373447b48fd818202fc046808b0c8a19d46de48f7868a021c0138019024e23f448288f711d621140498109026a3c4247ec08d0112153428248f989b60234044891d121e214c28585050a0e23f429084811b6922661b384e11132142c26d808d0112141428389191ba6240a476cde7068a02fc045837d11d923d60848b7691db420480383012155236e6e7894c910f14546e648439b9e25344508345010e00ac00c8de7125224246f78843110e19dc6ed84dd0d1a37f41f088f511f2236c48d88ed090a0eb4252891f0f8a1f4c22684f691eb221c26e83451142379c49489091bde210c33b868d1bfa239423988f4910f24a4489484386a60304043808b0112214c28d84d7033221a429f81211bd237b44218887064e42bc1a1825f1bea0e34865491f9e6e3d841808f4c921324a404680890a42247c6ed8ddd0a0a24242878de311d211cc46a491f816e06c46f388a1068a379428e8e031282247c439808d011609047029009215a0c048414e05883a23d2701cde50d3e023404585fd018202fc046808b121937961a989291c0a1a3432c8da5010e02240cc86a51bca1484702868d068a030405f802b011617543138d770ca213447014e058cee380e48289090a4a24626f2cda50cb21a9404680870bb2183c6f284b908c137e604380891c0223ac46784f51d1e102c7f049299bde37e42908929011a022428885049c0311342258f369bf337e44504dfd8a3a37926fcc4bf1bce0d1406080bf06fa15146fc4de7817e00a410d8de71bf719d43464df9811602246f68df506ce0d0c4278135201537d687190250602426a6f7c0b7036137b68258fe5060240fa494cded123614b44944ded8a46247a6f4cf651e760c047a84de7817e00a42ea821a9bcb02340438de5081e11826f2c08d010e00ac00c8de5011a021c30484649bcb0f942304de38bba1a326eec0c1011a022432385450a11376e05b8da10a2206c26ebc5dd09cd374e29084811b56213a6e7c6af12a5373604680870c0a11926e5cf431e560c0479f4dc98f9a12926e2c7cd102136fe28e84649b7b189c3004dbb8fd61d9a6dcc2c5020e0b926dbc2c505c936d66d588469b6715542bd4da5817e02341be80229107155412085e690a70234044850d1b4920fe4298883106a043441f48838212041c44148539062214c085885a8ce719cc8c24daf8ed236b63e68b769b5719cc09a8109098a1f442534da985ca369e3b587ce9b4b12442834da38ffe1e12490c7eb0af123361b388cc913324841b3889894fb197c53e4da1811a022424b85069b3f015c05541d383a6075432b4d9d8a9a151235dc1bb0d75365e1cc85a707f1364e0dd81e284df037413780aa9b23102c7df426b852209ac6c7c1c7049d3636027807a9b171abc69e4d898b8e322a6c2c5c50b82320a6c1c6af192d36066bf8d470d66313a6bfc6af0d6e31426bec5550af935de3008605087d35d6202853307ed35a601b844d012d1b9627a8420812b1b9404a4d5f8bc6108a6aec0bb06f52ff65fe86e89aa3022c14d80c89a9b18142fd4d4981ce03ac7894d0b80ba00ca609c5690cfa195a387c2a90e1e304a67fc59b07e9313607b814498970b3c1ab82f2985f0a6c1ba4c0189a613641f04bfb84fe2f7e06e80aa97a706443524ba788de44b25bdc5530af52dde24184a696eb125c281412f81e205d2094c12f003604a2596c29d04e50fa630683df87be007c1f44b2780ae115c1cd83e095d319142c84ae58ca6165256ac43303652b161b087e70af218c42524a97892212f254ac67f09a12a4e33f831c95170d3c0fd82f894fb0d3c3524a5f859e0bd2514c34f05e527fe1eb8594939f074416549998ac217e24c8c50f086614024c2c7d70e2e129a4b4c7990f79250e08f84bc915715942b1803290ef1244280482b83520322413c12105ed205608681828eab1d5413347278efe1c9a3efc5610b211ece163834c8f1f0214041878e8f470ae41c8478f8aaa17a23a6c48509f51d2e14d837c8a6b1e9c91e86d30a6a1a9a3a0c08725e91c7e35086a308bd1c2628785068e0f015c0544703a5de4ccc1cd913a8b431c0c0cd85a08e071c0c7ef81a320a51c0e0d0819d034a3f922d0c19f033a40922c1d2690f41156e1cc84070a7b0fd4299cdeb00e1107e2b385f88757012c054438381ee276a187c53d092e1402181c0f702e90b7e30684668513159c312427d8b36185213dc2ff026d070607e81748367125c28585370a01065e078818702e9055e0688043089e02620a0c603075504160ba91bb01fe140205ac0b5020a055c84181411db241040408e11215a05340a790091f5e03bc94990bf033e05647ac8037080a033496d415981c606ca0a0c22920ce) (q (ReplayFast.packedGroup 6 0x24ae020892a91d7145447548e98d4223a249bc19f143d228628788a0891f1974247492d8076364a492c5c11b1124060688d6e91e70a549a44871890636aa13dc1a104f50c2606883088e77037c39d480f806e203a422c51d1089202633b8ddc8f6f03344044751810202146e880831b8645646e092f31bb2192c32187b688a3180c4cc4273853609ca1a6c299163d099e444807f01060d34303860310e224b40ef82670ea21dfc22848e380aa081245cd2ef088212443c7c39b09791e162d380c48eab2494358895088a3200c45c434d911224fc3aa84490102020c3c788710c1e22e422882c70f0a0d323c7c93f0f1e1d52401c08101061eca400c46f053a03223dbc5a70b7a24da228c08500fe020c3a987b70ffe099c22885e903b20e9c2a885590b26174449b47b98d5e25423c7c08500fe182c496878f10021ee422883b3075e240447184df09c6249435a894a8eab1d5430488f28eab24b403f80831cbe23cc302893f10e21e3c0ef87551005397e30688f29cbb46a400683f29cb7194c2dc4e598ac2180c2c84d779aee17ea72ac0d3018937a632a831e975f05645d74d8588da0a742fa8622818b03146f44d3f80b204b265ac66f0cce19b469f4c85991e0ebc65a4c81990a36146404e5380c2036422343ab81b20eaa728c04d2279393e24885029c9715ac0194b47839a2d1a204c049081215dc1dc484988d62122572c35515c93926302856d086217e2310c1c50435187e30f80c70c41391e06b912e9c8b015c053441380a2104c03d4e43a2ae06ba399c6e90e66079271cc65d0cb213ba71ac519097938b60c480a89c5712142524e298b322a12713d0f921e2178c8574e258346130c09c4e19807e05fc0894e178b1e383632884bc9c0b14d41fc8df9801a375e00992a492ab0ff477549358cf616e2495c2630131245617d8a84922306ec10448ff8f9e1dac17448d983be0ba444fcdbb0afd224e2af8590909313fc2a145bb8d6225522dbc5bb0c8a16da422c60d014a11a2330c399084114f60ef857e898b24d41f78910818b004c002853c802f005c05c81b6802f005c42440258aa615e200bc659018a02e403280630042005c262868b004a381418c831f236a195444f812b0cc21374268854311b206c470b85110d4a224c47f884507fa018c0308eeb02963a6a422c40b0292211247fc40500c223761fe8e848cc3198444fc0c509ae138c2a288d900c6018420283fd1dde3a7c780814b09723a22012c89f080a009427188e0913f009426b8911113e04d426b80c500c601842a28e9e804b131446e89150bba009400b85d907ca2384031806111fe227c49583b11dd60c0474d4915898a375c26e840511b12376262865900ca018c03080250042005c3cd8661097e137446e89151bf2053c0a68f811ff204ac09383e1112638326fcc065004a005c6fc908c922b00f4485c40b01aa01c4483c3951bed23ee8e883f291bb0194030879b00c6008400b8ec51d22052c73d812b024e06340be81911cd229f406888931d920ff41ca8043089e0fcc44dc583012d224e01280170b0e0f92330cdd7098b0184708889309ba138c20b83a700c61a3433086751c32241c46e84c50b3e40cc0a690f6898b226c47d890b090604d426248dd80c601847778e9f1e160c0448a4893912601843468e1911a710142018f0a91270194031889311a61a3433a8e1911ba3ff42cf90329c47182c35248d3826a234c70fc6770d19381633c8e049c3b4ac41564e19818a19dc2a242898b720a242dd4ac7841e2b1c09e4e178172384e0db8353036124562cf889a920f019403180611d9a3ff40a6909091cf2454358890691b3239c35888d89c2319e43464e0f8ec60b92706c3572249382e28886a49c13042c6f787d19b4e0b2a262c4c50fa21292572c60b03fe2b941784e0580ca018c167831e9c0701946fec55f0b7137e62ec83e49bdf042c5bb45cb83761e843d387310da61fd40f3820f0652172a6f6c6df0f4a10141f9800700dd16960a685a49bd347fc1054de78376082a397c4770e5e1efa6f2c04b01b201ea6edc0bd036d374e30d85670b65373614f933c9b97115c6dac39b087d359e2a681b4965b03a40bf816a9607033c3534a4d87020aba50fc4f502e125960d189469253036c0c480a6923f126448dc3a30cad246602d84b907cd244e0d0813c921f143c215830e8e87169c2f187428e1b1c3410547d98ffe1f623fcc7f90ec115d63b0876b0d9e20942ba868892132424487896502162932487c107021a275a484c981143e0424581490580c6050c01380c890c7024c431448f891e240e33f865691f30ec4317c5550af118b6316862f230123de24b84d091e30ebc2e3857882b71a3c0ad82a30c4123b61d88ac491d315840a08b2d0bf12286219846691330b4c08d82f690d315543f287f90bc9219e1ac860d014a0a2a1eac3c507aa00ca431c1850f9212aa191c01b0645218602b80ae8f6b023404587b490bb43bc2008ef290b73b14200908c90a341fc84785e32129174e33a85d30d19210e043808b057220ee0f98284906742c47b3825f2199148629088ba90630bfc8304521868a228442181ab11b6136c418886910a2023401380190112138409388671066120c08481351b563dfc7c5852109ea153c282886a9063136c0d583451076217442d88630482) (ReplayFast.packedGroup 6 0x47aa481c4971205495614882970bf5494e148824ea4a309041a350c5a18a3d7c131906ca49f446493f825f0f3d24060218900a49b071c12b5249873600ca923c0e70271491614d8258a4874ce4011523b897a134c3238655092a445c0e2923982860c7a675ccb519d544a61ab9128a15342a428351858686461260dcc1b06be2eda902c2cf12052e5e5cb8318a25344a4913923896d348145b45239822e0bca59fc363167d48de01c806ea46b0c7c916c0fb0cad397e33f8e5ea453045c019522785a20b4c019489986ae0f2c44c522585aa0b5c0194bcb89863a8244cc12111312da65e5836716d148862938cd89133226417b82d10065486609082f8a42b19fc24d82d70cad48460528dbea41f195418d4b4586c60d945a2520d82921bda4d5c35f1355482e4f189ef0a5a27924fcc9f9177b148c4f64b5b977a0d9c5ad520586ca0d8c5a952038cf247d28ffc51716f903ce07980f50cad47f6303868f0d4947d616b831a85bf147416f51f18a2214028f7c30706c607425a4c2c7058a2d228f6c3671be947ae24f850299db199467651e98c0e0d6434785170d49479e4d986b3141d2a8e56c86b31545227e44f82e29d37101474d51dd89c235d2478c55511e14766331866719e5475e3318669176947562e08b2e8bd308ec2f44ceb8cd633aa2f4c4190bd147166278331141946f62aa85e4a37308dc6c68232a36b170c69d51b3890a120c66b51b1a2f60bc28d3cc970d6630728d2c60f14f9468656b81df166d44e689c8e2aa33306ac6c0519384420c7a88dc0bd0a8d419e61886b31a252b8e1d885c31b911f663ec911a9303419c571832f130145068a082e2a30b03a490a4e4b8cf6195c2b48e4aa30715ac10985b8a30307648b04c33878e12f25cecc33064a2e728bdc1eb03f200ca8b8c67d043245be2b485b8a2db175c2dc4c138932304a8b3cb6508ed1fa63f4912aa2cb345c8b1c6b11a6545761488390a2930ecc1d88c5ca28f0b141938da8a28336ec6be51399e5635f26e2cdc509553a7674e8d22a26f16fc6fd513383b20bc2897c5250a4e335a621cd13188633ca166c5250599278e292852713c544ae2aa85e6932f0c944cb51258ec61c52891c4ab1e5618ba890c1df1fe9447e5e083e2a22b0ecc71591079e5615fa47fc10b11fd441605e8544a20711ac97750f383f6164a878c4990cad436e346867709cd436686080570331435e324868c9b53042c6d450d588d61102868c55f0b25432641086888d8f47cc36350c18332036c05550bf803a00c41f050bd83fa165a855c5db0b1d370628e860901463702854c46b0a894286043808d08c92c7633186690cca2eaa589c14306312c365868b1d0a462c4a586c5270a4a2c3284fc089010e0662129c29104a5426e0fe8592a1330e940194c7988e631e2844c67d0432157c2e885b49e93120431a8f490979420e2ea8dfaa10349d420b4ff389863fca222c39b088941de4ed84d09bdb041c6f6506f9b762dea694c5591a513386296852519c141ae0c584bca0cf0ca419a8996a0c749d42345061858a041c193917b0305416e2b281ed0b214166286849120ab0174829c059097937266e4862ea0a30ec447c8dc99b921fb2822c48509063362820c6a308d1027628e809ca07f086c1184d1b8d6a346a81ec10b094d129624283b1094940de02e83e4958b0ecc562503181b6029a80cc1091315404631c863d0b65402e3fa87a6a01304347c58d7c9ff7042c7c14ff98af23e0e7c187ec8ce30b1433886ce9feb0b141714fe5842a0c627f1c67d063d3f8633e8fa09fb7042c4b04ee39dc60b9a7e9c3b1095936a66d48dee9f971a1c2bd4fc980aa02ba48dc2c506520b8a1d0c3a112352b3656d86b115993ede1728f830ed13ebe2ac86110bc9346669a86b11a313e9e02a80a89f171fb43f7876b0f9a3e2c1734fa1843216e27cac1f7050d3e2e31a84aa9f071f342564f7f874615c27bdc10d076612b2591cb3b0d622c8a7bcc3b322d93d0e1a88f429eef171c521478f811a00cc092878e928714641ec89429edb0d445be47e98ffa1fa43174f6599a21abc6674f5d99a21ac46624d219eba3d943578d209ecb348c7aec6b10d6a351a7a8cd1f0d62350a590cb211e9f1ac459c4c39987230ee35a86b70d5e30ea61ccc390d661ae46924c3998a61ac461c4f4d805e007c0954d018c2234027a4c10305c93d1635b8c489e870ae41474f3f893200ca0e8c1d11ae13cae3e687ec9e0f20843b1836105ca3b8e31a84a69db307dc2cb4ebd857207dc1474d919b223a02756c61119153a763088d1c9cf71844665496f821a042c4b74e5f8936195a66ec52d19b92a5624d813f1529257e086810b12bd394e06b91e28faf1d943eb4c25984a1acc6684dab8ab219bc628c2c71b891fce3f987fd0bd130de61b86b91b5530de62886b1186d38661d8916c96672ccc6244ded865236da100c3db040216526eecfbd1f8e1ab47e14dd99a861abc6a04949929e1abc4a44dd196721acc57b4dc38d5e2ce26e0c3db08d136ae69186b3186d364e1d88d7c91ff23fc2564d89839a0a6412c4d7596721abc59b4d6f81e204b2397c0d50e5d1dce0fc8772850706741414385833a0e12687c0ef1a1d208e067882286d3020c1b44b1f81aa37b2581c07f1605287e06a8d749333021c729424581c6091249fc0e91c31))) (q (ReplayFast.packedGroup 6 0x222c049809105063b1a445c0891d46009c07589db1d211b2e06080bf011a022c6de42899d82178c767407d817e01f4144867d06f90a262df828900fa02fc3654289818202fc14446cb84320df20f1c4b907c901f689b8957011a021c03e808b011216fc768888b117a22ec451834506ce3a647388ef71d523b5477480eb06020e647638edf1d7201040de82610d961cdc0f14edf81163b540438e71043a07cc76f825f10e922ee2df88ba9da33b4445dc67d11753b464518ed11282232a768c365064a3ba24a0c7a30a4122ee10c85b90ca60c6a439c8731282090445d4eb39cd63acc1318ed08b2319143248590a70f18242c74e0d8a320f5c70689fea70b00bc24e81750e114e0e21585390a014e06045808d0281482e2028d649a8b11b437d47b79a8a1eda4c9c6590cba197c59b920b199d25ee06f8d8c92b725ec4c9810d12b54dfe10c85dea6fb196432e84ea9f4318f431c8fa0a6f7170450251d5a3aa2ca29bcc1ab09d14dde0be889aa6eb13fc29f5373a64e16d209dc0e702754dc6235846f0bf14dbe31982e29bd737ac9545197a32e15e29b6cdeb00e54dae8e88796a26344c4954536988ae0f9a44dc0d12552113444d536782fe025a923c1a1248d0af606a82bca6cb196432e8cce94ab29540858a24a6c7276c016821aa6c3196c32e935f998e1704665520b821628324fcd20b13f227f235ec0d70d794d7628c92cea6b7424c80e830521c90fc632e835907e14d660798032a6af197418f9235091e050a9aac12f0e11352e00e8d4a95e32bc4019509b88de426a9a9c65b0de211743058d9ea6a30f9c26f83e2a69f034c157534da5624ab29a5c69f0d460a2a06cc04b01b1490e921839b00454d1e1b382c9068d4d0e23792f6a6831ae423e533f84c6033c900875b05594cf63048596a67703c407a8502a673146c25e520f8b3e422a855c65f05e61a5c32b4c478c0642aa5e2c647241d2d8e6238bc506ce2d8a99bc0cd00e14cd614e8258a223086411950a5875e15e2851d0a52146169c88850a58b3e166c8524931926221d40ef888a8e67010413187331255208e01b8822a66300ac1f1532f8d5e283a996c6af14e104e60758138a65703cc092532581d605aa991c1d3049d4c7e278931d88d636d298dc4f102f10aa612f82a8a633162c86b531783a62cf2958d2b105511d1e8e08746a62b0e641fa5311806e01ba987c17525fb006c97e530d805e006c302860307c54c2e1648348a6132a041658a9aa60f017401983cb21ad4c0e04180811e811c3e0de825d0e1d4bfe78d8f15048e3c6297ec02f07c54be6018802f05b22f0297ac08304ba46b27f4cfef05fa3fa289fc051227d4bce1ac860723fd4bae2ee8de4a5cf03dc0a152e5809a04aa6fcc0df036d172e2cf85cb07e914d629a8df907e94b8e1d185070a06164c96fc39b21a94a8630192a0a593157c96447a386a21e8a96ecde504614b5e21987089c1f042c7074e1d81a6387403852d585421882969c2c5065236a286bc05d04092ba60fd90d705e21a84574459185e21a842c852d18242312a1d1c6510a06141c1d190d48fbb11ac21f45318a6205ac8ef87dca59f1a3c3028b7c9ae70bf49448d7306754b361b9839095d32ba434652cb869e1b02964c5d10b214b1e1a792c583f61b02960c43b0a014afe84185d91c222bcc11947db80ba492227cc7db09f14af60d881af0a2a133295dc0d708f14ae606b82ad08f24ace3e1875ea4bf05ac92f806ea557112c20452a987320fca0eac255049e07542fc52a787161a92505c1a314151f7e30185db0fbd4a8e30385db0ac207dc2c852a18ac217ea727c50d1c9d36be6d78db6a53b034c038529b8bba384200bc9230d6a005a94cc5d70b6d239e93883b8802f239c49180171246149c4a75233837648ca2ddc51b22e5005e00b85baa52f0bfc17e8ffca52b194c322831ea5230b1c367528f8b4e3b1235dc03b0d764b5a945c0a9051d1b9e0dd86e712213af61a88ebc85bf029416f51718bae45c2100c60d040127fe30489fe9257033c49548a18c0a2282927c50b249d47ae28891ea83df182c0f74bd381de050a231c35317a51186231869f08c14a2617e8910a463251c3ae8a4c841b169c6cb9231041948ce2d3923324450af6205803d00dd0ad615e82b501914a1602d916b024d4a0e026807aa5030d540f982f0a4ff163c82d83d4a4fb0434165527b86aa1a9293cc05b07c145e68c8917905951f262428109094e1f248c8509b852e4d22701c2d705aa19f4701855f22e20f5484d9224a4ef17ec1a685bc88cf021c0468466a4df02240468506a4db04fc18f4b5f89ea1982578d2251cbd2b865708af106522d7a570c333065a2b82935c6470c920402933c84d11960cc444540d981b202aa932c5630796163a187c511061d498e32986450639497e8ef86da99d7198c67545b18b62195a4c6c36313190c3e18780c891330f7444c525d86f20c72910c491092a46220f7c56503de164267ec64f0635338602d812a98a733849108cfc9837306c62950f189320e92676c67f21e132d665a8ceca253080c894426584820992927c53716e91fe63fc85e68e9329ec9278748a4b71dac4128688a14f0f2c24984bca0cb358c0db4f53a14e41941318f52a4b3437c87586ad21dd495e05b81b6a49302349244a8786ca0d8c54351eb82e6) (q (ReplayFast.packedGroup 6 0x13b2613c1bb01ae11bc2368f251e4602143f18c270f4e48f436986a70412068c0cf82fb154b2a947884c278732309c1fa859f1e4d14a63f18f1b01ae00ec03886d923a247842948f1703761be41048f2905f611bc2368f251e46110c95481a3033e12fc7888c4d1e2514a63f18f1b01ae00ec03886e30f861b648e885290b322934794846f08da3c947918085255212fc2618f1126c64b9c1888f13260a3c7a294c0d726023c8c2368f290a5211f275ec0df1cc21f8c75ac03b17e130b60a28f108eaf08bc3ab8f1a984f0e6495483f503863ca42d382271e2d070e25f8c27185a070c7884c2d897e037c2618f2515ea10542a686cd0a7e139c28d8a968387037c9738147120a3c4c17d829705460a741508f1b1e3e3c6478b80d7037e070a613c4bf08de3c942618f11082a050c60dc01b22a525a61ca87e300fa303c2e585771e36035c49c859f1e2e0a8460d846d1e4626344b492aa9837037c03080c897e30354038493997e20fd22e5caf51e420e543f182291e2a24e40248f1d0b96088c78b4c0f95ea3c841ca8f2904fa3c6c1148c0e96c7035c23e475795ea3c841ca827d0eae3c9a3f1c40507fa2d34730475796c61f8a386cd851e510ab612e82ac8a531014976930107ee1d5c79185290e1a3c92607c59b1e4224e41ff8cff17e3402c2e44bc3a5c24a940bd8013084d2eae04192b6974b0fec03d4b898026488a5b4c27d1e4e1be45b2c22d1cc11be606b84050f0916762ce86f88e1b2d9440387ab247a1eec1fa92bb0726004c1ca84490e1a3c825b2c0d70c2a17845b283f5247a1efc95d847d0892152486a8849005e3c4c0ce819b1e3e3c4418889da96cb35b46b58393072a43548a68f210a1e115427f8f13033a066c78f8f11053e4a9c188837a8e1b11ac046931d21aa13fc2f08f13033a066c78f8f1116ca3c5c2d3870c96cb018c13e8f27053e032406f87e396ca39823abc3951e42001c00680d715ea4b6c730427d84fa231c06b859b08061d5c3df880708fa1ac430b47578b36100c3f186b70b9909f62cd840301ae1d6c3ab875f247a1eac3e18cff07ee09f430b92bb08fa0e4c1cc85270bc2112479190d51e49293678d80d7080a2d947938f1d17121d741578a4d16d23c7a5c4c7a70dc24abc67f4b698f0a3c5c14f837f06f12d9606b84050f0a3c5c1108f15007601c437086e30eba1f0c9a082ae96c7089c1168f171e2a48cc1fe8b4d95ea3c825a5c9db01ee051c7898b3f833e13247924aa587063c4a54fc5a7072a0fe254ec9cf040d2a461ac8b3c951f15342684a8985e2463c02c8126950f3e7c7d6825d1f6929fe5b18c0f06be2eaa53ccba518820d7c6044a4f949e2d841b38bc2949f0d941b18b4a942b2d8c1b283631699284e5098a8915220d9c5524a13950e2a3c1af8a9c936b035c53f49ab927626ac4da499f8c4208e249dc93b133d25ce5b48c1a92e325c4130825d1e6125c6796825f1fd9222e48e89e0901320247d48f1904c63e62404c80911163c6c06992fe92b325644b88a150216284a4b8c107021229e24acc97312b204344b84a218766120c89149e380ba0f9a4c7c0570cb619744c749bf889626342f187bd2642108a096c05b0259263e1cd9368931b112c23c498596ca11e24b7c01107e5259e94b8df49283259c527810b144124ee4c6898e923b25bc80c8a2689ef12144c284f691a30d9459f48cd97122fc41af8c26918b2fe45c9835f1859230e53e8353025123064e386b1137d22d620283fd1e0522ce0f68e589163007401883e49123048444848a5a2fe0b9a44ec219046d22461ab851b213d21f6304887c911f121408484a690ff09040468087011602240498f591e8210740af88b690fb14641eb846680fb373c03e48378c163af241ac837106a20dc19b887c906f0ccc19a88368e1f3e747d98fab01ae1c3a436c0bf128121ae043808b17c52026130825f1f351ed630387b481231834893407d8122229443f80c1017e00a42df83450436210c1ba807d117a229c44788b515d222cc2e188c11152234427284dd241e1a344588545065620244f18df480fb21fc42188a500fa019c43688cb10d62312421c8430a4121b6452887f00fa019c1bf886d129a21ae05f83750052086c060808d011602242df8235112207cc461868d0cee23f440485470c52428c75a910909ea2474435486d817e21fc1bf8375114a00a410d807d00ce16fc49d889d06be08d454f81f310da090449988fd0d1922962df8dfb1299224645288cd11212296468835f11492a7e043808b1eaa00dc066808d0116156c85b48d58c92194c2d9487f80fa21fc4a648d186c60d9444748c38b3e40ea43fc5bf153e384443f4897891219c243fc0b7036e136c27084e5080e20e44548897118621fc46888d50656382254fc0bf1c2225061be894084cb2a7c132491d915e090448e4eb58b36167c8424eb38b7e157c7f04ea3817e02dc1604e5b8ca6164a6deceb31117222c733825d1cd9222e12f82611d6901f603e8091111625324abc6491cb524e678a85771e41202604680890c8e22ec40448ef8a8a22ee2858506911702fc1be80b70032250492b84e500f501f603e8091929a16fc708407d80fa02442cf8938812302fc0608627017e00a410d808d1d96021c73480891d46022c76082891d9e166c49985fd0c0e181443688ef06fa) (ReplayFast.packedGroup 6 0x5c4788819b055649848a780e5005a0a8410d82fb117d0aae10c836b1e360aac78181711e22066c0408ec7128e3ca43ae82af06fe327a1b5c21d04463c547f68e6085571eac793836b169a0aaa1b5c7ab1e4e0aac0b88f110b323c7c3d58f270b5a3ca4267819b0102251c07286c9097e18543f0802d11aa3c641b5824f1b12096c2f0861902e23c440cd808106c646b21b5c1711e2202040cd80e50d92130c79289470ee247348ef836b0f2205a246ac1711e2202040cd80e50d92130c79289470ee247348ef8a9916d61e460be87908c2b066c30a47ab9e3e05c40aa85bf0f563c0c788819b01020394930914f099e22fe5058f2508de04f23d5d26b11aa16cc32881008b5716ac038471ba53a16ae0028208899f05c43d58f1084930c141044171899e05c479482a11e2e092414e8f1905463c7c8df82fd1e39092626781711e5203dc78982971e362d342d58081238505c60b8873d099e1c6c78d82931e2e0a4445f417181ee3c4c267871b1e360a5478f82911e320d0c1498f17037e16ac06380e5005e48bc8ef824902e217842f184f126663c8a38dc9371e2e03dc78984cf053e3c7c14c8f19169a16ac05d808101ca251c141875d02fa1c6c5a682ae926f2d342d580f71e260204353923d128e1b4c2d39223150a004c17d83f9097e051a45fd2b51e3116ae26780c7017603dc7898021004e067c0ce8f251e3e111c00788f3053e3ca47308f1b0df23c5a267c8bf1e52009c01084cf019216ac78b80cb122b003c59f48bf899e189c2cc80270042133c06480cb0b563c5c00787e3018a3982267c5ab1e2e3c0c49b8f19099e3c7c07b8f1301022454794846f1e4a067c4a386d3117d24560df80f71e26006c91185a70e8a2eac3d4819f122a3c941cc846b1e4524de2d58f1701ee3c4c49b819f1e4a11bc0078b899e522cfe73085a70fc6031249bc5ab1e2e03dc78980810036251c35392e10da648f40bd88ef1e52169c5c48915817a0fd49768ba51cc123be016846f08da3c9479184f507322cfa267c0f71e260204072802d033a2454781903b23e6133c237846d25c23c94791817b09ea24dc1cc83431bae109a267c9151e0603dc789819d0b563c5c04080fb01f200b46b68d6b214616644778f1904b2133c2f085f51e4a3c8c27a8bc291df06745d544cf84b217cc2fa86570cf623bc2678546a147189c48a5085a66611042878502a07703dc789819d01023c0c93050198bea096248acf031229375e2f082591e31245679480f71e2606742d58f1701021a9c91e8915097e169c6eb83f8922b051c2d58f170b4e03dc7898081033a24522d5cf0301ee3c4c2d583111e3e067478e80f901f635b46b583170cae0bec04090191e52251c3b8903b07023c6c10e82230fc63c5496c8e60a07700b45b58f190be64cd280cc19d01023b1e0e18e61149a101411292410b363c9a2d5c0fb01f200b410d80f71e263c0c2d54b3f9d8e109a2d5c00f1cc235ac6b685990102051c33d86570b563c9c2038b3f248104f6505813d1e4a12fc6ce500b80761bde0a686f68b6304f48a892a88b5f16bc2d84fed844a3c9c03e854b1f53038c9934f9b8b324bb27ccc22f044616da7aacf271e83152c78a4385870a089478b4385845e39842cc8f030b4e3ca423782970c460d042f08f1f1e824d140648f19011206fc1c28f129e83018c78881a10b4b169478e4f31810609748d54f2d8f8611da781c0d515753b7e1fe86f2981f074c12c4b4d81a62aee0078e60931b144c25e49698eba0aba3d5c2ff1e391e4e2cd840726da0fda30bc0d525b5152e01d840d17e21b8c3e186d90f56474406a854b1e52166c23e8a1f26023c8c2358f250a4e185a2a5c03b081a2fc437187c301aa11bc2a58f248eaf0a841138225044216b47308f150a520a8431345cb872e108a155c2251e35070e11182271e3609f4793400f85563c9c007821f12d23c52007caf51e421d5c78b82ab1e4e01f406f859f07fe0e541fa87a7247a1b4c3df8abb1e320a740078f111aae11b479185cb1e36035c4c6400f9e2e0aac793859f15ea3c841ff839503863c941fa87a70da61e948a7800f041f0c0478e400f841e003c50547578556303c79342ab8eae3c7c11382ab1e2d1d5e3ab8f29169a3c5c116822f1e2a3c6c20a8c270f252d3610f82271e2a3c9c4b4c9691699352680585cc855708b478a8f1d251248043ad822f1e360e043ab8f2905563c6414e808b01be018461380c8855708b478a825d05551e4e06f80610eae3ca415180c9003201ea30ac2991e32020c1498f1b05423ca406380d725c247343c991df0c2a185c2f186ad1e463c942a384f109fe3c4c6a4834302e12b1e0d08305158e1a9c3649201001e083a563c00900162b1a76ac0d7053e0a6c78b8f1916d23c5455d915b05593b4678883111e3d3b3e07c922c98170974605934c985b12fc2618c2c954b068c0cf8aa49cbf0a7c6b68d6b005a03f476786571cbe19ec10d4ecf805a0a7c2d7821b06822a52763c5e104b1358603080e10191342e04186a6912b2f0468541c380c2037c57a8f21072a0ff40e184151e4e01f4607846f01920a741508f191ac23c5a0e1caf51e42037c1fe839500c2454c6c6801900363c5494989691e223c9c3ab822f044e3ca478d8f1d1e2e111c0e180d706023c7c18c83f3112a06849254c4da106)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2d3420280c50b321be479481c3004204cc78f82a304fa0b747888d5701123c4c0cf80fe85bb068c2fa427d80ca3c5c0df8083001e398420280ed169a00848d486a702c61b6490084bf00ea082409a85aa8267019478b81bf0106003c730840501da2d3401081330d4e058c90084bf04120c142d54133801e398420280ed00ca3c5c01081a11e2204cc104874523c21b6494e8007028612fc37f413383423c4417d8b4a80cb03b4153800f1cc204cc03280ed169a003c73082dd1e4e01f420680c906d609f479485a508de11b410d8f251e460bec29f8085070a3c441888f1d24623c7a1c2c4c30b624aa400187a90dc609b21b5cf270b32003c730840d01da09f4794846d1e464c043d3923d0eba1efc5b18549036e0dfc9a742dd81da0a9c0078e61149a1d5c79440ed9e3603b42a58f27001e398411582251e2a3c5c01d8de723c21b64136c40517e103b62a58f27001e3984010836b1e2e08ac78e8f15007618542d385a90b461864794897504b63c0c20283850bee2fc479286d90db647448f087950e624a244968f1f05ba09b42368f23010a0e6495486bb0982130c61686fd0c6e0bec3ff80ed237e109a136c5a71e520a5c2cc8d6d1ad6188c3038c350d4a09b478c46158c2a18662a5836b1e2e003c7308f2704563c5401d8f1d080a2fc436c91e125120e3478f46158d461a7c0078e610a963c9c1158f1500763c741b58f170c2a031c78182c104b60a3411d85a70b52168c20283851e522fc42fb8f2508da1b6436d8f2323a21e54398808507324aa449686bb0982130c16e86fd0c6e1ffc0768427a25613d421346158d461a7c0078e610a963c9c1158f1500760dac78b85990b4e10141c28f2917e23c944ba86d9051a47449a28d8500c63c8c78884c3255117de0dd803b17e2079439b86e08a97003c730807d0a963c5c7d4821d1e81152e2cf807d0bee3c5c7d4821d1e2a003c2a58e608bef003c7308f03080e03122d7c6b50b9916ae0a18f108b13100c2cf8b630f7e48f490085888a6b11b414b8d608a5300840a1420f87fa2ec20e1cf1703863c54294820f1e51070e781802116d23ca4236846f1e463c9404283990fc6070c29a894723521a9c2cf86d30db248f479383f3185a0bec2d58b64838700840d18f11001e070c73092a90f4e1ea436986e306ea16aa294c2a7018e309c2948e608b4b3ca42378f251e0607140e68f151e323cc4552853f83460694768437585f6276a1b6c5610b290aae6c280851e450a660ba8f128387008436e4171829a3c7209ec607051d03fe9498f24804303fc78b87e3004e00841558f2905323c9484d8f1b001e398472a859902e23c4409e81c31e060db40b181a106823c7a155c0ff1e2e3c0c48a420f801e1be473041c3827a03fc78b81711e223c0c0e18f290b4e2b1c78f82951daa3c6a0e1c13d01fe3c5c0b88f1101ca0a8c14e8f1f1e320684182919e827b3c0c25f80ff1e2e0a64792800f099e2e2207fc00f1cc203fc14981338542293479440ff85323c941078f1301fe03f40b88f1101ca0084013802d1ada35ac7818133027a3ca42d7836d08de086c06482fb0d92068478f8e5f0a8a06b41bc413d838639840108027149a08741128f55269104ce14c8f251e06083c78981711e2212fc1558133027a3ca42a683a91e460214763413d82e23c441558133026a0a647928f0301ca0db42379261229e04f2155cabb02e23c4425f82991e4a3c0c072802d06ea0aac0d08f1f099e3ca48e48a4c899f11bc6ce43a988d64dd21bac40505323c941078f13005e02140008f2300de11ac27f843f0dc614fc22487c30e410aae8ed92e123ee0bec3d480071f36086a14cc20f1e2603fc07e81711e2200b46b68d6b09860aac78b8299053e0dd417d821b0b5e3ca41d48b4d1e36087411282231e3a3c547938e61007605343c943a9841e3c4c14c837505f600b41558f17053e086c6b58d6d01fe03f42d7874b1e32020c79481711e22068c763437585563c5c14c829f02e23c440d184c3041e3c4c07f80fd01ca00b46b68d6b14161c4c3d48f030d92020c042800d1e323c8c1fc85991b12086c2fb83130cad0a667818f1f01ca05c478884cf14161c4c3d4920905563c5c0d184c3041e3c4c07e802d0d92342c0068f1907f20a642cc836d04363ca454986ad122d0aae78182ab1e52169c0b88f110346130c70242ab85563c6c0b88f110346130c07282971e060db436482fb060a3c7c1c6837486db00b404180851e32406479142ab95762d340b88f1103461692107c36d1e3e185478d8619075202041558f1702e23c440cd86151e362d34714820e86db185478d82ab1e2e05c4788830506d9185630a8f2905563c5c0b88f110336009c14b8f030ee235842d28e608ee3185479481711e22066c040846d08de4b847918f250f520e6426187e307e5083e0b88f110ee20aac1078f168ee33c6c1b68f1f169a185479481711e22066c04080e50d92130c2fac3411e490db630c8b4d0c2a3ca41558f1702e23c440cd80810042009c01691cd06da235499084bf09863c6479288ef04b203242f085f51e460e6421384f1223518665a686151e520aac78b81711e220a8c14e8f1f1e320c1446a46159e0605c478882ab1e2e083c0b88f11033602041558f170b4e2a12155cf0305563ca404081711e22066c76342ab8102) (q (ReplayFast.packedGroup 6 0x12b25a5c57b1b7628f259fcd1302be29c258bd0b31ed2097c867432d962e2bdc59b832d15cd2c5e58b8b6706662eca58bc3250652313a582cd3b0c223502563c07f019a35e255dcb9713b52a9621991ba914310cc9aa849f024e016c02988a092e317fc2fc829d0c4d235625c88d483c7016c0f148bf917e25c47974a9981c606da548c1350e49293602d84b922d604aa51ec2c705cd282e2ec8e1093b308c43ecc29f0435107620e87d90bc90db6301836c93570b2440949a183be1f9c3b18983a6de15ea4a3d05f20da0c147f74941a292319c1d78c9a92771a0c690493789ba3482496c11f09724262492c107021628f244fc2c7113d245e07192bc922b0f3c99e4913889a3bfa477ce012055235602d8f4d07c922fe04789711fd6098c8014827811e097c7a94041806e01040218eba9037007401681268fc702ec0d747e18baa38423d5c9410f56042408689828f5727640838b048f2b036c056479381be35423c8c35f06ce307a363c081037a1b1c54c4533880214ca3c4cdf704d91dc602c8055033114ce29992a88bcf03d479f43478bce368c1a347578c0e3db23a2c0f102f11cde06d873180a602a2392c107064e05448928db68e372d145ae470d99f631e465246ff88da372a37ec60705811bae6298d24801b003437585c70b8a349a375d1b51a611b9e2eb82388dbb00c41278257053a3922369c8ab0b2518866838d011a05186693f905b11560f5485e4615a32a176c72d45978b26165c32986a105ed17de1d985788beb0f6471a45b1869e4b2c02c918e8b57086494c45a9a1ca42c41a1904c8b4b0d540f986c08b470d3c16792cb162e0e422a5c46908ca0e6c999453f805e007c09245298a5204240858a228a53294c0838b0689fb023423580c8899f29bc0838b3689831a841c844878a4633ca221ccd50a4e33e2213ccfb225e344a210c02f087d0e068aa854486eb191c32a831c86d7196c7114311a06a3c340a48fd685bb159c2b085de855b08941c842ab821a1f4425642998cbe49ea13dc60b0b2908261ab882683873964971417184824d1a0b1c1550f6504de219897881ff183490840ed8ca6191418d40c58c1607dc96440b9834a46a2059c93b13560d941b389a080db039c18286e680c7034422684f502d61c948f9817b0dd61084003809680430d3c8c7400f872e357a006cc81124a3252005c0572491002630f862708da17fa001c42d0c0a107a000c0c51e22003c730817100020034370875d0db247440628f1103463c940cd8f130016058c78b80ed1e360084001830d0626002478a80631e3207340ba8b3d1b122a4409e406380c6032c156400980c602e405b800f1cc200846b68d6b01fe3c84205839507e612fc52684cf1e51000e0318001001a1b843fa80c51e22066c789800b02c63c5c0768f1b019602ec0078e610042000c78c8c0b1e2a18841108f1d0b323c9c20686870b99000e0ba81a7185d000600581631e2e00040768f1b018a3c4403180cb001e39848fb8035000600f401d91db1e423c5417d8208800303147888063019602ec0078e61004235b46b58083010a0204059800100123c647918f1300da073436c8b3d1b1246248fc860709fa04dc9538bf282c7003c73080c51e2205c40b1800d0db247e40628f1100c600840d38f1d0e020a620b1c00b1ac6018a006c0630196003c73087e300e9002e03181c300c6032c0078e61018a3c4478f81a1001a1a9c90091a90db2002c78b830526521c6c099c06904d9002e00580c51e223c7c0d0800f1cc2018c065800d23521b640998f2102c600d401d8f150413071403180bb0172003c7308021043616649248f230442206c7934163818a3c4478f81a1001e398403180cb001a05c48fb400d9e3e031478880630172003c7308021010602140048f191e46003478a81c70fb63c8409986d923f23c740a6827a8267003c0328e60801b03147888f1f00c6003478b83051222478436c8ebc801b002c0078e6101063c640628f1115e605c40078e61001a018c06592ad0db247447cd400b9e3e002c78b813302c63c8401080831e3207340428f2300c602e43ed8f1501023c4c00482fb018a3c4410486d923f2244c25f8a0b1e4a09f62a683a884133af403141c381c63c6a0b1c1330012031478881a105f60314788800f1cc2058c8fc8171026d058e0078e610db20192099c0c51e2206840078e6105f603b478d92131e3903fe0e2889481db038c031400b85f603147888f1f0342018c065800f1cc2038c78d840504fa000400584872539031603180e30fc603b436c91e123a2031478b8529097e00841f9801306ea0822076c02113b63c6c0628f170a5212fc17d800f1cc21f8c136871b000e1bfc3a240c58a5212fc03180cb001e398401089db018a1b649498f250a7e1f8c0b1800104d903160078e611e3600844ed8529097e018c06591d1018a3c9c20392931e4a14fc72e40c58a5212fc0768599018903b63c4802113b63c741888f1f07020bec03180cb04423c549498f250a7e4bd4221836f1e323c8c356870c818b47440078e61080a0fda032c03d08162fc2031c0ed00ca3c5c0078e61169a1be40e184051e5203142cc80ff1e32022c14e80c900c63c4409982ab04fb46a435392db02c61b64900800500ea04d4104413383420b7478f40ff80ca3c5c0078e6101da) (ReplayFast.packedGroup 6 0x244c0a68e759cea11342258f609ceb43a42278f629227244c225844f1ce940ee8c48198a057077c44f5019a5f20f8a0b3c35902cd400e11a90030465401e11a823300a2400e070807a9fff4dfc11c4ff9a23e005a7edcf871fb50bde40d82f69d7b0afc23a40dd81ba02b200bc0171d79200600b8800961f005c587449f802e127a578c01715e1302e00b8c0a9457005c5154e29802e38a2496c01712591b4e00b86d289fb005c27e45e7802e179a725c0171c95002e00b800a912b005c44a47db802e1f6a654c017195122ae00b88aa88eb005c23a4ff1802e4c1a15ac01705693fb600b909a8c33005c30c430f802e0c3a7f5c0172491313e00b8c4e9fd3005c8944fd7802e489a44cc01711313f2e00b92249f53005c8bd478f802e1e3a1eac01707a93e8600b934891e7005c4794741802e1d02415c01710551dce00b8772888f005c22340c9802e0322019c01700653e6e00b91169f2b3f342618f889f0f0434084897e9eef0ecc4db42998c1a0a626d6cdad10213d660ef8b4a820b04142824ac5958a43227aac60d1ed93d060ef810d230e1f2c3e787eb0ed60b9c17486331f953cfe19790c89e73159c93b4f3186a614749674f2f857207cc79741678c1a0294146416582ca059c8e94f2f9bce49cc11c4861815e218402984bc868302bc430805506d904de3028433026e17f42b383409e53005c24f92c100653c9e32b816f802e05ba792c017236134fe00b81eb22f615b469f48c38d42230a791c187035d3c8626181569d9f005c08e9228929f00b48c449479d9e050a489c9131ce520c64a388311fd23fc21dbc395076d25261c683189247181428a8a7c841304841048655267123868a78b1e898b04242fb4017898a005c4a444c5898a248c358894e8fd309043f444c59292238426d908309892e961d8855317493c7e30186a4952f143454b4f1d8caa12f278dc60b07e123de29b88f69e330d64052860d051d3c5e1ac860b23fd3c56090835726723c4e32a82f29e23120c33785530762465a785cf830afd3c0e2a985f685fb0bfc17e8ffe9cb7396c84e401789ba139400b4ed9960a442a70bc5f90bfe0a749914be597ae11cc5f24d1b8c120f5c28c8e16827b0a1452a813d1b112c563578d1a927b0eac93a851512792c3e04480c8961b2c345878b149dab034406b8f5a9a4b024c000425d84ba3d1a5a6cb4d021a3492768c44f00860ff41ca820f26d60ee2331c6670cc53b1e041807f010a3d6275ed11709792bc66768af09c031abc65d4d3f8d22195c24fc49f093a00ca477ce0111de113c79c4a338c1a44ea40bd029200e205c81145958ac228cc4b8412d9a7e04b42ca427b8ac209ea5e5cbcb1e153ad6500937b14193a7657985fa9cc3068c8d74e5f9cbe3ba40a58e829cbf05240a68fbc99333e1c80a814f1d3101c60388c9b00720002563ce9d1a3d160e0a48ac682af3b7c2c181569003022c4004bc781022f1a62dc4151f892c9662d8c99076232b24bec0cd0f091eb63d6897d14752c3e592852d161d3976292852318e1132e32e84ca90630c044184e5b8602409a030c061009a4d62711c4391c453956294896b021a261a722c6510bde141a716c87119e138a606084390a0a141c22386510c01388e28585390a09381617982d313b537de02a90309bd3454409c4de786aa07cc17c4b05960a351a2fbc3b31f0617da22fc4651c8a117a6ebc53f11711076244815f083909ee0fb827a9b4f11b46da4da38b86154c8524d858ade075a6bcc921095535b61d88ff88a971a8c350854a9613496c1654aeb91a22f6251fc01926612476236843e917b021c142488b923a222c52b8107161521ee0138124866721ec19988bc9467187420f44f982be121427c930a8f5b25f43d64a2b83d207d401946c7872a1b1a4beca33147e0d9c515495d95d625744be4aeb820e042457547d18fa2461a52ac3511ada36024c4c98914aa04240838b089313277c4b6810d1311133e2678a0c94670d8c1af8a329adb136c1a88c369ad7136c61b4a37838245f40ba49a387620aaa4aec9a3146e042c4ae49a3821a041c4d14d61844a36241424d5fa5fa3422124c1bb267e09226a8c4ad1b4e28f2692cda705cd2dd60ba924e94f313241818b74949f293c53c4d158c9219043278655181d343e7bb8a648b6b194c324864f0caa074c6c493350b6934260ba8506972703f40bc46638cd2198c5c94d0798a6345230ac1fb0c2922d620188b49a07175c7d04d01885e4e12154c0cf0551172e22585ca881b103475a4b898c1a2e223abc68f0ead1e4e03087928a6b023429a4c338a3230ca3a4d1c70e9133562859382988f15846234cb58d1e4bca652d36126c9327e0669310993700dc99b4c818cf645ba613c683184d21de28688768e6f063439b4c798c063422639c07f26052ba62ec8ae898d31a3c321864b0b72187a627c513247530d616b9234985f006c6874c2d8cbe4812481c691120520d641a9266984f198c65a4b9d98d231ec2938c729637036c3834ae195c22e7458d4c1f81b638b2605c059231504e60cd813897e7015c1cd845707c52f0e1c486a4928b033c4a24bb18c8e37a25d2c9211c3118662ed861897130f3c5b5c5db1db124562ed891496d3086418c4b6787663de4490c9210f952d961d984830212218a5aec60b06a20ae47ca4b4d821a))) (q (ReplayFast.packedGroup 6 0x20ea4e4c2b30465224e02d83e68b230ec41d789c8848707cc892883a8407080c2e881fb11261a8496286930abe43cc32f86831afe2a2c421859101e6016c12183cb132a26ae0d58d2084873f5c121803291db195424a84931f520bd2409c3b116e50b261d883af17b5080e101867d059e086418f8d7f069e4b2c61782c9151212360d5893a85930b3c33e8219063e0d3c6098d028407080c16491d7018a1a0c3578f651bb2283c6798bb51a661554241832f0d1220848d888128593080c062893b09b2360c8eb86830d5e3d945078bb511da34ca101cc1323ae166406286830d5e37645078cf318322ed469989510aaa0b2419786891042207c3f389ab1b6618bc24680490405304e34184d31a4123b64768f3e97bf0d5c90c4811817e0de239ec2cf0cfa086418f865f027e304c7d4468585a232042fa8fd68c2b154432991810af515761a78655092a124c792448b83ee0c2e15c82388413183440842038eda04d418581bb04161cf435f855d09161b3a0f8c12104124ce410181f0818b24ec06285978d0646621eac65305a20b4c1ea90f284f309e45ef40c5818a46bc34285970d0a46bc062807d0c2a35fa2cbc3d10b2d185654591950c2a206c16983d48d0b448c34251b599ca17046744811869e197c0f982b9250216d414346858d5e1a0c5388f650d5e15d45da893b0d5e283c08486af0d0a031426c8d330d5e1a0c6798b7709061f348d88dd90aaa20428d8c2c9183146be6e1893b018a137c062893b09b215d41ddc6af176a334467992d3141d005600a879d0775465e2ba8ba30b822ea2891d12301892e366c585c11a6519a63338669171945ae1628b50a1c3405486f8f5f1e42438a66dd18716ee336a66ed0e121c6411c0318f5e94ff00740f4928a942b285453f4c23933e08da221c4430a4a33724a2c04312890f4e0e0812f05e50f0e09083571e2a0bcc1e983c31fad2fa6611835f17d1418686881f903d6418283bc49723d641da868c357079a0be408e8fd6a0c30d5c7678fd705e5401e05d81b085ef0b4417b4fa789be30e27a3c1df01263d1a3f9c2c90fe5163e1eb858e91ff3e9c14345c5821a3eda062cd830b8a03146c541f183e23e6a062cd8311fe03148cb44cb8c1a132a6ebd00721a123fe47f8d7e8487084c0eb82430b6d23fe49d81ab11fe465c8b588ff127646bc2ba86830d5e35d45da8a7115b232ec0498a0f20c205546eb8b3f967e30628d7c5bf11fe465c8cfc55f12d5465e2e38e20a3172b9c19a899aa2d701f42cb8a8b232a456e1e582d1190144966f282389baf144c2488e4f0a0e14e46eb48ff9bfa35fc47f81ab224923fe8ad88ff03f616fc449860921a245ac1a782f900b6049a8bfc129000145f672a8fb691ff360c8be81d922b6157c34185bf1aea1abc8bf88ff141d45fe1d383ad270e32ea8bed15b0b7e43441d385750d0635d43578687176a0b147db810b141d45ee2858d08a2e70eb465751718d6630fa8b7c0bb042e46e28adc6af22b532c61d68cb0a2b734cc2e38c96a213196c2c29108a2a30d641b5514d81da251a614c0bd0581199633386650d6e30a28a4c3a51f9544de14b8236a2531a0c275512781e6049a892c68309dd25ae1eb93868b2f07ec2cb457592d615d4891c683213b137c6904faf88323eba2c7c51b0b7e182468d933d0232163a759c493092a192a2bad09d1b163acc2ba496b8d0615d44b5911a96d7182c5b548ff866a23fa4b5c96b1bfb1a0c7b2496ba65e37f43578cf3066a25aa88fc51722e5410e120815f2085446e6ba92c71b0137f649d85751bfa362c2e291178d5e136464b509d8b8a360a6fec67f0b7e2bde10c8dfc8c9707f40f680328b2f01f42df85930b2e158e2b1856519010f261e4909c8b1f16fc932865b00fa163c328864b0c8a2bda885c65b0d1e158490a5109895e195a7d3cfa7051543a68ba80f2a1ab45d490a457d9e5615f285ec50b0d4942de727846b213507560ea85fca1672a5c9878e4ea13712442868d0901e2141a82ccd03063d2c364fc833516193f8632e86910922195a6aac04d0979343e280869b0cad340e167814301de0bca640c12319012bde60584bc8b57124482c45759c4217046c585751c42171c2d58d828aeb38842e08d8b1c42171c6c1807d1afe15d410c867d0d0645c484d8d748aeb15d43578cf28aeb38842e38d83127615d426f83350d5e33444b5ce09183115d6710896b12761a1c4d391d90aea137c4ee4575858e120c93e8575055525ae10c867d127601f46bf8af712d606ac6878a2322e2426a57bc1ab14b125ae6bf893b0356343c4b58a39058e2bdc26f8a5295ef0cd46d44337866e26cc19a8af6866f0cdc6aa4c81823600ca2d5c5bf0432320433e807d1a063f842d5864b0ca6159c2b580ed26864bdc54a81cb00ee08d444a8416a0b3197434890591791429608c8016a1370b3c010909b01de0c7a851cc35247142767e58af0a1373ea49654e4b8932392a635d1a303612ee621d85f896e32e74292852d18d52d5e15c92dd1e852bae6c18c9491a3186c30e80c88f2323445ab88d10f222ee2468caeb06be23445b84dd79bae435284cc1d304ad41b60838b088fe709043f945bb8cba16ea7b1c1010bea00ca745c14d02963a2a2adc0d50ab53d867b390f7203a3c848764f33817a06ba489cf331fde098480248ef91de) (q (ReplayFast.packedGroup 6 0x190c639854906fe197c1c6854f0a9a1684266860f08921b44732ce691ce239941408e6a9cc708dc3ec839098270d3c609822d05f201344ca4c13a1062ba423d861f0e320d3c7318c13138a2b940a7814d1cf20be417b84e7132a259401a85490186197c2a784cd0c1e11243974e7998262b943628ae921060d3c11581f904420e4463581ad014e399c345877c9ccf00047c7897d1f01398e8418ae908f6187c38c834f0d16139c60981ad138a398c36082f905ee1b143be896504ae014c11291610c9e0d3c17c854906fe197c16d854f0a9a0e340cb84cd0b42399c639860f08921b4606886d108ed398e609834f035a15243458ae921060dfc32f822b03f249341c8823d014e1df42a78ae5028e4a9c73187590c1e03443af84491e5911ee574834f09ce06b423d868d0c920bc417981f91b1a049c01783e511691b9676b8f050bc63bfa23dc4e7035a1b9494184e706fe1c64372881b08f61a2c1a781ad15d2420c16d877d0b62016436289651cf21de419f833b1cfa0bfc743c14d08023a6a17fc3fd1d360bfc77a4e79869e0dfc38c908309ce1b9440d8ae9035a1a2c3be85b100b2259411286c500a600d4609825705b63a1c2a681970b4231cc73c89a500d61a9a4d2c33f0ef61b7c4d24e7998e639e4733ce671cd235cc7384e87869e420c27386e510362ba40d6868b0efa16c402c89651cfb0adc1be4e7981a21a9a4b2c9d907211df6609834f0cbe029c093899505a603d48ba822b0cae1c463a483908dcb11ec273837f0e32304c1a781ad0a922ba432f82db05e6463c17c864f05a61b1411581f9045a49341c880a70a9e15340ba92a718e6183c22484050dca1de419f8e630eb20344380c75d12c91b963ad834f05e60b4c60982f9045605d4926822d0442463c362837f05b61d6419f91fb0f7e1c0223dc4e7069e0dfc38c8e7f15d20f94017812705f208ac2a68a890d8a0f7c609839b02ea1b741c981ad014e112420982db0dca1d6c23d87110efa0cfc20287599cfa398a372c779080a0cfc73180d11cfa1d6499092690dca052c01f93671d1d1b967438e890dca39e273ece7d02963a4c1548e9488f7139c38c8c1315d20d3c0d68e7f07ca00bc09382f904560e44053847a9cff016c02e82f888f70d3c1e987bf15d20f7c22481ad0826420c2a483e5006200bc54481270d8a1f64202870108f6398a380c6c50e0211ee068847a9cfb39f41548e7e9cc7398c0a5800092cb0ff474d89651e011c067318e690e023992758cc6b0721336688990c30bc6443a5e5cf0917963ac427a8cd8a20f33c4688852d1a8d43ce6c6807b02460be2243c403090d43a628980870aba4a3425e50b789721a161e38684841706ec99f820a9487138452184e120a33c9463e4487880a3bc2213c487084d290e5218fe999be1ac46794a43869e290c68683909487090c8418ae515721b145218f83941e364e35889fa8ad7194c1d245698ca615a42b58ae399020bca521cae3026a40141f78a4295c70fbc5d44a43a43a2b4238cc71909d522ae2a78a7c8f8b042447c471991561f144e28a4316de31bc63388f5021204d43e7871902a11f164558fe90f8a29644f4810921062ba46748ce50b8623e61d88f8311f11f164558fe90d8a2b8c3e28a31026a420c538861f14d2184480f47c591563fa457188f50f8a1dfc3e587eb069e420c57490510b7e1a34797864905e207646c98d3317462b3c0b88c06a0a3120c82883ef1a4d2b8e241908315d228145718a009fd3330466889dd0d8a2e1409a90830c3e39ec80f4fdb8c1a390a756cead192d109e66f8d230a5a109a243d12f090e109a4aac40512a93c963588c96989327cc2a245279892149c7924f8785e20bcc02c913c8a4f350426e84e309ca22ac5048d1f14d62eb46778ccd1a86149c4384f3f8762441c70c4f259caa37620f1c05b03c600bc0934e559caa3d42572ce110cf20b3c965834f044241620ffcae503fe20ee41d82f898270d3c15c8de703e6304c4ca4e5589b633bc64883ef210634da455c34f259600841678679151238440779192891f22ac7e5848e9c8b05cc0194e0b8abe17449c3428d8116021c14649ad8d22382a0f2c0d500dd045608a81e492bf0b0c89946858d0a0bca492c95f124a26b2706c11f023222aa07fc8451fd603fa58ad0e9024d14a672a852913b928767c38fdb14390a4e149821a83e307ec0f8456393fe21f42b18e0c8d0b195434243d58bb60f521e1c8910785230e34b88c291332c5468c41f1913222440f849238d1e248a6dcc3271b71380e34f8e449867124c619478d8d2e1a4c147878d051924b6258892c870b10141c24a89859e2a22298c19f0a611e2620287888a6700f42994827854e209a031c19f00c5345606d93529a07446498b4bdb8bae380a51acfe921a117a62e8919e85bf059c2f482de94530ff4876483b80b62652362c6c5028a0b4c51442439bce048c15c8a3510762f6c6c482429133224444c42099df6100487f4203840607cc34182090bae35fc6f382b9182628d40f98de70572304c2eb835517b626540d584ee9827014c0268d6104612f6e15c8de703e62f7c091883b1ac2036c05442b382ce3c641598258946b07cc51a8d8910774a040f982311bca01ec41d80bb1a2916d684d8441025e42da104c20303e6197c6bf8de722c20ae410485b50e6e) (ReplayFast.packedGroup 6 0x79e25c82f2837701c41a7824303ce144c25d92cb22c20be4290864f05a2048c53e870103760f1c8ad860e837712ec3ac8231056e1e7497d81e7048612ec9658521069e01c417c812322c20b4438081ad0eb208c415b879d10e208d494684e10726095c32986490d8a128c16d85bd0bbe15cc2b19103037625541c687431d9a43bc2278f6890e310d406441bb86fe06ec409c6af141e0cbc5da41bb83762baa3cec4bb00e245841a7824305f2048c32a92cb0a420b442b587008eb301c40f384bb09c20d3c965875907220a7c1be4759844a39ca39cc4051d891cd61fe8e9a86733a1c19c4569994632f42968ca6897701c425d824303ce01742b4459d843239722b4c513069e12e401082f30a42193c7eb90b714fa0f2c30744bb83ce01c42708e7300e2079c1a782430a260cfc94681fb0a2613841a784bb0d8a0cfc258812306fe197c16d85df1cfa07ac421822104561c042b483910a9a45a43a492a7074a183c2178aeb12aa16748838b788a4f27ac4fb852d142112ee0fd83bd8bbe088472e41e7869e01c43ac916105a20be4091824325961484380864f03ce456c25d83c72349079e1a780710eb2458416882f90246090c96585210e02095c32786c506fe197c16d84ed096e1a0c4db85270d4a420c574928d1d8208943078d010a82204c72a859d18fe35cc1c683fd1de906ee72a859d18fe1b440dd804103ce1cd439c877b0f3a0cec1808e9b089e0ef22cece551d0e16723accc4d048601c41a7865f09da149c0fd81f903d61d64115868d1c22190c32488430d8a0bcc38084b70d4a183c680914b102612e445a48138c3e1d0c4608b711e1a053481a475989da0d3c1c88ae518d5090e12180708a4f1a0c038837f1486149a3a1cead19211c067eb8ae28df311cc4e8447b89760f1c8508c80867f3c4c25e42a98a26455a038c34f0cbe11ec34780710552458417c86490ca6013489342a992f601c2140cb3d19521802038c28108f60d3c4be807125960bdc41d82391d820db42ef407183f611ec0fc81eb03e60f4c19f828112fa39e4347834f06fe197c27584e715ca3a442a4892307221f642a6854f0d1602bc609837d05360a8c4e287010bde449c03882a9164a1be47758ed31dde39bc74a8e968df31d643af87c316c50aa67348ec280e3035403886e10eba0aa43a188130292403c37c901e90273ecc37c8fc68e8705340a78e6685531d0c843907f05523d2a3a1c14d029e3e02380c10511de31645b68a4118aa21c462b43d387be0f941cd86051c9215b451085fe867f25f432f828109d607cc0fc834f0722304c23d84e7124602bc0f58e910d1615343478ae50fb21a0c0fd8e790bc20dfc4aa8e5506fa0a6c151833f07a63a1c63986d1164a033c3a185ef224e1c043ac474392aa3a1c72a80b507fa3c143a18ed6867f25541bf82db067e1de43ad829b054616744638b248b3b0cfc3bd86df067226945508d4e85ff181c7a142819cf211ec1a7837f05b60afc15c82b70b3a4b2c17b883b22c20be41b686550ca60b4c9298995006a014c4be821b046a177c34184e712460df42a786cd02ea002428185a118e60bfc5548ecd138a23bc2f68281122639b4735830516dd0a06639861705010bfe72a8955182a3a1c63f828105fe35cc4098ef4982b39544d282ff182925f684184ea8b3b13ac76588430456087452881eb03f207ec15b82b9057e39e423d868f069e0dfc32f90830d1a436c323864912460bcc1ef812701e20e342a786cd0b421a9428180c9116a494c4e28ecd11de17b42ce828118ee3bba140ce65089e3aac76b8ec905023bd22cec8b512fa1672766cb6d18be2f3c62c91ec8b3b31dc87b90f9212203542ce4c7798da316463b8c8f8b3e166c84a4c77a1da113c7b3497d916a05344be846d11de2db462c896692fb31dc79d8ffd12fa40d263bcc6d18b231dc2cd859f200131de817844f1e79316662f8c590a5a315a636cc8f18da14b463b4ecb84563844275441f842e107c06489f309813b0684189649d770f7c7f58978883f234410b841f1d4b10dc0644e919c22420c7314009801217ea5bcc3fd1e01204e4098b789a9f00f41808f3694430a7412749bd8bf617f4046816e937749cc17c49b78d1a19248b048df80b6449a46bc05b07c922a64e189c1137626e451089b690ff27044dc89b7222a26f2432d16105a2259242bc8df119e22a4432885710fe235a19ccd4f06721dec36f8aa108163d5a736d05f1e96098483f4b259dc23b9c736844f0b4e2c92734cec91cd23b347488ec11d2b097c7904e93a18e100476e4e6ba1ce3d7c77490df019a169c91f4df592ce37d480d8305212111ee23d84ea9cab1014735447b88f63952747c46925dd11ee894847a9d1300bc00f8126982b0ce46a787751d26305475245e39eae3dcc2f18f749cfb1a0c10185de88f711ec2754e79869e1b141678f869ce722d45754e5d869e0b3c33e905898ff0ff475d4b9d85460df25b8cb71173a397463f486990d236ca735c3fd1d91304e27381ad0a9e029c3a492a68e3300e401b80008da30ff4739447b869e304c346864905e649cc841847b15d23ab41a7837f0e32304c797868d0c920bc40fc82f3251a07ac708861f21b627143628127249a03c4731821d0da205347f3900d20020e34140902885130a2476546d1869e1a3432482f1249a)))) (q (q (ReplayFast.packedGroup 6 0x4c4115834f03d607e4421820d0e020a24274868d0c8a003c2e98fa901e203d40f981fb185e0874114810304d645548968417123235348428509071a3d447ae84272366389c25389670f9e28c45cd8b510e5a4642144c937001d083609881f9005e049c00781e789c63482099cc530dd6341c2918cf482634584007811d8c92378c690404d9b1a01ec02682f880e30a141478607181d003e007897b00e102d61fe902e80e3003c1a789ba801f0bdc0d5811d05ee4b4401092cb001e13bc708822b069e0634388400f823a169408e92c7023a0084038867f05ee4b4416785b125960bec1bf865f05b6173c00780890116021c046846109de1a0c70885a304420644953860f0bc202d447289551caa0cec3bb87750ef64c848f086df237e0ce42e581331dad01a63028008801f04742d882cf00e219fc17b92d10cbe173c010810325960bec0be84bf06fe0b6c830873d072633b448f856d249a187c27786831c22168c2df822b04420dcc18f8baf034e06440c392a702621324187860f0892003c3a18069067623ec3ba4069a19e3bcc87790f501a614ca007c61f06fe0b6c034833b1d26217442d81e7041a054400787af2402486a007c85d05123bac769800f1dd90a26713834901a61b645e391d11b2e4122106c7150fce0d8430a8621230e3d720f3c20d016901a63bb87750ef64c8493491d123c21b7c0f3806906920a243728a9f09310d26550849a80d30d240348289153e1b92034c06900d6025c24dc4010bc50d261a48499851246fc76d434980d201ac04b84011ee9079e21180b4823b0bdc0d5807105ee0474327834f05e604842778e1f05e20634115871083770234043883911de233a08ec843023a0bdc1a7906103e60ae40188bdf10c9047608e8ae905ee04740f884ee823b0bdc1a781bb05e60484038879d05ee0d3c0dd82f3023a048408b82f10a4201c432f81e70cee173c0c8818d16fa1dcc24c891f0cae11842b6860e83cf197c2ef8e4b20c106ee03887e90f3a16fc3f482d105a6194c324865503ce148417b8071069e197c830801f10ca076417684ef21060e441de835d1a0613441d381bb07be3aec5be845d0332055424d83490afe45921a4c2c30fca1dfc3588349183113461c889f3003e194c324865521e2134442485430a2210bc86048659d8213ba3f4c0710abb135c69041e78a4215740f3807104561e7670f84ee8eb345cc66341e785ee01c41a7851b02423c541798e7f03ce0f8c1cd82b7057e0b4c13c830f2075179e1d783b11555157617b83cd0c920d3c038852117be434417c84ef0d1a0afc15b90830b7e0b4492986530caa040c56080c909a211ac2378601074a0e9c2ae8f250935157624d91631ea223e47ae449b9a2e2b1c6028acb0fd2347a17bc55d00e219fc17b85e7069e134c544849b151d179e1a78071059e134c7c3455d8eb207cc17b8071069e0ef42ae82f30caa1924547455d85ee1e74290875900b20d3c1de807109b607ec0f585e70aba19ec547479d8f3a01c417b834f05e6192432a834f077a2a3a3cec75904560bdc0fd805900e2136c2698127005e0f947394759869e0be48b082f70c921954038874595822a3a34ac6950d221a4c347802324863a3a37cd0831a411b461a788648d0b101478742f780e20d3c17b92cb059e19fc69084d70bdb38447c3919285ef0bdc69080710cee1a341a7822b1d610bde690807109ae0d3c17c899500320bdc76085ad856e0afc8aa80c88ac70cfc45a455d8bbe398a23dc9cb0d6a274a1decac11c090cfe25c928486170ff42028ef4860336d44b84281805e0f92121c97b137501c60388243069e0a040d584e68503224485b8f14848701c40d5807105020d3c27392d10a36048478a824317be07c417992fd1a96193c1808a7d034e21e481d8877045631241c8428180e206ac27641e79122048434241bb8a3614741ef407180e20d3c0dd80df21e506ee038834f077a0cfc1de81bb00e207ec0f581e7108628fc010860508f5079e140834f00e20ef40f5830103ce08dc73f830b03761c042b6855d1cc645bc6c785ff06fa13022aec02f0d1e0d3c32f82cf0ac62252180ce7f011a0e6c38041e783f60c0403881bb05020ef410e85ad0d8a210c1a781eb1cfe1c040f3800d0ada00bc2ae8aeb04d617fc300869f1a1205d42438ba71026234c2028bca83cf0d3c4ab81e68b5b0ef403884b90041158e1898390877b0a0445a830115d50c2e0f9830a86030a040dd8071069e26dc346824303f207ac323864511fa3a443ac8700850306ec0388301077a0a0220fc5ad04610a0616e868f069e13b425c84b5124629f40d682f90042379c5458a3f261a07ac11587db072227cc14043bd860201c41a78563067f12e417c43398df227ea180c1bb00e21e7416e830106da177c1a7916105a20be409192cb10861c0432486550d1e13b425b8a7d06720e942f685bc867306b4112841e860306ec3ce82dd03f60ef42ef834f00e207ac0fc88430e0200bc2ae85990d8a08840f981bb0d1e0dfc16d84ed0a2629f40d690e9067e1b347948745074a17c46398aeb12aa1cd472a830106721b445bc81a301a22a123cec1bb00e20d3c2b192cb22c20be442186550ca60b4409187011d821d6615b82bf1d4a0e922b1c071069e08ac572839109c231aa25dc1ad11a1090e1a7868d0c92) (q (ReplayFast.packedGroup 6 0x2fc21846158caa194c1d286cb20c117e62fc82a1226d17e63138c29184517be24380b3149e25cc20285c71d163a822f1c22d0615174e462871b06ce2d145df45cba10636022d9c43b074916c62028efa883f107c11c45a38bbe003476c459d89ca3602293d35f199d13e64668b5b06c60d945a144f78c3e1d0c5549079217609847b8429384720a4c11a43d5887612741d243d38c0a25e451085f880e301c41dec13109ca0f02164cb8d1a8d0aee302913a853319443658f9a843742e4869825f1edd01c6121807083ff0ff487f40718786029c1bb81310cbe0f4c94081f31bce07fc32a864f0c920b444ca883b0206007c0298f330fc615342a783bd032e01c435282990a060aec37e93331afe0f5426d90830d1a086c2df82c91d9a23bc45443d58b6228321e9c3c3014e0ddc0988f330fc615342a784f905f20bcc0f581fb03f2195432482d302ea140c81883bd1b02420c346821b0c4e16fc29383d30b460ddc27b83d523cd13de05987ad149e13dc6124527a10604c426d865f05f207ec05383770a4e11d42ce85a38f221d0c4e28e5f205116761bb830b0e6a2554059814d0a67052c46e452786ee149c3c88ecd138a397c79a844f2041149e1bb830b0e6a2554164814b016513e61e183c115d2078c40d80a70fc604c4841821b15d23ccc1bb928d0d2a153c32f84f908ea118489a8f7f0462308c0fc868b224d13e6053813121063ccc26d865f0a9e0ddc94686950d4a1534053810315822ba479982c910361f8c10d8377251a1a5432f91350c1e27141188c2303f21a2c0939127267617bc4778ecc85930ddc164830a89ef1f1459944758d1e2ada1afc69121790b265278a15069e11d42a985791b460ec41648b7306be308223ac7ed0f9a3f4c61243d59cbe101474c43c3826213841e0c0a71b010df605d821a81c3197c0268de501c202ec038411d9fae1b7408e434f942a170c5274323805e1434187c43b1a11080e160903e8263029c61b411d8ca608347eb40f5849e0022053c34f023a06b4007865f01ea2a2c6f3802105f20bcc42181f90c9e192426c84f91fae06ac6f180a704060c3c19183c11a02118420c842902620d74299837d07a90c8e307854f0d490c3e32986490bae16cc27b8b9d043a0e42101c0f5069e047417c81f900420bcc0d5800f0c92378c42184f91fae0b4c32a8203087645ea101c3c30b4504c60d68475072103d608e81ab069e080c2e98a89004e04740d6813105da3e1c2938373019203d41918cd5001e4a6c0fd81d9020613642ce830f0b47333c5068a6f1a221f2460b430f8aea1abc7b28cdb1e560c3a191c11d0262080c2e581fb03e6183c1a782ed0ba63e1c293800f09b2167430f8323047a22aa191c13103f6174c1a78203001e2a2419185a28ba713e408e45cb826207ec0f9811d1246003c101929b05da0d3c0d684df09b22a247c3802701e2149c1b980c91c460f0c56b8a0d1972333c5378d3116ca33c22d8c8ef17ce292464e87c9194d0f0e1e1932e8b4708ac11484168a4f0e4410e8318840704740d5834f023a04c41018229072213e400784e506ba07e409380f501e2149c26c854d0a9e168c28183d48b4713642a6854f0a060df6883837c8a4f4cbc098811d09f207e409380f501e215342a7850307871abc60c8a711a261f24668437d999e2ecc7168a6e8407047409884f903f6003c101834f072207e41be829f046e17742eb85bf020606b426c86810efa248c1e1811d026207e427c8203069e0e4409382ed03e60df414f8237035a07ec00785d70bba1364340877d1246197c07a928d0e92195c2a78a7d0bde13447c3932f11de3802101c131045607e408e84f903f6080c00784d909ca1a04093802f0cbe149c20b83e7124645d430f8b0515de03ca293c00f09ca1a04093802f0cbe105c1f3892322ea031439180f2840704c40fc811d09f2049c007884309f207ec11584e5043a0adc0ec81ad0a9a153c064933b082e16dc1d3861b040637646678d11227234c227cc4df001d04c608e800f0cbe458432786490ca6137c0d5912700ee13e415c813089f30d3c360800f0dce1b421eac96d0a4e27dc4ce89df09f226a2098c34f0d820474436800f0cbe4584329865509be192432781ab224e01dc09888df07aa378c08181970a9a153c281886d023a06b415b80c9001e105c2eb85a30c3e11c420c8533160a37642d887fd0e2e3d9482284a68b6346f469485e48a672c746ec8f650d5e466c71091b3176a14cc60c45a3801e105c2df892307862c747b286af102638845628cba82631364007411d801e0d3c098811d05e513de329864922d912663658af0886315b44de81cb0c4d04c6007813105134a6c690420d886225e2098c289026207cc29081eb093207e41068511093e10d60cb849a841b0a2424c8121026207cc29081eb1d9e10d41068103069e003c27485dd1bc6398c323864508220e9420c84f68a6715543f944f7884e3d7427b8cfb0a471ac468944d18822103c11b449ba152140a24cc20d069e3ac221ac00f0ba634821e1ccb91a6234ec7818cce86930ecc667430f9a7a2dec699420d8512210c098820d0ee6003c1e182bf056e08ac274868d0c8e0c3c28880c9032e10d4283430f826208ac007820d07860a24274868d0d8a08748a5929f084e37d417bcbb50d622e82106c2890702) (ReplayFast.packedGroup 6 0x2eda104c0711abd07c632f889505e907364dc8f7713810516028807a809b0ef4026411d841212f40f581f90531013605391a70b9604c4053804d06aa0d5c35186a104860bbc0fd81f9041a07c408e81cd07be0f94017839b09b6086c1bb8145056649d423241cd814e172c12181fb03e20474098820d09b6086c1bb81cc83e3029c026837704860d542e5865f0d2e07ec0fc82eb041a07c40988d8109b6086c0e641f18b9e07c41ef420d848607ec2e58131014e0834270811d8c3e35fc1bb811c841b04c4026824305de134c2e580a70d460d540f581f9041a0bac0fd83570d42048414c84e1052603841529275028e04045529144854b00342ef8377028e17bc2d8420d802e13841064243826201341aa83570d420f045748243054a0bd416882d309c20f7c176927500a23fac8a242ed814e172c1e08ae90262136c15282f509c2086c1bb82d3028a0aca152c1310782090c574804d06ae078e27081e2848704c41e084db15d2172c053804d06ee0d541ab86a30d2e1a8432f82a50c3e090c17a82090caa1924169821b0d1a42641769275044e037c8a986cd02ea3ccc00f8469210a1bac3ac83b118490bb612182f505a604c41e084db009a051405385cb15d21a8c104821b06ee0ace0bd91e6854b172c053804d06aa0d5c350824305ea194c16882938fc603d2121c13107822ba42e580a709c249cc1bb84db0616086e5278a15069e13e45d285d2841b35fc4a642099e3a0bd2101ca4f076213e20f9c1f306ce0d945dd41f396820d8c5ac41f187ca191410641cd8bc607fa090c3e325fa3fac2b685f2823b25cc2d140e182de10c404589bc80e3111496f90b280d7031c05e800905820734118404d8b9604c403880a706ee04746bf861f00d6418402684e512e62c1445188cb109a0cac873404d80e204c428b806b20c2427c0818029003236941a28891016e04740538d7f06ee172c02680e115d2136c8ff83e504060484159830b03750486475860e81c30d1430f837712e62c14104884c80d7029c098859d023a04c4038865f03e22ba4035849d06be03846f3860f085e15348f840e1814e172c08e81f115d204c426d806b020601c40908203093a00bc0a2869100620ddc121825b250207cc159864907be038410d91e68407293c50a87910b86080a10dc18d0a9a086a121c11d03e22ba4098865f00d60d7c038849d0c1e10bc0c388ba84070a4c4af83a480d704c40f88ae9005e0474038851700d6379c179903b0c9e47fc307845908ba15aa0bdce5f193101ae09881f109b62ba408e80a70b9601c40818121048601ac1e681d90526080c0179189028a0ddc8f3861f02fa18540c6854d0d8a08243a181ff0736101c0bd42098412439a101c071026207c403580a706ee136c12185cb023a2ba4940810302420f340ec82930e7e47fc307822b0062095c30f8221054a00ac2a6882b085211c2035c13100e207c426d8243024200bc0a28ae90062172c08e80a706ee0b0c32482ed0d1a16fc17c82b30dba46240d48203018e151c1d291e70b42187c0be86c5031a13dc639830b07360bc40bd814d00d6408c27a8fde82f73bdc74c8ea91ce203ac031406b80d60534970817b102d0e9627c8a4f142a174c788879085f304c40f880710c9e47fc16184db04860484081802f028a2ba408e80a70b961b94307818d0a9a096c8f383df014e0ddc10d42f18b42405482380eb19b9086e30f830b21c21d0c104d029029a3bf20f8c5cb023a187c03880a71afe0ddc09889730b4607c40fd82f905e21954324874509d5047605383770b9604c4038868f023a0f3417981d903f6040c08b8121078247fc26d84e50c0a05141ef829304124184044808d016e1b2c425804d1c0612a2104c071023a0bcc0908131078213941e681fb0d1e47fc30283df0ada0f5409883c109b613942e58071023a0f34940856d014e07640fd82f30206048434791ff052618141ef8117028a07e41bb865f087614dc34685eb0c8e0e9421b85f10412090c2a3830b23ce1cb436291010b3631b2104c3df03b218544bb887f043608a41044615a04e43940a692731df510ee272860507be136c0ec85bf045a10ec254830b10fd12a60c6854d0d8a0c2c4778c5888771a3c34583a0852713e45278791076212a208ec0710b96194c3659061003e04c428b829303e607ec391811d08760f0427284e107be185229bc279015603643734293852601c42e586530d96418400f82c30d1e04c405382f917be040c1e08cb515d247fc272811d07be18542f886e5048613941ef8cb506ee0c2c554818d0a6e1cb64a08c828a6f42d483a82611ed50a4e03885cb0ca61b2c830801f0c9204c428b85370e4601c409884db0b96194c3659061003e0b4434785170cbe13641498f1f0bbd1c8e17681f305a604741bed18921810a4e149900306fa01322f5c5cb014e17aa2e5c0a70b9514de29b90768e3704c4053871189b63602380c0c706f517e66218d228bd717ac02685f88dfb334473d8ccc8dd7440485a90fd0f62425a159c1f305651b9e05d8c228ad719542b546e5949e13e450a85d30aa6120c3378dac83ff100c0ff46d183f60db22bec56d041b1b7410644a9949e13e450a85d30906154c2be84a88ab700ec2ad46c5a04a3be40a690e28be725c406380f48bd702ec05e86268863187c0b785f30bd6))) (q (ReplayFast.packedGroup 6 0x123c794456b818e16522b1c2211ac114e605e8e288a6f05f44ae43218d5e0c8466445058c5e009469c44f7835a1b32250cf6505b60ecc2bf87ef0ed61282262c3a7002d01c624884df05ea01c41de44b3a3ae0a92254c65d0d1e181c15444a191160ba224fc10d11b112766dd853c89330ecc2bf432194ce0c84595448f8112023428244678cca1a22228c539087221da1ead38106da442c1ea443b89064a4221ac48925210de60638378859f0b3c6bf4431892210d454b44298ca2383499c42cf891a0b3a210cb3f0bf10b3e49d832309be0b3a1eac3dd0796123a1e0c44508e10706248850d03823f821d2c51b0036047c81d43238d0626ac19183c107490f0e33e85d115ed0f062e882191bad0e963418d21074a0b3e191804d059e4cbc341911b1eca14a419a830a877b0bd454b43a5809a0b3c2698c270d5e283c5388b3918320cd483643a3a3ea2c4a1d0c67f16ea04fc47b437d9b12491418d436386a60df21abc35313590d163418d751eca14a4185432fa3160ca4197898686471a0c1918d2086570ae411e43238b2e0bca190c10d061718b4783868885eb14fc2da42f3859e0bc602691d70d061abc6ba8a71176a0ca434488210ec636e499741c18382126a177c7b715410bb62e9879107de2852175ca81142e2a346f6897685a72fd460683ef17ad0b46262862b15890a9635782a4859f16fc72c80c4854b33445628e0085474a84228824f018e36d213cc68f1e4d048e5e0812283f302bc00d817483e3159c2de41e38a1e29d2098c0931971048e0e48320823b1dc4860405580aa09e208bc513214d029e55f8093194501ae21988e880a716fc63c80c4809b172c1e0804d014e35aa026c3c100a60d5c02682cf0cf2312c36081170239014e098804d024601ac02983c102374a6c273406b878219e41678ae900d6046c91c821105a607e4360412380a60f040268679026201ac8c786a10d464a6c85081f109cd014e09883c1009a19e4574806b0cbe139434684e102460a8c0f182f50d22088458a86c100a60a66350913a82470f0433c868d059e2ba432f918f14be1a5c1108345024504c6098806b009a169405383c10cf2181457484e50d1a16fc27082d105320bd40908551234e040c1b18d6d184909ce27083e48317127c2178709031636fa035c06b06ae029c02682cf18961b0408b83c11ad6048a0fcc2211c2107ae05b807a824719e408ec68d044248e2035c3bd00d6013416780a7078219e40f5811d02460bd410a81f9054a1b020fcc6a306f229e454941eb809a0f0433c8ae900d61a44167865f04e607ac1d082eb03f22c52175c65f00d61a4402683c10cf20b3c13981eb07422ba405382ed0422085474485710cae0de44a3837483d7013433c82cf014e463c52f86a303d607e47088221074a0c7c8558303074509ce02683c100d609cc17882f305de0baa179c2f1009a19e416785a5014e1b0417686a1042a04841bc831d01de0bca178c04d0922214c191811b1f520c2a139c06b009a0b3c1e08679014e463c52f86a303d607e47088221074a0c7c18d83031ac609cc7148d9d0a0507ee336866b19c5048e32f804d059e240c24b8691231e297c35181eb03f6048c86a8f7f1a11048e026918f0d46368452f81f90cfe0b3c053865f065634fc10a813f06f22a4a08ec04d0cfe01ac34882cf0cbe214c08e811b02460bc41d0411d809a04740f843a5893e20445e242f190a6143402682f1061501c603892fd22f50bd602682cf05da0c7c1778f8680d71c6c03541f1859e463c52f86970d4607ac0fd81f903e101ae1e1806b009a0f0414c82a38cf22ba4167865f10363a2425085710cae1a5c17586c08533013416780a714be0f0433c8e1104420c6c3f1837880d70134035929b078101ae14c806b009a0a8c17783c105d719e416785ec854b088434642a3809a0a6403582cf014e13ac33c82ed042a2f4c92e4299809a029c167918f14be07e46c086a11c2219e4110831b04e60de406382a3137a10842fe406b80d60134053929b1f4d01ae08e8123014e013408d82f502de1694035868f059e197c17581eb0532195c02686790bbe048c15283a519290bae347804d059e169432f86c10d420484851867905d50486108821501e9047602685a500d6463c52f86a10d4607ac0fc812102390d261a48cb887a730fc35c8d16861f0c3c01943cd8ca215b41f184bc874316d41d0909a874b454c2b1436394ca301c6638d050f9228021aac4df00190ce619c89c480d70b3c0fd8a5f258a1b443ef856100b64e0435083cd014e4a1418583cb19020c0405e807b00d50d3e01d826c85a7197c091811b05a50d168ba90a2865707e40f5868f059e029c32f867f09320c7c18d856d027e20447d4430f893e16ca176c2cf079a0bb2185ca5f0236048c0b782cf079a029c2488323190208440eb824d06f22e5a179c37905e50be64de808b02de2ee401942f590221b2c179c14324c50bb6167831b014e297c61e82ec85e307ac24f830f1f510bb618f8e5104610b4e35186970d420b4c2b880330cae12cc23341f191da005c855917503e10bae2ef900285a70f1c1d0871e85a30b3c32f88a108660bd40f583d30ca2191496b89910606498c68181368567137c6c142a5814e35fa149ccb1190d090e487843312e1086e81684011d3d083667a8a11026a) (q (ReplayFast.packedGroup 6 0x19741bf866505f6401c8aa932301ea03b49318221044e24145e987410196109c16682d303ba2c82169cfa3029e3afa0eec2e103be07747dc89b51f610b3619e87770ef649a436f8b21059a3e8c8f28ebe859b0b840ef81e10132000213cc11f1a4219e437584d70be638442df929b210615cc1dd835d06e60e34258838b22aa06c43a080df059a2f8c17f823b03b20b4c2a982791a390b4e026857b16421f943bf8d7117ca3012166c3730c4e15041ae85bf009a2cf42b6869f05a62f4c29f833f087e35dc94a8221059a0ce4477853318b90b365b889f91d0e23bc6de8ab1059a2ab2169c49305a612f2249c651092635da169c3a71b6a18042a885790fca1dfc3d8870d05a62cfc0af86b114c512c628681c10dba04bc0ba801b07991256286877303810eee26b8e1121061e8c1dd8215044a13048aa87910ad90eee26b8774823f1a3c69086790dd6135c70885bf2536420c026857306a6146c79881a70eae0ab41b980c90776150424a8539023e1c7c258822702de09e463e89fb0a673a1c5bc42798d6234f467983ef192d05be5b889f90e6a3a1c299411f89ae0ab428d86790cba4ce408f811902de0c3413c4539a5fa367c526903a877717cc59e835d0d1e19740268573092210c42d583bb0a720e9c57a874502aa0c3432b85510f6f15e43dac7e50efe1ec6590820705a50ab61a98e11055a1dd23d6c53f186515b631381d5087e00c42b680f48b5b16b437a479d8b5a13023cdcb3723422d2a3c8c3bb0632498c09044958a3646dc0a18bd3092a436499c477d857e16f646885bc8eeb480c58947738ca24a543b8d2e7093517d661985f503951d1e24a84af09621d1a3a8cf0d20fa40d482e90dd01a6402a1e3cdbd029a22fa0c5c4911286062c24d83c71c891d1e00b80a3207519a603d86688b3b181422fc0bd085a117a21bc143035a10dc0644389856e0e2411280ed01e910de1b98fe486c71a3c32881210e3d05be0d3929b00f6135c33c85f31f3601343ab82051e6208c41b18ebd267204640b78033086e16721b1c8d525fa0d8a3a2c94904611cf634782d5042207240e98d848e5b154c7ac471ba3ce1c2638483310e591c2638d870907de3072396c71b0e120fbc57d4723938a27a41f78a048e3f19e432c842f8ca2195485143bba5ce1b720c5ca97092214344a18119006610bc0c585070776118238dcb11066230aa187ca97023e04640b7830e8dd736046b58d810cf201343758c3709ca1a343f085bf23ce1c6c2a98dd10662042c60e8c2b0762120c6bc471ba3ce1c266228331165d1bae6c08c3709c23092343c2d701de1a1a373d1c5166d1b965688ce919162cbc0ef8f3e8dbb143436046d18c0a146424889910866441422f46c58bae2272360c49109351a5e35786148d0f08647f14669842a08c2332c04d0b9d0a2e04580870515193e32e81f503b215ec26285512655192610a89c88c5702841d244c583b207a40fa84c50afd0ad61a880c9056a4b3230ac84f066a2232168d24505a112a6117822d1e310b4610c867d05a10aa6306821916ae08b42cc82b905f6197427684a905521e8c8e0823d0ea21d1c53d879b2686035c542819f15d907c63da88d103e117f60c685628bf3022c45e45f3805a0b5410892388bdf0bac6bf45ed85d630ea247c51123d6123a2f1c90f1d79090e3028242813b027403d45c788c2063471a447f9f7e3ecc7d58fc11f8e035c1cb43bb8a3a1174835432f865e3f740d1904a865f066c0cf901a85e3338423442eb8d0634840d582b39afe013434182eb05e2171c06282b31a420d4412d86050d1e0dfc22485490a2a12a435281290a520ae46ca80d705624acc23f42b392760bc42e382b305e21abc538832f16722b646898f4119a10cbe06282eb15aa0eec59c42eb809a380417586870d06348499685cb05d60c840ec86830d5e2ed47fa87690f9a3dec2f18f6485d735fc19786af1b860bac49d44a1858e45aa175c2eb0642076434184a08bd7496c7fa435b94aa0d6a255c3b30955179e083866716110c866bf82a5854a24ea09ec2b9027a08c2152c32125960a942e7cdc3066a4cba2c8c9cd13ae0eb44e041cd8b220732152c2a50b9d0b465b491f502850a961528321059e1a0c168830b89be12ca168c32125961e546e186af1c02466c7a38a70854b0c2c190857525960b4415c84d9054a127e2eb9110854b309c15242d1893e0b42185c3210aea4b2c1678683061612ce15c87a3035a12cc7ff823089670ae41d5807b05fe0a1400e924486170b4416783df02521abc4458f9d1f7e0c2c0ef85e7154d0b463578b0b1602289c168898a8643013419084b30b9e178e2e382b2896712cc1dd8dc2896712cc2e7c2cf1c4112ce19085c7222d0c86167832109a601342e789810cd2496c25945cf86420bae02682eb0952172c19791d70d1220843f387630bc618bc2f584df0b9d17ae4e88b7f1b72291a2f1ca0914d636e45d642eb865e475c6e190c9065e1d8c4d082ea8b9f0ebc6c145cb809a370a24fc6af19a232ec5388ad90766127a190c04d065e0c82259ca0114ca2ca46dc8ba286430b3c02684b306410f5634783d48ad7180c2b545b58d46230a0b2c08102c916ce8e08a368b4b30cc7b145a38d1e385a2cec1191259165e0268bc880db0114036438583460e121cbc397137d16563488d0e891f) (ReplayFast.packedGroup 6 0xd4415c87a3035a153c2a691fd0c3e491404f832b11fe09e413381290a5215cc1ef861f01461bf43a183b11f6a3f347308f88814715cc1ef89411fa101ce00286eb09c20134034c52900bf138470885bf09b64a6c841804d00d2017c051805f00e6043c39186e50aa62d2c51c8c110f8a2f5a087c1df01472cc447c8afa80e71c8c50b8aa90f8a2b4a012c67909b617cc70890830cb2043c012406989c20134094867909b617cc70885bf2536420c32c857300be01a41159253021e0f7c03980dd0002046c0518f9f07662bf208dc1df04c22bf41d98fac821f1454302838908e901a602690832536136c70885bf09c2017c0948573004a0f7c03480a315fa0ecc78540a3814618c431988a481472d2c2fb8bcf17c20fbc5ee4069a10638442df80730cf217cc02681d903be2bf41d985f7150e154459e84c100d101ce55785f70aa62b42034c6790be6420c09080f506e61dd2012c6590a2a009423a405f95662c1c0ef805f1696154c665405f97a22fb41f78bea804b136c35186790be64a6c026859d086e06b400d80c9040a19a2002cd2100be1bac002811f21064a6c708861f0b7e027c0a68f5d128212b43e587eb0c5e009469b405f9a42047c841929b1c22017c08f80050dd604f41a990832536384428e80690206046c33c865906fe0134332857305f62c847ae82e10216043c19e877b0dbe01cc2f18225045608bc3a786a521aa40ec051845908ba0e34076831b178a4522039c04d1642147470885bf034e420c30f929b0cb215cc1a9839106e62ae411e897701924354487903b25d6053c1d8874317ae270c03982411db5053e29e87ed0f9a38ac4fa40698b7e0134034413d8dd6047c002820902de3484026929b1c22046c3d185bf06e64554064874101be04f40ec8529029d05be37c8d21009a4a6c70885bf02dd0826002811f0dd634840269083253638442df861f013e05be294806996423d7403484ad0f961fac282862f0a7a1ac4564409f86a20ae43d1832b0c1a3db4212809f101901a603483b10aaa154c64440058dd6001408f8d210d1e1964841929b1c223cc42df805f0c0e1bc417f81d9029a053e7ae89411e15017e2df804d00be05360268b211eba042c19c405f96423d744a084ad0f961fac29e802515a10016690814d00be125c375867f0cb2420c708873d000a181c3d1837322aa1d0437d82ff03ea088417c813785ae49b2002c5730dd6053402f9083092e19fc32c873d026e047c94d83df009a04a40a78d03128214a425f8fad0bc20dfc3ca838d036200047da80cb01be097c1b48e85002600143c4414f892e19fc32c873d21061e7480380f524c616b453c4137892e143c4c882430eae29e49318b3d026d038620288dc80bf017c690406996423d741d88bd71696077c554405f8dd64a6c841811f009a04a41bf8573200e455402f851f07be1d5c2b682670f3a0e342a191bb128214a47da8f931f9a067c35e405f8dd6420c80391550c4e38442df8659029a1a3c08f86051c92053c1c692a70a8606c43a08a9501be017c51582fe80bf181480391550c4e013409481d508a601a42a8856f01c2017c0ec857b16423d743f687ef0f9a1dac2948ee280d3181403481211b1e08c20a7c6eb2536420c8aa8e110b7e047c1bf804d0cca0bec3d185ad1d7a401c8aa86271c92181422481290bc215cc0d887410196037c23483a707ca40dc00e8035049e03d42a885290002202404c86e90ef20cf419d85791ff63d720a6c11f023613a208fc6eb009a15cc32e8d2121064a6c708867909ae16fc2f9811f04120d74922821b029a143424886dd02aa16cc1ab860f0572065c0c482850f6a13120a6c6eb1a42420c94d821b0412135c2a0811f0c3e0dcc0a781a701920f0428d835302fa19e42f9865d06fe15cc1c6823d04f216ec307825b0c5601ec00b8737084e0ce40a68f011dca251473b414d829a3cec4119012829f1bac1048d2109ae047c2a085730436420c30f86790be649141b98e110b7e4a6c32e804d071a45540d88741047a037c13c816f26960a142b1864f03b20c7c3f782c30ed62c8417384270672053c0a58e9e82df187c1c6823d0a82197430792a7096a12dc0b7833906221d0c2028b788437348426b811f0cf217cc841865d0ae6146410d849103160b4e2d986dc843714643758d210cf2135c2f9811f04120dcc94d908305a60d4c0d387470192069c4a1807b0a82187c2f992450cba0dfc332857305f60e3411e886704f2165c3a2830d0cae45d42b891890bea0e7c5d784270c3e1d443a1821b05ea066c19f814d1d7e3b9440e8e76867f0cf48fd8b4e85eb415c2008eae85a7047c3758d212106082426b86790be64a6c2b991bb059b01343d6861f06e619741c691550e8208f4999846104f20f6425788d51f961692104c6eb1a42135c156811f253601342b981dd059a143424882f504120ef2166cd210dd615cc08f81dd09ae197433c85f30f46095c156915525de1e54763929b0d2a420c2a08e1106fe15cc17d877523763af4110822704f216842a0861f084e1d443a184050d7a3b9213cc14322ea251a0eec4d7055a19e42f99083009a1eb42b881c1055a401c8aa8ebd0e82152c1c8411f823e1a3c69086790dd6135c2f98e11210609e428c92cf0c0a3d541c4836307161b442a08605009a112434785e10be6))))) (q (q (q (ReplayFast.packedGroup 6 0xd041898369a54e16343a24341800a04c40609381017e18a405b8905141601f40138b97054b0a9434288d30b622c143568614854b022c5ae858b044a0a9218ec005026203049c080bf0c52282c03e831d0bb60d0426f81ab107e3f6434b8b04868303042a284e9067f176c1fd807d011a021c045885307a204f47be9113221e430c88680d1072d0c7609880bf016e0304482831d004e48e40028a0b09da13ac0d58019016e01ec05f80c1120a022c5ae938110fa214c42b838d054a088488488b4854b021c04582a5109a0f1c43a4005826200144974131809a04c2188cb050c3e2b5c5378c171bb2410c688427b8cb6062a0ebc6b114e104f658681328263075c09e84db233204c40eb8711027904c60eb813d09b604c40028311029f053c19d420183ee0b3a0a7c1f7122a182c5ab8b5d0422085412c865b0d1e158413d8201079104f609881d7027a0cfc0a78c38867f0cfc0fb82a90bb607bc3248340867f182c0fb8b57042a084415c8b5d257e13bc0fb83d506810cde5158284826f19fc09b41d782620cfc0eb84e5066e07dc95185db03de19241a08d80866f0cfc0eb84e5000a0c420ebc33f0262075c50583370a2e07ec6c043378262075c19b833f1416360419dc60b06a20ae45ae88370f4606b453f870704f6491219bc33f03ae04c428a81fb14160be619b86e683f7182c0fb865b16ba2d5c8ac915683af075c19f8131000a0c4400284e12106153c3ab833b03f60be4594434184b22d72188c3111a610cfe1a0833f141630e21abc54107810d0619f800507a50cfe1448131057204f40fb8b5d257e13b2098c5cf02610c46594833514010bd632692a706e90b9e30e8f388413050c1ba898c82df15840b7836c826304c41048a0b1b01082609881d7800a45c4104413184360b9c17a81218356136c1e184d3131204a40eb8a6f074204c4000834103f22c1430f8d1102423e5a098c13115ad075e0d583c309a604a426d8989074200cc582861f23763e5c6888a6f0243057c60b40338a2a18240d5856122161674090857d0066192c16a81d71d7a08c43c98b9685eb086c17384db06210b9e10d82e7067e099e26f826703560372133c5db0cb6099a06ed29b131204a42ed834705ea2b6c5398cbd0126000493a80dd1f9208e217ac5db068e4a6c675835719e2283459b8d3b199e305c17a8d4086af4a6c4c481290682000456b813114dd0d1e30483cf210244ea19fc2e725360c4219ec68f0c06447a188c0051a610b9e173830b94160f0c64a8cf107de34ea173c00516520b9c185821b000a2b3c0d5890906210cee6438ce707de34aa188cc8319ca331c5328759195e120c431430b843606ac00282e7043634c40029083004a0c2c6738cc914ce30245018d2b1a5e120c6d588f4861707ec17ccce51402331c6938c071a5a0bd66f784830ab23142173c21b000a138469842a9988e1f7c88583c50c95099e33e8bdb0432157c8448c692145090e2b080088437053c69040338afa00cc32583db06d908265958a03066231020f0c67909ae17cc38f820521ae414a0ddc67909ae16ac2f9820511c60e920c5c51d14e905be85f80f482b71ac463e8d1d07de337a0a7c005029b282c8b2413d800a459208fcfeb08c9046e7c5857e81c30ec449040a38d62283a039c51b06ae062c30740419fe641ea002c665000a253403984e5008201343f084db0e35010600280c1017e02dc0158027003201342b982fb21064a6c03d80730356136c2708125120a0f9441f80e10c46010404f80a2808302fc06086230ae6021c000801900560f9403e802901120814020811b023e1d0c47c86fc823f3a340668f971f1e1bdc746411b80fa24cc43788b70e5a2cc2070c0b7003201ec44380a381c206ea039c00512a60014358892680c3153c3ab40058dd600140d580730dd6001433280a300c1043e0af8206814701342678a6f0f46305c0268d7506ba0ae41a8810f1bb2046c7b280a3147a40243b483a70e5606140478a330691028e1a882b90f460d740268d75182e29bc087811b1eca04a46ec85550ae607640f0811f0c1a0a1c0518d8909b22d5a08fcdd9009a35d416382b904b612cc1fd849f160a187c1a38fbb0476387414283ab1d19046e6ec8555182e01346ba85730a26046c0ec81e903ea28f45a58f9b0ece1fac6be83a7097a137c09286870019046e26987a30572046c888849f055212ca08dc351160a056c265830a821f181c0878a3d03b20a3c143808f047606143938d70821f1d843b4877f0e5635c40c2823b011e2f8a051c28f050e023c11d8d710f061e1c38b872b030a2ddc52d406180e601343328061099e35d456b81df1bb2305c51e82410ece1d843ff877f225635c43548d4680c301cc0268665099e0134375800500e635d43328ad700c23d94051867d0432159c8b681df15d60ec46a88c1681470134332810f1eca35d456b81df0ae6028c1648c171a7628f416385530cd61dac31b848309b233c2087c04d0cca043a030c04d1aea2b5c0ef868f023619f410c856726ae0b0c17387670fd601842df85b880c31a3c33e82190ace4d5c32a865d186a134c2f9804d0afe0e9c4c6853f181601843be82308237137c026810f8ae60034051cc171a76154c3cd4073800a1bac0d58679000a136c2f986eb09c24a6c841865906fe01342b9807304b6) (q (ReplayFast.packedGroup 6 0x1c602f838d026219f42f98219004a06b401185990462056c0f882d103ea096c1c581ab06fe001417d84eb0a9e15349be84cb1f36094476a8071237631cc0dd8fe3065e0b5c3c781c1215e3b4c8568385200907065d591ad210d06ee5e9814325fa313a0adc38d035a46e41029319003601640ad41778036056e0a18bb1131a13aa098c02500be06b4011838d0262177c8dc413180be00940d68023026237944bd807b00a2089c6e6838d000a153400690cd20e63d9c1318f608263008c00285df090e2baa05fc2310286027e016801b040901ce82687052161017e01184eb0cba00940d6854d00e6017c33e8219229a2da2039d27300f62bd400d820880bf1e8c011800500be0e3c2ef800d21ca43dc0d28073063208d4617814280e73bc406a834d043a42c48398d0b00762b0c136405f804a1e8c0d581ad00460dfc00280358bbe003487290cd237208e487b8ef101a60d346fb81a5216220cc04191ac804b13b4011c6791c22420c2f9807303561384012861f0046491402f82b9013e06b42a7854d056a00d4975822d050900d61ef86790cb209e409485bf000a00d438f82310b66076428180be820b364423f40bf8c3e25542388743192204c420c8868806b187c00282fb0ac602a44aa801b006a1d0c0ba901f1de63f1c867904f01a6483202fc0250cf21964841802304f217cc9228073035613840948e11000a017c975822f044e1c7c2d98c730a523ecc2a7854d254e2bd4197860f0892394c034c3fd1f7d017e01286790cb2420c011827900e606ac1b990830c3e13840948659000a153c0d6854d254e0324238860f08aa25543a1805f203e3bcc0a48fc6804719e401287a300e6420c0d584e11c2219641d185f304ae04a41bf80050442089426086f504f20bd42d985290045009603981ab017e0dcc2708061004a0f7c0948005020a01a44848fbf07fa04c2034c4e100d1017e270896112fe27044dc810d00bd041628581ad0a9a032421c8104826331944848c7515f21f445ea40bf89c206ac70881ad0f4600941ef80ad0eea089c3d185e109c204a48418e1106fe001410a8221044a0d3426086f50a9a00241b189551daa498c05f92e70a06008c50e888b18c614b463040738cf2420c7088659000a139c098835d06e601cc38f815b0b76146c0d380c903ba05dc30f8279063e0b0c0dd82b9013e08c40ec81c10d8210c40aa83a703c207648b2800522822c820f0cb31173230420e0c61f06ae25542a0861f0e862dc487c41bb9c22139c28d81a703ba0d4c0dd874482ef0d4c273860703760e34118415b80e604c42738e110b7e19e48418005092a05dc30f81c1013e450c0ad41c182620e34098807302ee450c0e041dd80f6104c6aa41c18cf2420c27384951c2216fc002823103c214640ad417789ce19e424a854106e6420c002817705721d5c8aa8741228612d43138ed512aa2dc48488eef0f0a43e20bbc4e70cf20dcc2f99083167a05dc1c69143046105de33c85f303c2081434f801b0012194c91c40738262139c70886790be6420c32c830d044e088411281770b76146c0e0861f06fa01cc04f82850bfa02847fc407386fa187c2dd83530a360dfc00280730c1e15043a386571efe109c77790cb01a6086a0e0c353034e139c33c85f306fe00142f08f310c0e2cf40e08fe1061e15441d3916509ce146c360815506ba38442df90830f6d0706273851b0a8214e44aa8b712196035c05f4177a2aa19e432c908302623844112822109ce05dc0e0849105a507060988e11044e08841128679210605dc2f984e70b7e00148dd82cd02b505de1b981770e820bfa0bbc5e106e6032406585450cf217cc1bf8005167a02fc273838b26ba12c421341319c2204c41138774826305dc098877482b745940ad81c1074e32144aa85530e8631c463d8c5f17b2291420e8c9282630ab43d184e71c2216fc841837f000a0d3411082250262187c0ee83810f2a21dc76a821b16e225541d381c08437389c05f41c1a2ca056c28287e50fa610820bbc775055a139c33c85f3210645540988f7f03ba07049774131842a420c1568e11044a45543138381098208843d1834d09ce0dfc00285e10f2217ec9318d570196109c05fd0cb215e091c83840239f7a3eac7c883430e1d001609880bf000a0234011868f0182086c3148177047904f619988a6800b013409e8131000a282c41a413d827a086e098800521124e0406080bf0c4904f60268131011200140458b5d141604f410d924f03564e0434b808b01120c42152ca0b1a4104f609880c1000a282c9c080bf004e0064314833f026200149c0808b16ba030405f8629063a1954505813d000a282c275813101820c7432a8089011a001450584ed1176151c0d58019016e01ec9c080bf120a022c5ae865b10fa144c4c68857054a0c341b442a5800a04c40609381017e18a405b8905141601f41528318863b04c4060800514164e0405f8027003218a418e833f8256049442981ab0a820cfc276431d800a282c098808b16ba4e0406080bf0c520c743238341027b176c09e84df0356373c06e413d817e02dc060890500fa023404580890a8a142409e90331faa33640a588468683001450584eb0262030418e8647011202340028a0b09da22ec2a381ab003202dc03d9381017e24140458b5d0cb621f4289898d10ae) (ReplayFast.packedGroup 6 0x22076c987064a26ca060c4ff0fb902d625c8ce080e7100c05a405fa6b60bf472d403599fe166c49c87a705d61fd42e6403389e21502015c04d0d1e00ac02a803506e606ac269805f0ac2180c15483c3029e00240198d8f02dd017e026868f0056015433f81ad00be159c10c85bc80bf00ac026868f00aa06ac26984db0252001429484d9036500ae01a91cb00560d44435402b806a06ac9c08019009a472c0148373000a081402f869f0c0a0c84039802b09ca2532015c08d0116180400c8027024a4e0401581eb07c60f3441f810480e70304313849f03d6107a02fc0c1011a022c48681d4806b00d4026868f00aa009c0a1926316d21b2a01ac67f006a0dd4547403580e600d402681ab09a604a41bf830301da180c2f884c100be091a076c13f0f4601cc01a804d0356134c094867f09b606b400280f507220adc75e84fd085a11b479c80ed064226240908ddd1f3a186459d8adb03be34d2076c21d04d603b40044121809a06ac269812909b61e8c0028121131206ce2ef81b281eb06ac0d687a309a601cc01a869d071e03d410a8303249e19fc26c91b905ce085407680c7009a00143d1807309b6177c019812106460c044bd895515d503d602681290cfe136c34780051aae13642368f39098e1cf499180f5254214a416e81b3801a3f12039c04d00521e8c9c08019040a009c26d81ab000a134c41f8125110e3e741908930806b06cc33f84db0f4606b40d5804d06fe001417d84d3025200d432a86410ca60b545c985a30c061304929860109b2234402f85df001a424c03990e4806b01340d584d302521e8c0d9867f09b606b42f0837f000a2a4c18d91b7043208541a680c9028214ec02f84c10dea117c26c8795006a177c0068ed51b1a070202fc21909b60134002822509b200347e285a90a6e017a0e8c1d105950a2657589c5054a2f5c64b82c720a20a2426d8b6f18de0c9c1b386730ede383c15642798ec60d8413c428985120ab62708c6685130a24152c04d15f50a264e28005058e136c6d48c6e850b17643464281820e45e213cc2e50c6a40f2136c2410ff20b2a133c405048507ae00c81ea84871c6403741c98cae072407e87da847b3bb477784f51d4d086e0e3804d040908460a0856b1b1d07ee086815f147a1f5c3a641e183be2e7a03bc65b00ed070e225881882ef0ff423c413181ae46ac8f1825b0892036206ed1f923a2130c4b78e24817f0ddc176873e8107006c14040778c124472038c9c7140e0fbc4f64055800a008c038807707f6176c15284df0106099c2ba8055035604a410d4055800a424c32d82fb046e08d4778826b216246fc8f086d919363d9c528805506a6062a041c1ab17120cea03bc023141613ac01180bf059e25ec0028071017e15d401180830a2607ec1e182cf0262424c17d82371de209ac85891bf23c21b6406e81ab0f2a3d9c64d8a290a26196c03b40dd8cb6182406e896a8263309c2ba8a0b000a07640fe858b189e040c34488210ec60ba488d40dd978603b2041c083004501e60d681dc80ef163426640718046084410c8071044e087c0bb807700f224541678131047a06ac19d80dc826324541678e591416001426f83d11f36202c00b86d3026203c40e14177844e087c72c82230432379441b8b471cb220dc5058005059e187c5828b1715ad01c60118a0b00e205dc0f09379025105de0118a0b09d6008c50584ed0356008c50580bf0aea13b428981fb069a01c412182cf043a00141bf8bd3025e4074826819b251a05da121c221059d07c6301824280e3008c505800500e2176c24581f104da15d47e284e90356001450585db0aea13a410a8959068e0b3c10e8d8f1f9220ca136c267047b282c27441f1804601c40f0ca0b213901c60118a0b00e213aa0adc2b903ee3c62038c2110046001404181170a2607ec05f8575059e07f41108f9b002e3f2c68d9109062e0c4c2a681ab10c201c205fc30b0045020e50584ec8047056c0f0820903c2056c01180bf01060e342a4929b07f600140d581f10aea086e2948c5a83e32624002837f03e1034e7ce933f1221020e05f808303c2056c011837f03561e8c069852906324b9c11e8d5324a5034e03b87a30632050c0168205105902fe04181e102b602fc1c6802302b6078404180bf0a92001436281ab0a523a047d980d31f4a0fec2688fbf007a1e147e3872f1a8a112c7e040bf86fe06ac18c92e7017e086c123c529047b001417d8fa51f7a3e443828faa84371e8c929802d05aa2e5a05fc7a3017e0c62041c1e102b6008c0418209835604a2041c54907f60dfc0028083044606ac29481f19f66035c5b189690f81020e041929b000a08242ba838d06fe06ac2948fc51d0207c47d94209941a2cdc60b8cf11c12333a0f8c40f1f7e0194370875d118d020e0418575035600141a2408383564a6c00289891d02020c112821d1f8a3e742a483fb01aa103437187c308f9020e0028fbd0f4615241fd8fb30a9a0d347e18fab034a020c72341e182b6137c01141c1a19a41cc12390b08377144424d4177a19a31cc41992171ecd04ce323842e8263187c2a081330261056e144802282632c1487c4071a1ca3bc487b8f67203a3f140d2858280bf001417d90e521623f148c2904c804b4cb453740238262086402f8025004606b41c691b900e249cc03d841302ed))) (q (ReplayFast.packedGroup 6 0x4ac40b740ff80ba15240178013016e37c46f980df1d8a1ce406a80ff026f4a343ca90311f4a112400d8057029211dc8468ff70f7e0e540a1923d097e0fca07fcdf31be202dc009802f01be3b1406a837f04a2390c82f827704fe03fa06fc3ab1fb649d202ec02f016e06c2017c013031a06240ca8fa5207200bc7628739029200e47fb80df00ba067c8489293099203ec3b8854080bb017476240ffa10e4bd483f40df8026062481c818d1f4a00bc762854d2122067c01c873900bb020430b402f802606347d28189207203a40c9819502fa02dc6f88df31bca012c1fd805d005e3fdc0e0908d01be15242a690910d4a130c76f8531247a13d43df908f16c611645fd908681bf02dc0db805d802637941fd804b031a3e940c4903901d2064c0ca817d1be237cc02e8049099a0e3411482b9056e2fec845905f08ba11d40228255211a1b1c83f4049a12606ac1bf908701ae012464785b7055e34743af87f70b5d0176009804f882a3792024c189032640e41c889992122067c123402f802637941fd804b031240e40c98195016e37c46f98df9038210543e3854d211a424c0a390910d4a0e542ba819f0396091c13f8974805b3fb429a909109ea423a010d2a907ee423c37f8c8e8027004c8468049004200b47fb8f4b01a202dc6f88df303823b140a48fa5253e422c01781af15323c8c0be818f0322153481c86a5212203ac027402f816e004c84680211fee070476281491f4a12e401781ab02d900be02480211fee37c405b8013211a00b40e08ec502923e9494f908b03423d2c0688df3036205f40c38463207203ac0179091009f018c141908f20fe17c4148827104a900be068807f016e0a0c83f829109fa423c9038d68805b472c18c40218092004c8468f4b01a237c46f9802117a6051c0a192e71f4a0bec0169039007e05fc57a8ec50e720174637804f005e13b42a69091033e04dc18a908b01fe037a09bd1cb23e900be0a1802f0036051c3458775186a09142c08272809f004c846804900422bd4762805d0e723d2c0a18027028e02dc8498575009e423c04a8c8f0b6e3844646405d87f600847a580490286009c0a38013211a02dc20790930aea013c8478095191e16dc69d84e5048a1dd2027c44d009d00867a58021009203445608fa5007e0e0c81c817f13b60394016805d21160674141907f01ff0a440b1405d93b6009c1c6870111e5008625f8049002642347a5867f026e086c7d2803f004205f402e909300fa15d40ba88f3048a136c07f84032306226c69d908f08da323a0bac05d1e96004c8468049043600840be8fa5007e04dc25f8abb05aa03fe849807d016e100c44d908f1fd601447628a1f191e025614b846d1aad01767a58013211a012410d802102fa3e9401f84bf01a201fc05b8df11be6104c76284c70992103c39c90911136423c046839b02ea074c84580ff034a01748d48e6d0129074e122882909a61604027844907bd05d60be8f4b1f4a00fc33f8df11be60a440e991c9211606940b140219f4a04dc17d80b71be237cc68681af09b6134c1bf838d004226248458abb02ea15d416a9039212605fc8c2907f052208ac12c92530642181c48b42379d8a00dc02d84bf1be60e741cf839b185a423c39c937722bd086e009908d009a04c607780b48093004c8468af50091032e0688985012d0126009908d046e08c42c5805d1d8a01247a580b709a2013c224844d01960f8a027c03717e21b6c93480d1012e1cbc0be92e8809302dc1fd91b908261ce2009c3fd1e96004c762844f01a2062c03240139e96113c02180490032006c027905f0262424c2bb821b210e24ac39986e90026239a10dc44f00860e5476883b9191e1e5c7f691d121223b7c26184bf02863fda098c44f0086034420a822f210e24ac37486ef247a49c43e183b71dbe11dc25184bf0a92139a024c0b700f6105484980b700f601247a5822920be113c0989271072a1022098c44f01a21efc23c41158e2a054a024c04d1e96113c06880b7210e08cc024903908f21ef4934890102fa06c426f8d6f0a523e92024c44f01a211e4227804301a21efc3de927124d2240404c817d02fe096c12f8fa520fe04a410d84a30ae60efa00ad093016e1124055825b026208a4137801520be41fc1d983b5037a045200ac22904de417c83f80490aee06f400a4247810204c20abc0b70826423497384bf082a08b41178de520be421c7a5826302ad075605b86ed0aea072c223880121160a0c83f41cba12a323c6a48cfe826304c484341c1882610440289003045246e20b6c04d0251037e06f907e82c701fc127825b25e1037e1a1808106e20d0c04091cf02d9036e22791671201032e1cd908e816f037c06d8f4b1d8a02dc0b180cb0316326a0d9c4bf1dbd062e6ad86e2816f036c7a5844f211a02dc05e80bb1f42058c268828882df3b141a7905e82c7037c39c415b84ca0c1a0a7d0830f46187c195413f833208ec0b141258cea19ec27541019e661f8c5878d57020103fe7e58b8a806314741ac865b08ea0494018802f003e03fa092c04d03ee049401680a50cb60d643c6818a824b02943058dbf024a370428e813f085621141eb835903960bc44a78198827f0d64305865b135a1c0a092c15b1bb6029432d809120ca1a52090c65b0679041648485ef131103d630f82a115e6) (q (ReplayFast.packedGroup 6 0x64406083f5191e11b465480a9211647e404a90872572096c4949039033a091a04ac08d002602dc04a8fed1fee389484840a9872a1e5c3dd818e802b02dc0088f4b009601ec005908d072a105484983fb011a00f47d284490152307c0be9039010203a400a80b1033e066c84881d51fed011e05b804b00f600f47d2908d008e004c76f8191089202a460f80ab02fa40e45b580e913ce0ecc089405d8016423400980dd0db20af402e8ec481bb12fc00580f12119017625f80111e96002c846803d1f4a004c0258de507f6105484983951dbe06442248c1f20720204074805d002a3fdc0cf802189924242008c00b211a004425f802100b603442278edf07fa05f491e87bf0e42450a010c011011e3b140668ec5097e002c846803d0026216c4838242802300f47d28011207205fc02d401180fe002c846803d1f4a004c9738ff701ce09f484881a31c4a130c389843d0f52033406786f31d8a421c1ff822f2125002e01e8fa50026002c7a5801100b603440bf903915ea3b1439c82430db24b9c7fb80dd04fa4242005c39b007a3e9400980b70042115c02b80a902fa04c47628039025a0fec06a806f0db613cc00583e70946044c07bc0e701d23fdc9739038801704b42078057016e115c0548d9f03de002c0938dcb0a2203da093c137025a103c1fd813100423b1406a8127100e424c02b80b708ae02a4235846d212247ac84a8c8f0b6e111422185e10c2503de05b84571b3e015c054839b01ee110209bc057016e115c0548d9f073637cc28b915126a104b602b80b708ae02a46cf839b1be60f8478d8bf281ef0d646f891fc81970d648fe40b99bd601ba02dc0d1007a3e9401f801301963b1402d908f17fa35a202dc0cb1d8a02e4068803d1f4a00fc04780130e72099c09686d90dc61f0c008805b01b742442358d9c819704c405cd08d007a3e9401f80b8818300f47d280e701d23fdc81c81b325cd02e622783fd0195016e068847d002603747fb814301ee016a010c45700ae0e6c0098c010672015c22b80b70e0e367c1cd84bf007a3e9400983fb0822103c26a8ec521260f9c01c80d503de01bc093800b0db21efc07291d1018200847fb84c923d500461cd84bf011a004c05b807f01b60fec208840f1d8a424c06a8c9f024e1b643df91d107e60fdc0088c8f018211b47fb84c90172424206dc0db026e3b1206dc0d101b600f47d2803f073612fc0098b1f00de14bc8f986d90db61b8c8e892690f860fcc00880c11fee132484881612072067c0bf893f165a025c40784a309e2112412d8445217e0f7c6d382a282c312fc1cd80db01a2004c01e8fa5007e01bc37187c30db247441f9801101823fdc2649091098e01fc04680b70706058423680b9995202e20b0c4bf002600f47d2803f01a201bc36c91d107ee01fc647909302c202e605c908a82c3004c01e8fa5007e034403786e30f862b0c05b8df11be6074c8438b63160614ac4e340c180262c7c8a781391c4a40e48489313018104de05b814481b702dc0e0873880b71134847808d089200f47d2903902fe004c6f9854908e6016c762880f04b600f405b81431c2606c400d90c10a2203fa02dc02f1bf1010e15e92c3038500f605b803d00b6036c7628549026e1ce406a8043211a12e40b0844908ee049c3df41618086423406a805b007a152400980b70e0e49e47a5839b193e423c371844d1e5904de01e84df00b605b2021c05b007a15240098043057a4b0c40c40dba506137c0b6405b80b606347a5405b826e3b1401b80db211a016c0be803d0026061c81c81611fee2b045e982370e7204b42248c0082c33b14066807f166a3b1400986d90e72327a09bc0db211a04c605b81c081b703440be803d0a9202dc098928307f6036a098c17d00260c24762412d993e03340b041279d8a004c601405d9bd23b7a021c0b70892113c3988f4a807b01741fd803d002602dc021908d00b610442078ec5025a1b34093913d212203947fb84c311c23892096d09300fa3b1406a801302fa06340c38f4b207200dc64f86d90db6057493480971ad21124847839b123228d405a813101ca3fdc0cd80dd02d64c7c848404380ba0fec01e804d025205f40c68f4b0086113c065405d807a004c05b805d211a4a0c76284e7097e0af436c80f1a3a23b7a02ec03d09ce02dc0e081371d8a004c25f8b1f229e035420280f100b600f402e81270f5206343718c9f1e95017622480f100b600f400980b725520fcc8478393000e2c9c22a8feb11ae01bc7a585650db601749349039012e04e40be913d1fed03c6078803d010613bc05b8df11be619dc94180f30b02161411a40f1807a139a02ec0f1030e06d4007812c807b128c00984b9096e423402e84e302c6112401e8ec5082a424c0ba819102de083a0c8c3950f4248f43cc87bf031f102482f8229210e035c0bb416f82de28020bac6090b1e2dac831416f8b82283201ec3fd002600f202ec05d089204da02ec4b9211a0ff42518013016e4a0c762803d807a017415e4163802604dc271847b0972423422787371e9504de009833881ff004c2a089f92121017636d8799076d00be0268055028d004e009802f016e153c0d84013805e004c05b8df11be601742a481af01be03fc7628739016204dc05b802f035e03fc058837f1be637c400980df04b6390c128827f210e) (ReplayFast.packedGroup 6 0x2d840d58a2e82230014024833517650126002804882030b8c6ba40ff8bf624742ff40fd8c0e1a3c1f840fb89a6157207cc2e3164103de6cc8d9b0d4903c644f89a681db1274890403992b600e4516810b143103a6410876305d235d206fc04d00a9003675a804d0042042c00680850a4d03768cb81352369036e59880c51b65033e28a89770c1a479c05e8f6c81834bbc40240bd8d1e053a05cc0fd05b1010e3418042816f066c99240038c36000a058c00515c102ae33b8de28153031c21f40a7858e077c18387670ec21ffc3bf88830d52494204dca690b86299204bc0a714b502564928a1a810b137c0f3407387a2014a023ca210545010e023804280df19b42418dc480bb01346ba405b809a2c8a02bc04b00ae0c9c01a89fa80af00d40268b20809700d4022c045000a2e82024c04d15cd011e00282eb1301011600286b1176900d601a80450cca2832022c68d0cea139426d8723006b0014409804d006a011426d8d74808b00d426d8327008900fe4c4917e806b01343328035007e0c9c59b4045800a2eca01fc0050cca2ecc01ac035000a2e3c0028dfb006a2ea4272803d87de0a2201cc109020e2b7a01ac4e505120c9c01c84e5001e2c4409a803509c200e4272800f025237ec00283ef0f56051c2018f8c8073010c272868d0cea01343844035806a06ac01e8042806b00e4022868d0cea191401f800509b6051c27280bd018e0a24023913f0069011e0028c228073011434686430cb2031c28b80390dae1a9201cc0450d1a190c01f81ab0cea191400284db028e138427280bd0512011c01ac1ab000a22d401c8d8d2506164c01a4047817a031c1608f1707d101160d58043809a0be201fc00503561c0201ec03d09ca06ac0028d5d06f60a5414f91b8807b136c27284e10d1a049401e81ab05120014021803f1429010e20185b0807f00141f785d2807b1394939800503560ddc57a803c806b001403981ff0296285452785c3006900f627281ab09b600140a3868d09c219146ce897b0b260a2403981ff0072174c101814b1f2900e61bb80b303fd00d61fe8af51f9d00be076899a805b1a0c00282eb0659009e28e8359014a04fc0b34021a3aa2cda00ad28f1de5004e6c58d3a802302ec14b937280170054005908f007a3e94009802125521ea437180111d8a00e40f24011804e05f402d8f4b004200446f28189032a064c915800b211e005495487a109e602dc3e38af5082a011c8494021804e05f402d8f4b032606540c483fb0e7248ac8a94011807a3e94013817d00b63d2c0c4903901d2064c0ca8087002a0044005908f002637c46f992a90f42477c01080b101aa035c0b58ec5210e48ac6f28df9005a13341178f99005e2fec26e90930c123ad2010c00b211e005495487a90dc6009c0be805b1e96064c0ca8189010e004401e8fa5002602dc6f992371d8a48ac6fc802f0042112422580ab211a0ae4209804880430044005908f002a4aa4013817d00b63d2c3d09321031240e45af8020804f0054005908f007a3e94009802722863b1439c803901aa02e2013c0150022002c847803d1f4a02dc6f88df30a92009c01a8f4b00b60344226913102fe100c81c8157212500d61d580df08b624f2013cec50e72002c847803d1f4a004c01c80d5008601bc84686e30f8611dc224844d16363d2a00ac015097e004401e80b71be6050c01380fb01f200bc0804015897e0044005908f007a3e94009817d006a3b1401c8143002a4b9c07d9039007e15348488739033e13d406a925e807f06ec07f4035897e0044005803d016e37c46f9814725ce050c0998c4b2072009c00d807b00aa37e427288bb0016423c009854d082a424484984f50aea27da008c00b211e0e6405b8df31fee012c00884bf098642442a686cd036e05f401f80871bca0fec20a804d00aa424c02480351fda425201fc05b1e9500460258011007a3e947fb80e70016423c1cc808500ba4aa402b870b264249a4330842309e21784022909109ea40e404a817d03123d2c01f8097019e026c35f908704b606e411f825320fd02561fd8c1b02f10116005908f07323fdc008805d07f2015c38593210846178402285990c3d0116005908f07323fdc008805d07f2015c3859321084617842799269009600f47d280e7010a004c6f88df3191e2144849822d20be011435f81b9018202a40be811103b6026c12b80951e950306922825704b20d448ae40a9816e359a02bc00b211e3fdc008805d07320fe4025803d1f4a039c0428013016e04ec7128139248e0bec8489039211602242238c8f212608b482f804500ae108c3d786c3037a1d2c83f409584ee1bc202bc0b70112111c005805680bb00f47d280e70016423c1cc8013016e1e843d29321229e108c09d8e250272491c17d90912072422c044844700af1d2c428404b9d8a004439c803d1f4a00e400980d5031601ba008cff70892002c847844d08963d2c8468057183e40e400880d515ea3b12008c03d1f4a002c847808500262bd47628739007201bc59a86d88017004c005908d00223b1415e8ac301aa01740258ff725ce40e404086a7033e036a025c05d002a004c005908d00223b1415e86d923f22b0c06a8e25212215341d490390102066c3534015807a03dc7d2401180223d2c005908d011a02dc025807b07f610548498395002a)))) (q (q (ReplayFast.packedGroup 6 0x3432c865d1c36006401483fb082238bc06b84e9097e3b7c3d3923d0eba1efc0bb847d0892113c6bd80d904b60022014ce39003300a414484030052003470d80070cb6196400c8e3a8053001c01484151c7500a61fd800d1c36035c2a480070cb619642088e2f0b1211f400587bf043e48f46f0820f0aee16640148d30803308b42ef8de1044e1664005820b1bca35ea008c3ff0511002635c82b0800f196432f800d0022006400480070462016c17c86590cbe35d434d869d0cba1a6402c803b01ed016632d865d0cbe01640958129013e063412d81371af5016e00680d505120dfc02182af0eb62b0c03284d11c5d00ee4c986af006f283c0858cd0803310140084009801a018a003c009001a0044003865b0cb208e42ef83fb0086386c01d8de080130044003800d0032001470d8221000a38ec0148215080a071406a805b04b6197c32d86590042076431e8699059200dc004823b04ea305c6bd91ef2562326a02dc6590cb634c434d865d0d32197c86b88e31c5e11a41a440378cb2187c5828e3e803307141108007001a1a7432c92d50fb2398c6bf801902ad001e008807d01aa00dc90580870b32197c71d804500ea1b6436d91d124d24c549768e570726001c4c7805b1b0d00ee01d86590cbe35d432d8e1d253a077c3718d310f861ad45b14089880a0a22043d20b082e0a2203ec4050bae0a22031c0431c35016e006865b0cba197c109823921ae278c12d8449013100de2cc8011006e0fec10c821700b61fc43fb91d10dc62fc400392ec80b70fec03e85bf0b3218e42e485cd018a0acc2f68dd3105500de2038288805318f434c8575018a03d474e40198c7a196434c8af30bf62c12008c0431ab10036006805b26f9003634d869d0cb21a6432f863f001a02240458087011a01f4937801104b60a3415c822b043a08a46ea8e151b0e395c71d8dff1aca00dc022813d016206fc06682ef08360592008c00d01161a6431e808d0bfe004400288731c0d004632f800d003200a432d82050a42058a006c05b0c76197c021800d07da0154082400d81c6010c006805b045e0044112822b1ab2002c6f081b700760fec207854d02de38bc71b84c301aa0e546d8814b01ca050a008c05b0cb219749bc400d8cb2197c089863d0c72038c71d8063018a004400685990b72404410e822308da37846ac855b1c65003632c865f022638ec03180c507f634ec2cf800b0446356402d869b0cb61a7431d86590cba1a6432f8021001a329407b8159032e2f4c0948d7b1b8e36c40be819b01d6326c36c815d02d21f4405b40118c7a18e475e80c9264e00440ba40638c7a1a6492a86590cbe044c71d80e300b61a6c32d86390d3a18ec32e80c91ba605b40b3800d1d6a38dc07b8159032e2f4c0948f4d1af6371c6d8817d01d603740318e33085a15a4449844f1c5d05b631e869926e1059e31e86390c8218fc21c859482af25cc726405b80b6010e32f80450cb619640218a0c80b7016c0b68157043a37846ac803b0b3212fc50f415782da016c31e815702ce0a220b6c05b0c7a088c1178934820b1a6c32d869d0cb2197434c865f0252041202dc65900b605b461c41758c7a18e432086590d320a5492a8297063625cc5828e4c82db196432d816d09b2177a02dc16d0cb2196c117822b0bbe12fc32f805b008637846ac803b02df103c0b7405b82da08ac15c865b0cb2177c32f8a0d008a378426c8d190cb2136402d81df159905be4858e2e80b7196426c805a82db0a9c32d86590cba1a6432f816d1a7605bc0ba817900420ae40068ad703060ba43b387eb0ea609a4047817f03c20e9c1a4913b1a4105fe0b6817e8307197c32d865902f200840b6817505722b5c0ef817f8cb2196c698417982de38ea0bac6591b0105be32c865f022505b66c5865b1c42170471d865f005905ae69686111a65041608280f682cf10146ac41638d3a1a641468ea282c314744ff83d703fa07b4852864a824f3d4c093825d1eb5040634488210ec61a0c08041578bae24d2080c1011b85053e337843a80df1a0c6908575000a01bc8ec868880df15d400286af141e1a240268dc300de134c668406f821618b2036c06f00d9052e03786ba827f01bc364413b85d6388209ccd130d621c72088c6b5022104de01b8e1c822701140894133a28e2e52098c9d51706292c5488cbe825b042c13c41279ea6209c13090688047013407d80228227012c5068329009a261a088cb21169203e2080c4a10201009e081802682132bfc512809315050206062868880df1ee44a886b300de232203fc10b198901be3aa894b09ca003c270807f110220f402281ab10b2041c03788ac80ff1394007888909b61394007807f010206ac417408189b61394007807f008a042c03781ab10a901fe03f87290eca1c5c040810d094e18d424182e5008a2102040c98711ea221203fc08100fe20540c180e18212261a037c9cf1005012600c887a808b01141938f4f008a0c9c02e8b2100ae01242ee828909b60fbc588404980ae0114193805d0baa2cba022c04b02221754022800517510116088804b0bba044402280490512138426d804b000a17645d1804b0b7e00142a98b8f170a038447a404982220124022806f000a2ed2037c04b0bba0a242ec84db06620014089855309422e3c2708b8502160ec40374113800a) (q (ReplayFast.packedGroup 6 0x13400b84d309be009c6e78054804f008c28985750cca193471e807915b9005e011801709be008c00b802709aa008a013c6650cc6008c00b802700e61a244108763059e07640268110804700a41008022805324ec357802900b607642e5866523ae2ed448d876b104a02040118c1915b200a402d81fd03b237f42e5868f0c06084420c8d7f024229c408681fb001200c403e8cbb015e16d469240298b96199403788210ec6306401b82ca8047008c71040278d062264011c02d010a009c05b8573013a0c842f78023010a009c04e83210a3602dc1ac806f10421f9c043803b010a3d1449d88f1005102760ec809d016e021407e81d900760214159857500de20843f3857f075e0a2426f82b30aea01bc41087e70af618cc3b1804d01f1027602680c50bde01bc41087e70ec60292011c2b9013a17e4011409b952e0022042c5ef1bfa01bc41087e70aea009c3418d7f007612640ec89ab064100ee70080278152143c34880b70c1a026c01d8027019233ba01dc0270152143c34885cb05b617bc03788210ff61f9c2ba80b70c1a15543178db3074e076416f86b700760d441ad8c2a804f02a428780850512172c2f7806f10421fec1b087630fce207c2ba80b70cce386406086af004e15543178db3074e076416f8a3b25223d2452b40278d5e030406485cb0bde01bc41087810ec602dc53680271821030635780a9016e030434886b70d6a30140298bcc818317bc037882106c202141448e190cce02a428786910b961d8c3f3881f0aea02dc30682c70596040c06085550c5e1b3c1d384811c6a00ec1a88c24818317bc2e585750bce02a428780c9016e183434886b700760d444d840a98192172c2f7806f10421f543c08763103e0bec22480b70012030401380cb015212242aa85570d5e1adc536815f22ee081c27d81a506de108c990878a8197172c2f7806f10421d8c0608781016e009c06580fb14b2172c2f7806f10421d8c165810701f627a2065c5ef00de20843b185cb01820b2c3c080b7004e0d8404282890012129452981070d5e2782064c6831b021a3c05b80531275021605b80850b9617bc03788210f021d8c01386af0d6e01a404e8bcc810b172c2f7806f10421d8c04282cb01831abc60c4085810a172c16d8528816f02dc8cd40bb8a02002205bcd7f05d615d4002806f104226842e540b19c9e0022016c04d005902a63338434814b260c06d40a185f607cc5f4409f875a0a2204ec09f0d260d4c15c828722b20a3c050868f013a0e44119829b243e0cac39d861e813f1a4c1a9809d0452087c1458391034e0cac116834b1951027615c8add000a1a44004868f03560d4c1c8874913e602840528c1f0a860302029c60d0a2a014a04dca55007502660ef82e88123026c1444027860e0b2c0ec8026800f001c8f4408d800e4062045c0070245021e00391fc80fb001c1af4075800e11d2035c0071a0501a6003809080cb001c3784063800e03ca029c00722ad011e00381ce8087001c266403b800e1a92018c00700d6078a00bc0070062016c02680470d06014c3478561127607f400b932b09a612e434085d118f1005e0038683008e016c02180531276144c026803100c635fc0fb8603042207f42b093810d1e134c00b858b007612442288087254201940e484bb0d0101962698d9d1c9d00ee30185610075018e29f8116802f005c54b81c701fd014e3418d2109a6016c0268813018a076433181008087016c409804d008e0f5c02981d90bd22c740804031808e018c301803100b60134032806906a601d42c5905b07964e0428d8ff1023204740b9804280eb011c031805b10260a2463c822d12a901a63418c3900ca011c031803100b601a41e583dd0b1601d4269807d2542021e1358d8f069a02ec8dc407d8c061584510814101fe11b46ce848e80eb011c02d858b116501a602380632702016c759804709a6018c63c80530d06016c0ec8813009a4ce408185d101d2119a032c00700c6146c0654063809a204c02d80c503b21a0c3578d7523ae17ac5da403180b6011c341860907ae00c435780631afe350c92685bb233a30641208dc1013a1e7a031c87d07ae10a4018857d02c1016e6bf848d05e6011a02cc50f0011011e09d8d7e8033001c82a85968013344c833800903560062021c5610c0603fc6c780a9042100ee07f8047049a363a014c4df0511002600489f4801b0ec41444009801a0a2401d84e5001100360148d110d6e00346184029808600ec2708029009a04a402284051d022bd40344043809a2c6201dc139001b00240068005008600ec505929b05122ffc5308cc31346341201dc00d09c60a2426b803b0fc2148c66983ef19f1010e0268b210077013458c800d000a13842728289141600ec3f0802b0c3e013409484db0052366c7e380550c42330c42f89a3115d00ee026898713e2269c4ea89a312c500a6083810b14950036006800980123442006c04d1632003426d8cd713ea00a48a38b9a805300342708cc2801b0034144804d0052135c33b8523164229745ca8cc513de0b1402285c5076200ea014ccd70052344a01dc28519ed00a6358804d164229745ca8a9113dd003627184e509ba00340988d1300761ac401489ee801b0134006403b8d62334a014c6b1026500663588cfa801b139459040098d5e344a003c043000e) (ReplayFast.packedGroup 6 0x4b408a404380862ef44fe40438a5a14944f2403f8baa004a011c02301b203ec0c381a7016200ec06e40098572092c0f480088077463427e4037804603e2018ceb71fde05247ce402d97e6062406e80330057022411e402981ca02247784025808e08c2010c1a72505005e08580f4802734840018d8080130d441c3400380c202dc0018077002e06ac012802b00260174004835d004237640268045035a1bd4056803b010a187c0168f68804301740308013035600940268017016e011402180c48013017403081ab004a013405b804500520174009802b03560094026801700c201dc07e80d70012008401881f9025e0002018c0b10f2a00fa004c0cd1bb2013405b804505960b1c54e81d10ec2055443982410efe02c4004807301aa36a406f8030805301e43b0877f021e02a2009c061009a35d403b851500c200ac6ec81ab004a013400b80b7008a03f402480c51b6e0b143b0877f0026467404780a90bd2382c9288037074e1712009c0fd1b6e1d846ec80130ab219c424087670ffe02142f284190176225c24280970051012628a8061005637640d58025009a005c03b80b7008a03f401d80850c3e3f1c72080490252134c06f403b843203f48ce807901521d84120877f03a21ecc1ae815502be2f14004402b809a01846ba8055005606ac012804d00c201dc05b804501fa024c01d87610eda031402980290ce602a41b3806e80a703f428a84d300a6036c07f404381fa010c6db405580c201346ba80550056134c03081ab004a031405b8725026a00a202ac017035601840128795009a00b401f4053808a024c7b287690f9a223a012c0610049005e00b80610356009200bc04d00c202dc022808700c2005c03b80fd01521da43959191016205540c04017809a01846ba81ab016e011407e8129002e016c16580fd00aa366c029405b8ed21cac07e80af00a601f4066401780c202dc03b81ab009a04a41a8804501fa366c043876901021cac06b818106d6055400b80090902016a043c04d010d02063b4872b00fb4644054405b8ed21f342558f6480630204018805b02e201f204bc4d31ec9024e01d82e480ef06ac27b40438ed21cac0c2802da33a024c057402180862a6a001c04d00c235d403080030572008415b82a7009a02dc02280fd005a0b146db87610eda0bec0018061009a02dc022807711b63af429d846f0052051c09a86730d52407a03bc06100dd00b68ce80c5005602a46ec928702b642240ef8016800700b426980611eca000c03080af01fa018405b802d009a136403b87cf0ed60114043c0791ae901de04f84ac805b000c01082bf0572013403081ab071a236c043807709be00b203bc061071a008446d8077010f086433e8cfd01bd01de03b804d00c202dc022838d035603f40a38087032e02c46ba802522f202a2043c0b7008a3f0c7de8f850d56021a03bc06109d500b605680b7007e3d94060802d012d000e0d580210572000c93a8af51f3214d42304003809a018405b804511b60e3c15c80211d7a000c56e8077011f005c0378d751bb2467405380a88087024c02a40218572018402e919d0572010c2df80990042018482d804d016e011400982b701fa494c0f88dd9010a1564047409980c2013405b80450042004c15c80fd0c0637640428559233a023c6ba40438042018404c85130206010c05280848087018405b8043009a011487d85db045e161c77980e321dd010e0308513009a02dc0228e410085040e30f80a58d1e180c02140998042018402680b7008a03f404c812102523f142ed822f013b0224740409980c202146ec80130ab2017415c804d00c202dc02280fd233a023e13680a880f303f416580a880bb018402e402180c2004c15c82a7009a02dc0228017004235d415c804d00c202dc02280fd00f21d9c04c919c80f31fac0528b7a80430d5400b801301fa01e48ce80210592077c04c80f5013a1d9c1d387530ffe09a404782bb08c23ebc6ec407981fa35d400b919d03be41bc04c4061809a040c022898709c200d42ec85bf09ca03f40308a0113ba003408d4061822601340818045130e138401a85d909ca420c07e811700c202f4029861f07be280403c8ddf1fa1045e50081df12ed044e02684e10411044603c8590821b03947e241038356040a084c0e31d01040e27284e1009a03f40948103020b03a47df410389c2013409480fd09ca022457a8e808203013429440fd81fa01340d5852881ff035405d40fd89c206ac05b80fd020e138401240fd809a477207cc0d9017503de3598c2a81eb02646dd81e081e713ac092868c81d70fac14440e987fa0a22072c4030511038e20582888013140c00440dd8a0e002206dc43300110366286800881af142c00440d5892e0022066c691001100be002802e81972554144402f808a00ba064c41503b901e62b981cc806f334403c8367006d00ee16382c50075005e00b8d30818b005c5d940c1802e042205bc0171419025e00b8096807f005c01f40af802e32e2054c017182d029600b91a0813b005c1a44087802e0832042c0171609020600b8b9080fb005c5fb4079802e2e1a039c017156901be00b8d4680b7005c67a4055802e2f9a01dc01716a500de00b8bee8063005c55f402d802e451c5d9402999e2005e00b8d7e804f05ac69340238922002200bc93b0046))) (q (ReplayFast.packedGroup 6 0x6403990df0022044401b90e4803700646f281eb22a615340d4801d0036007c0238337000e4cd46c482592372031c01f8441009639d4028404780aa00646f28025009a011c86f8f5f1f7a43142278a7702162aaa023c04d00aa00646f28067004a01bc038807f024e027c127829d008e496459c4029803200a2028ccb719761844659404f80a2013c08f40659b92019202cc059171e0c94588407f812201fc5c04093959e01a4657400380060252009c0cf0025024600180a0811f000c176408d80060de2045c003035d00be001802e810f000c05f40859c22004a040c00322e101fe00181f280fb000c492407b9416004a03cc7e1002501de0018a1480e7000c05940718006284a037c00309f101b60018aa280cb000c59940638006479a030c00312e9017e26e801280bb19e4009405b8cee004a02cc00318550156001837680a71a3400940498d424102021c003000a265c4d7404188ba019201dc0b511aa004c345858100c500ce07792e501f62f4a018c0031bf100b60018c368057000c6e8402589c2004a010c00301ed00662728012801f136c0094009984a000e0098009015600ac00c8021001e000c4ee8cc1170a2a445294003804a000c7c140258056000c17b8013004a002401080ab00062a447f44025802600640268009008a008408580ab005628c46d78a588013000c00c80310026000c00790db0bb2459400780031eba004c026800f0032000c29490db0b7e00ac0128021001a12b43e587eb0c5e14f4016899b12ee28241628351057200245a6914303b22592016c00f009a006429484ad0f9e1dac010802b008a36e41558b50805700ec01586b1183100ae009804d0032003c094929b000a00cc00184e7097e282c0158d9b1c2216fc01082cb0ed21b543e6804100863efc25688d907be00b455980591ea9010e007800d01c6054c4ee40418042003c6638a010556038c023403b8026001400c800f14164a6c0018021198a298c60282ab001a4592019c00f00320402016c021001e0a044ee402b80260084026800f147229945298a59058e02ac006917c803300ac3588a0f1832004c00c81ab029a00140078f5d00260084163810b1c123edc00680ab19e500ae00c81ab180a00140d589fb00260084163800f198a0d4c08580471b523edc0618cdf0156027c0068cab04f6345a00cc019141e0064016800f035600ac7ae80210076042c0968fb70e2a0034019815080770b1c1628b548067004c01080ab00663824679403396aa04d45fc402b802600ac0d585d922c9006601581ab006e4594009802b0bba00cc016800f0356008402686b11eba2d2400c800d1f6d00de2ec8012806706ac6c9402d835601340228a0f009a01146c9402b809a014c009868d0cee06ac7f4800f03563d74010802b1c1206ac7c1402b8042269c8a38b5080473e541708040804301340018b20803301fc590400f802603ec2718021096a12e400c800f09c2008c1a88757005a132c1b592fd22aa2bd41c088b9006e4c6c02a802a805b02f40094025a106004a011c0130032138c0078023004a00cc4bb8a81020e285a012c97700260064271800f01f62a3455e8a811522285a011c01300420e9c00c84e3001e138401180051c22282c2df8033005a00947c140338026001407d84e3004212e46cd80df011207ac740402d94ca288c8158a388047004c01084b90032138c00784e10046011401685d9021a2c84083803183ae298a016c0130046138c007804501f6008484183a7003200b42df8031165e00f4588403180622e8c5328a9119c900c607688d9020e28c2016c01309c6003c0229083004212e41d3801909c2043402280250122299451880ed144500960838b208047004c2708f828043004c010801909c2450a010c0130046026c271800f09c203ec01040238026138c07d800f003213841c08043004300cc0124019802600c400c851b09c6003c27080fb0d1a191c25e80490042069c2e3802300760096065802500590126009851b003200c43468647097a138c00784e124e6012402ac0450671014e02280a300ad00c6009851b06a6138c0d38031019201ec910922a809703a487740318026138c00c80310195012600984e3019500c6009801909c200c4011809a8087065c05840318026138c00780450032138407d8033008600b604480e91e010066009851b06a6138c00784e101f600645be80cd0066069c0a28add15da009602280428033004c00c8e1109c637ec0d38145004a00c4014801309c602240164031853e4a7c4cf402d8026012c271800f008a03ec4d3807101ca0d9c77d40258026138c00c8e11034e051407d814723724a7c014804b01ca017a00cc0130b0e175407d868b0d26146c1a984b9213e12bc271800f034e037c0a28147005a261c00c8025057208941c681171062266a00cc01301f61a4c28d83530972427c06f85870d1612bc271800f003207d4265808c805b004c07d83530d26146c25c909f01be051c27181a7028a13842c385d50d1612bc007804500a6012401680551cde3a04068805b006200640f487570172022a02dc01301ce003c022868b03b200941c682251cbe002c03681a1060a03ac09f4025804a259202ac013097212bc026804515ba146c27180fb033234540164053809a011474b80498026138c04440478216) (q (ReplayFast.packedGroup 5 0x4c240a78760802f000c04285bf000a007c085801711b2349a00fca0103be03c200bc003000a005c040400d800e0024001807b00f200140268d3d141e34cc56c80171671001e0018085000a00a400384a90045001e016800300f200a4003861f003e002403d80850b7e003c00c800d0042009c28287ed0f9a32ec7bc8cf28053007c0048003005a01ec0128019000a0134094888b00520f7c7df800d801a0a4a014c003005a009400f804d111604a4004800f00ba17cc03d80850032001428a860d005e00c200fc02d004a013400f80290c1a14a40168009000600a400c800f0a2a00bc012807b009a04a402e85f3010a0014018cfbf0106013c04e402f809a000c012812900f6021400c8005001a24240848de5045e08b41138001001500a60168003001201ec00c8029001a027c6574029805a0064001807b004a0f7c0268129000a14a47df401f8012000c016807b00f202142df800f00320014003861f003e003401080291c6201a4028802f0aa618445b38cee805f33a424180648053000c0128019000a2bd41ef802395ba01a2010c003004a00640028e4121de01a41ef401f805a000c03c80070c3e002403d8025001e006400280271c8201a41ef90ef013e32b401e8ca0801300b401280088037000c0028add00320214026803b01950046001804d010a00640028de5045e08b411381270016004401980018006001417d8fb301a6000200ac08d0df50046001805d176201ac18c40038036000c008805f01f600544ed80830045006e008805b006e014a00ac003028e003c0184011828e000e016801b005e009402680110006222c00780190f5600f4010400380060134012801102523ef48d1808a800701340128011000604a400c802f021a3e1404e8de5000208b411782271f3a3ecc124800a8007222c01c836500fa000c0708008802300940078019009a006c0088087007e00a401b803b11620f7c03490d7008223ac0218035003e00541128af3024e01c200ac04d003200a401b8011001e006c01f80870076009445883df00d2435c4758043006a007c0d4823100c201dc0448014808727cc47989d8806b0064026817b130e022475c8ee905c23a0a014c011006a00a2017c04d005d00fe00c80110047013401780ca803f0114039401195ea00640268011008a152402b8037130e010c012800f00b20024006822d0a9a49cc011401195ea004200dc025001e00644be4011803200940078055002208bc079808f0035007680b84c321d5004600c927300aa00646f2851700222114024915312f601d400e8257024e01c400dc0e921bd004600c801112f6006a008c055004a) (ReplayFast.packedGroup 3 0x1680070006000403680110035000e004804d00c6042c0154001805a0064001807b004a00041ef8005020900060068001009a00b4001802502520064002852901390006026802d000600940948085003200146f2822f045a089c005852900010036001802d00f20214006822715ea003c18c80150025003e00c8de50a2a003c026803325ce0a640cc40138006001401680790032003c04282270016153402580e90b4e0074674400d805a000c00c8005001a0e9c065400d8006001456e800d005a000c03c8007001201ec026802b0892003c0018005009a005c0498013157a2b442a9810b1536)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42544 : (runProg 6 (evenMask 217) (s42544,get4 s42544 0) p42544).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H1 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3076 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3217 := (m.upC 62 0 [63, 58, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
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
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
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
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h23 h35 h40 h56 h64 h76 h79 h80 h84 h92 h93 h99 h108 h120 h127
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u39 := (R u40 (R u35 (R u7 Z1984 7) 35) 40)
  have u104 := (R u40 Z2030 40)
  have u44 := (R u108 Z2242 108)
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
  have u3 := (R u35 (R u7 (R u1 Z101 1) 7) 35)
  have good : Claims4 f s42544 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3808,Z7226,(R u1 Z4 1)⟩,⟨Z909,(R (R (R Z4891 u56 56) u76 76) u120 120),Z909,Z909⟩,⟨(R u35 Z1822 35),(R Z5564 u93 93),(R u35 Z1822 35),(R u35 Z1822 35)⟩,⟨Z2771,Z6444,Z2771,Z2771⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4275,Z7569,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1119,(R (R Z5205 u56 56) u120 120),Z1119,Z1119⟩,⟨Z2083,Z5693,Z2083,Z2083⟩,⟨(R Z3069 u127 127),(R Z6738 u92 92),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z436,(R (R Z4579 u56 56) u120 120),Z7775,Z436⟩,⟨Z1349,(R Z5372 u127 127),Z1349,Z1349⟩,⟨Z2342,Z5823,Z2342,Z2342⟩,⟨Z3413,Z6860,Z3413,Z3413⟩⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),(R Z4793 u76 76),(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨Z1611,(R Z5463 u127 127),Z1611,Z1611⟩,⟨Z2589,Z6078,Z2589,Z2589⟩,⟨Z3591,Z7040,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3859,Z7257,(R u65 Z25 65)⟩,⟨(R u84 Z1000 84),Z4947,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R Z1893 u39 39),Z5598,(R Z1893 u39 39),(R Z1893 u39 39)⟩,⟨(R (R Z2873 u120 120) u127 127),Z6504,(R (R Z2873 u120 120) u127 127),(R (R Z2873 u120 120) u127 127)⟩⟩,⟨⟨Z290,(R (R Z4360 u56 56) u120 120),Z7620,Z290⟩,⟨(R u71 Z1174 71),Z5243,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2131,Z5719,Z2131,Z2131⟩,⟨(R u126 Z3208 126),Z6762,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z485,(R Z4648 u127 127),Z485,Z485⟩,⟨(R Z1392 u92 92),(R (R Z5400 u56 56) u120 120),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2401,(R (R Z5850 u56 56) u120 120),Z2401,Z2401⟩,⟨Z3446,Z6893,Z3446,Z3446⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4813 u76 76) u93 93),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1703 65),(R (R Z5491 u56 56) u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u35 Z2625 35),Z6148,(R u35 Z2625 35),(R u35 Z2625 35)⟩,⟨Z3644,Z7089,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4015 u76 76),Z7337,(R u1 Z41 1)⟩,⟨Z1032,Z4991,Z1032,Z1032⟩,⟨Z1920,(R Z5642 u127 127),Z1920,Z1920⟩,⟨(R u121 Z2953 121),(R Z6568 u92 92),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4420 u93 93) u127 127),Z7676,(R u71 Z326 71)⟩,⟨(R Z1232 u120 120),(R Z5284 u127 127),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u35 Z2200 35),(R (R Z5758 u56 56) u120 120),(R u35 Z2200 35),(R u35 Z2200 35)⟩,⟨Z3320,Z6806,Z3320,Z3320⟩⟩,⟨⟨(R (R Z540 u76 76) u79 79),(R (R Z4712 u56 56) u120 120),(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨Z1459,(R Z5420 u93 93),Z1459,Z1459⟩,⟨(R (R Z2450 u79 79) u127 127),(R (R Z5869 u56 56) u120 120),(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,⟨Z3503,Z6920,Z3503,Z3503⟩⟩,⟨⟨(R u1 Z825 1),(R Z4843 u76 76),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1739,(R Z5513 u93 93),Z1739,Z1739⟩,⟨Z2668,Z6244,Z2668,Z2668⟩,⟨Z3694,(R Z7131 u92 92),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4100,Z7492,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1082,(R (R Z5033 u56 56) u120 120),Z1082,Z1082⟩,⟨(R Z1972 u104 104),Z5663,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z3018,Z6713,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4502 u56 56) u120 120),(R Z7735 u92 92),(R u71 Z366 71)⟩,⟨Z1302,Z5319,Z1302,Z1302⟩,⟨(R u108 Z2280 108),Z5800,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3357,Z6831,Z3357,Z3357⟩⟩,⟨⟨Z611,(R Z4739 u76 76),Z611,Z611⟩,⟨Z1556,Z5437,Z1556,Z1556⟩,⟨(R u121 Z2538 121),Z6008,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3563,(R Z6993 u92 92),Z3563,Z3563⟩⟩,⟨⟨Z884,(R (R Z4867 u76 76) u127 127),Z884,Z884⟩,⟨Z1760,(R Z5537 u93 93),Z1760,Z1760⟩,⟨Z2719,(R Z6362 u92 92),Z2719,Z2719⟩,⟨Z3756,Z7180,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3823,Z7232,(R u1 Z12 1)⟩,⟨(R (R (R Z938 u3 3) u20 20) u23 23),(R (R (R Z4898 u56 56) u76 76) u120 120),(R (R (R Z938 u3 3) u20 20) u23 23),(R (R (R Z938 u3 3) u20 20) u23 23)⟩,⟨(R u40 Z1830 40),(R (R Z5576 u93 93) u127 127),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u126 Z2815 126),(R Z6456 u92 92),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4303 u56 56) u120 120),Z7582,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1125,Z5209,Z1125,Z1125⟩,⟨(R u57 Z2095 57),Z5698,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z3095 u44 44) u58 58),Z6745,(R (R Z3095 u44 44) u58 58),(R (R Z3095 u44 44) u58 58)⟩⟩,⟨⟨Z453,Z4596,Z7795,Z453⟩,⟨Z1364,Z5380,Z1364,Z1364⟩,⟨Z2347,Z5828,Z2347,Z2347⟩,⟨Z3422,Z6872,Z3422,Z3422⟩⟩,⟨⟨(R u80 Z680 80),(R Z4797 u76 76),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1634,(R Z5472 u127 127),Z1634,Z1634⟩,⟨Z2599,Z6100,Z2599,Z2599⟩,⟨Z3606,Z7045,Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3868,Z7264,(R u65 Z29 65)⟩,⟨(R u84 Z1008 84),(R Z4952 u93 93),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1898,Z5620,Z1898,Z1898⟩,⟨(R Z2877 u127 127),Z6528,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨Z295,(R Z4376 u93 93),Z7637,Z295⟩,⟨(R (R Z1203 u20 20) u23 23),(R (R Z5255 u56 56) u120 120),(R (R Z1203 u20 20) u23 23),(R (R Z1203 u20 20) u23 23)⟩,⟨(R (R Z2160 u44 44) u58 58),(R Z5731 u127 127),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨(R u64 Z3220 64),Z6770,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R Z489 u76 76),(R Z4672 u127 127),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1398,(R (R Z5405 u56 56) u120 120),Z1398,Z1398⟩,⟨Z2408,Z5855,Z2408,Z2408⟩,⟨Z3454,Z6900,Z3454,Z3454⟩⟩,⟨⟨(R u80 Z799 80),(R (R Z4824 u76 76) u93 93),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨Z1717,(R (R Z5500 u56 56) u120 120),Z1717,Z1717⟩,⟨(R u35 Z2633 35),Z6180,(R u35 Z2633 35),(R u35 Z2633 35)⟩,⟨Z3651,Z7107,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4038 u56 56) u76 76) u120 120),(R Z7356 u92 92),(R u1 Z45 1)⟩,⟨(R Z1049 u23 23),Z5010,(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨Z1924,(R (R Z5647 u56 56) u120 120),Z1924,Z1924⟩,⟨(R u121 Z2957 121),Z6592,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R (R Z4459 u56 56) u120 120),(R Z7691 u92 92),(R (R u71 Z333 71) u79 79)⟩,⟨(R u57 Z1248 57),Z5294,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u108 Z2222 108),(R Z5778 u127 127),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3324,Z6810,Z3324,Z3324⟩⟩,⟨⟨Z548,(R (R Z4722 u56 56) u120 120),Z548,Z548⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5424 u93 93),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2454,Z5956,Z2454,Z2454⟩,⟨Z3519,Z6953,Z3519,Z3519⟩⟩,⟨⟨(R u65 Z845 65),(R Z4849 u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1744,(R (R (R Z5518 u56 56) u93 93) u120 120),Z1744,Z1744⟩,⟨(R (R Z2689 u20 20) u56 56),(R Z6256 u92 92),(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩,⟨Z3710,Z7139,Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z156,Z4220,(R Z7512 u92 92),Z156⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z5048 u56 56) u120 120),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R Z1976 u104 104),Z5672,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u57 Z3022 57),Z6718,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4520,(R Z7742 u92 92),(R u1 Z392 1)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5327 u93 93),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R u108 (R Z2291 u76 76) 108),(R (R Z5808 u56 56) u120 120),(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,⟨Z3375,(R Z6839 u92 92),Z3375,Z3375⟩⟩,⟨⟨Z620,(R Z4747 u76 76),Z620,Z620⟩,⟨Z1569,Z5441,Z1569,Z1569⟩,⟨(R u121 Z2547 121),Z6028,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3569,(R Z7000 u92 92),Z3569,Z3569⟩⟩,⟨⟨(R u84 Z891 84),(R (R (R Z4873 u56 56) u76 76) u120 120),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1764,(R (R Z5541 u93 93) u127 127),Z1764,Z1764⟩,⟨(R (R Z2744 u54 54) u61 61),Z6392,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3778,Z7202,Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3833,Z7242,(R u1 Z16 1)⟩,⟨(R u84 Z945 84),(R (R Z4903 u76 76) u127 127),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u108 Z1859 108),(R (R (R Z5581 u56 56) u93 93) u120 120),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2836,Z6472,Z2836,Z2836⟩⟩,⟨⟨Z263,Z4320,(R Z7594 u92 92),Z263⟩,⟨(R u71 Z1158 71),(R Z5222 u93 93),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2115 121),(R (R Z5702 u56 56) u120 120),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6751,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z461,(R (R Z4610 u56 56) u120 120),Z7842,Z461⟩,⟨Z1384,(R (R Z5387 u56 56) u120 120),Z1384,Z1384⟩,⟨(R u126 Z2384 126),(R (R Z5835 u56 56) u120 120),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3428,Z6884,Z3428,Z3428⟩⟩,⟨⟨(R u80 Z691 80),(R Z4802 u76 76),(R u80 Z691 80),(R u80 Z691 80)⟩,⟨(R (R Z1654 u92 92) u128 128),Z5479,(R (R Z1654 u92 92) u128 128),(R (R Z1654 u92 92) u128 128)⟩,⟨Z2608,Z6120,Z2608,Z2608⟩,⟨Z3611,(R Z7058 u92 92),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z3976 u76 76),Z7281,(R u65 Z33 65)⟩,⟨(R (R u84 Z1017 84) u92 92),(R (R Z4963 u56 56) u120 120),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨Z1903,(R (R Z5629 u56 56) u120 120),Z1903,Z1903⟩,⟨(R u57 Z2945 57),(R Z6540 u92 92),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4396 u93 93),(R Z7650 u92 92),(R u7 Z304 7)⟩,⟨(R (R Z1208 u20 20) u56 56),(R Z5267 u127 127),(R (R Z1208 u20 20) u56 56),(R (R Z1208 u20 20) u56 56)⟩,⟨(R u108 Z2166 108),(R Z5742 u127 127),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u64 (R u62 Z3267 62) 64),Z6777,(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨Z493,Z4688,Z493,Z493⟩,⟨Z1406,(R (R Z5412 u56 56) u120 120),Z1406,Z1406⟩,⟨(R Z2423 u39 39),(R (R Z5860 u56 56) u120 120),(R Z2423 u39 39),(R Z2423 u39 39)⟩,⟨Z3489,Z6906,Z3489,Z3489⟩⟩,⟨⟨(R u80 (R (R Z806 u76 76) u79 79) 80),(R Z4834 u76 76),(R u80 (R (R Z806 u76 76) u79 79) 80),(R u80 (R (R Z806 u76 76) u79 79) 80)⟩,⟨Z1726,(R Z5505 u127 127),Z1726,Z1726⟩,⟨Z2657,(R Z6194 u92 92),Z2657,Z2657⟩,⟨Z3666,Z7115,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4056,Z7364,(R u65 Z65 65)⟩,⟨(R Z1071 u93 93),Z5017,(R Z1071 u93 93),(R Z1071 u93 93)⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R (R Z5651 u56 56) u120 120) u127 127),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z2961 121),Z6620,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u40 (R u7 Z338 7) 40),Z4476,Z7699,(R u40 (R u7 Z338 7) 40)⟩,⟨(R u121 Z1270 121),(R (R Z5304 u56 56) u120 120),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2241 u99 99),(R (R (R Z5787 u56 56) u120 120) u127 127),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3328,Z6818,Z3328,Z3328⟩⟩,⟨⟨(R (R Z569 u16 16) u44 44),(R (R (R Z4727 u56 56) u120 120) u127 127),(R (R Z569 u16 16) u44 44),(R (R Z569 u16 16) u44 44)⟩,⟨(R u126 Z1541 126),(R (R (R Z5428 u56 56) u93 93) u120 120),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2507,Z5976,Z2507,Z2507⟩,⟨Z3527,Z6968,Z3527,Z3527⟩⟩,⟨⟨(R u65 Z853 65),(R (R (R Z4856 u56 56) u76 76) u120 120),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1752,(R Z5522 u93 93),Z1752,Z1752⟩,⟨(R u84 Z2696 84),Z6272,(R u84 Z2696 84),(R u84 Z2696 84)⟩,⟨Z3716,Z7151,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),(R (R Z4243 u56 56) u120 120),(R Z7528 u92 92),(R (R Z164 u3 3) u20 20)⟩,⟨Z1106,(R (R (R Z5055 u56 56) u120 120) u127 127),Z1106,Z1106⟩,⟨(R (R Z2024 u99 99) u104 104),(R Z5679 u127 127),(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,⟨(R u57 Z3033 57),Z6722,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4540,(R Z7756 u92 92),(R u65 Z418 65)⟩,⟨(R Z1336 u92 92),Z5344,(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨Z2295,(R (R Z5814 u56 56) u120 120),Z2295,Z2295⟩,⟨Z3382,(R Z6846 u92 92),Z3382,Z3382⟩⟩,⟨⟨Z625,(R Z4768 u76 76),Z625,Z625⟩,⟨(R Z1579 u23 23),(R Z5453 u127 127),(R Z1579 u23 23),(R Z1579 u23 23)⟩,⟨Z2556,Z6040,Z2556,Z2556⟩,⟨Z3575,Z7008,Z3575,Z3575⟩⟩,⟨⟨Z899,(R Z4877 u76 76),Z899,Z899⟩,⟨(R u35 Z1779 35),(R (R Z5550 u93 93) u127 127),(R u35 Z1779 35),(R u35 Z1779 35)⟩,⟨Z2755,(R Z6410 u92 92),Z2755,Z2755⟩,⟨Z3793,Z7206,Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3840,(R Z7251 u92 92),(R u65 Z20 65)⟩,⟨(R u84 Z952 84),Z4937,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1871,(R (R (R (R Z5585 u56 56) u93 93) u120 120) u127 127),Z1871,Z1871⟩,⟨(R (R Z2851 u23 23) u39 39),Z6492,(R (R Z2851 u23 23) u39 39),(R (R Z2851 u23 23) u39 39)⟩⟩,⟨⟨Z270,Z4340,Z7599,Z270⟩,⟨(R u71 Z1167 71),(R Z5231 u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2123 121),Z5712,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 Z3204 126),Z6755,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z473,(R Z4620 u127 127),Z473,Z473⟩,⟨(R Z1388 u92 92),(R (R Z5394 u56 56) u120 120),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u126 Z2391 126),Z5841,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3439,Z6889,Z3439,Z3439⟩⟩,⟨⟨Z703,(R Z4809 u76 76),Z703,Z703⟩,⟨(R u35 (R u1 Z1672 1) 35),Z5484,(R u35 (R u1 Z1672 1) 35),(R u35 (R u1 Z1672 1) 35)⟩,⟨Z2613,(R Z6130 u92 92),Z2613,Z2613⟩,⟨Z3633,Z7083,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4004 u76 76),(R Z7322 u92 92),(R u1 Z37 1)⟩,⟨(R (R u84 Z1022 84) u92 92),(R (R (R Z4976 u56 56) u93 93) u120 120),(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,⟨Z1911,Z5636,Z1911,Z1911⟩,⟨(R u121 Z2949 121),(R Z6560 u92 92),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z319 71),(R (R (R Z4411 u56 56) u93 93) u120 120),Z7658,(R u71 Z319 71)⟩,⟨(R u84 Z1219 84),Z5278,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u108 Z2177 108),(R (R Z5750 u56 56) u120 120),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u64 (R u62 Z3280 62) 64),Z6797,(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨(R Z515 u3 3),(R (R Z4700 u56 56) u120 120),(R Z515 u3 3),(R Z515 u3 3)⟩,⟨(R Z1415 u20 20),(R (R (R Z5416 u56 56) u120 120) u127 127),(R Z1415 u20 20),(R Z1415 u20 20)⟩,⟨Z2429,(R Z5865 u127 127),Z2429,Z2429⟩,⟨Z3496,Z6911,Z3496,Z3496⟩⟩,⟨⟨Z811,(R Z4839 u76 76),Z811,Z811⟩,⟨Z1735,(R Z5509 u93 93),Z1735,Z1735⟩,⟨(R Z2663 u99 99),Z6212,(R Z2663 u99 99),(R Z2663 u99 99)⟩,⟨Z3677,Z7125,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4083,Z7385,(R u65 Z69 65)⟩,⟨(R Z1075 u93 93),(R (R Z5026 u56 56) u120 120),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨Z1960,Z5655,Z1960,Z1960⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6668,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z361 71),Z4486,Z7721,(R u71 Z361 71)⟩,⟨(R Z1282 u93 93),(R (R (R Z5311 u56 56) u120 120) u127 127),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u108 Z2273 108),Z5794,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3351,Z6823,Z3351,Z3351⟩⟩,⟨⟨Z602,(R Z4734 u76 76),Z602,Z602⟩,⟨(R u126 Z1546 126),Z5432,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u57 Z2518 57),(R Z5990 u92 92),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3546,Z6976,Z3546,Z3546⟩⟩,⟨⟨Z864,(R Z4863 u76 76),Z864,Z864⟩,⟨Z1756,(R (R Z5531 u93 93) u127 127),Z1756,Z1756⟩,⟨(R u84 Z2707 84),Z6292,(R u84 Z2707 84),(R u84 Z2707 84)⟩,⟨Z3738,Z7172,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z4252 u127 127),Z7538,(R u84 Z186 84)⟩,⟨Z1114,Z5198,Z1114,Z1114⟩,⟨(R (R u40 (R Z2053 u39 39) 40) u56 56),(R (R Z5684 u56 56) u120 120),(R (R u40 (R Z2053 u39 39) 40) u56 56),(R (R u40 (R Z2053 u39 39) 40) u56 56)⟩,⟨(R u121 Z3048 121),Z6732,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4564,(R Z7767 u92 92),(R u65 Z427 65)⟩,⟨(R Z1340 u92 92),Z5357,(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨(R (R Z2318 u46 46) u61 61),Z5818,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3388,Z6853,Z3388,Z3388⟩⟩,⟨⟨(R Z650 u93 93),(R (R Z4783 u76 76) u127 127),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R (R (R Z1603 u79 79) u93 93) u127 127),Z5458,(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6060,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3583,Z7025,Z3583,Z3583⟩⟩,⟨⟨(R u84 Z904 84),(R (R Z4882 u76 76) u127 127),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R (R u35 (R Z1791 u3 3) 35) u39 39),(R (R Z5558 u93 93) u127 127),(R (R u35 (R Z1791 u3 3) 35) u39 39),(R (R u35 (R Z1791 u3 3) 35) u39 39)⟩,⟨Z2766,Z6426,Z2766,Z2766⟩,⟨Z3801,Z7219,Z3801,Z3801⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3809,Z7227,(R u1 Z5 1)⟩,⟨Z910,(R (R Z4893 u76 76) u127 127),Z910,Z910⟩,⟨(R u40 (R u35 Z1824 35) 40),(R (R Z5565 u93 93) u127 127),(R u40 (R u35 Z1824 35) 40),(R u40 (R u35 Z1824 35) 40)⟩,⟨(R u126 Z2803 126),Z6448,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4276,Z7572,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1121,Z5206,Z1121,Z1121⟩,⟨(R u57 Z2086 57),(R (R Z5695 u56 56) u120 120),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3071,Z6739,Z3071,Z3071⟩⟩,⟨⟨Z440,(R Z4588 u127 127),Z7784,Z440⟩,⟨Z1351,Z5376,Z1351,Z1351⟩,⟨Z2344,Z5824,Z2344,Z2344⟩,⟨Z3415,Z6861,Z3415,Z3415⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4794 u76 76),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u64 Z1613 64),Z5465,(R u64 Z1613 64),(R u64 Z1613 64)⟩,⟨Z2590,Z6080,Z2590,Z2590⟩,⟨Z3593,Z7041,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3861,Z7259,(R u65 Z26 65)⟩,⟨(R u84 Z1002 84),(R (R Z4949 u56 56) u120 120),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R Z1894 u39 39),(R Z5607 u127 127),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R Z2874 u120 120),Z6510,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨Z291,Z4364,Z7621,Z291⟩,⟨(R u71 Z1175 71),(R (R Z5244 u56 56) u120 120),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2136,Z5723,Z2136,Z2136⟩,⟨(R u126 Z3209 126),Z6766,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z486,(R (R Z4662 u56 56) u120 120),Z486,Z486⟩,⟨Z1393,Z5401,Z1393,Z1393⟩,⟨Z2402,(R (R (R Z5851 u56 56) u120 120) u127 127),Z2402,Z2402⟩,⟨Z3447,Z6895,Z3447,Z3447⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4816 u76 76) u93 93),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1704 65),(R (R Z5496 u56 56) u120 120),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u35 Z2629 35),Z6160,(R u35 Z2629 35),(R u35 Z2629 35)⟩,⟨Z3645,Z7092,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4016 u76 76),Z7342,(R u1 Z42 1)⟩,⟨(R Z1044 u23 23),(R (R Z4999 u56 56) u120 120),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨Z1921,Z5643,Z1921,Z1921⟩,⟨(R u121 Z2954 121),Z6572,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z328 71),Z4424,Z7685,(R u71 Z328 71)⟩,⟨Z1235,Z5288,Z1235,Z1235⟩,⟨(R u35 Z2207 35),(R (R Z5765 u56 56) u120 120),(R u35 Z2207 35),(R u35 Z2207 35)⟩,⟨Z3321,Z6807,Z3321,Z3321⟩⟩,⟨⟨(R (R Z541 u76 76) u79 79),(R Z4718 u127 127),(R (R Z541 u76 76) u79 79),(R (R Z541 u76 76) u79 79)⟩,⟨Z1461,(R Z5421 u93 93),Z1461,Z1461⟩,⟨(R (R Z2451 u79 79) u127 127),(R (R (R Z5870 u56 56) u120 120) u127 127),(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,⟨Z3505,(R Z6922 u92 92),Z3505,Z3505⟩⟩,⟨⟨(R u1 Z827 1),(R Z4845 u76 76),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1740,(R Z5515 u93 93),Z1740,Z1740⟩,⟨Z2669,Z6248,Z2669,Z2669⟩,⟨Z3696,(R Z7134 u92 92),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4108,Z7495,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1088,(R (R Z5039 u56 56) u120 120),Z1088,Z1088⟩,⟨(R Z1973 u104 104),Z5664,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u57 Z3019 57),Z6714,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R (R Z4503 u56 56) u120 120),(R Z7738 u92 92),(R u80 (R u71 Z368 71) 80)⟩,⟨(R (R Z1310 u30 30) u58 58),Z5321,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u108 Z2282 108),Z5802,(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z3359,Z6833,Z3359,Z3359⟩⟩,⟨⟨Z612,(R Z4743 u76 76),Z612,Z612⟩,⟨Z1557,Z5438,Z1557,Z1557⟩,⟨(R u121 Z2541 121),Z6020,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3564,(R Z6995 u92 92),Z3564,Z3564⟩⟩,⟨⟨(R Z885 u20 20),(R Z4868 u76 76),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1761,(R Z5538 u93 93),Z1761,Z1761⟩,⟨Z2735,(R Z6364 u92 92),Z2735,Z2735⟩,⟨Z3763,Z7182,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3824,Z7235,(R u1 Z13 1)⟩,⟨(R (R (R Z940 u3 3) u20 20) u23 23),(R Z4899 u76 76),(R (R (R Z940 u3 3) u20 20) u23 23),(R (R (R Z940 u3 3) u20 20) u23 23)⟩,⟨(R u40 Z1831 40),(R Z5577 u93 93),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u126 Z2816 126),Z6460,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4308,(R Z7588 u92 92),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1126,Z5218,Z1126,Z1126⟩,⟨(R u57 Z2097 57),(R (R Z5699 u56 56) u120 120),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u108 Z3105 108),Z6746,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z456,Z4602,Z7796,Z456⟩,⟨Z1365,(R Z5381 u127 127),Z1365,Z1365⟩,⟨(R u126 Z2377 126),(R (R Z5829 u56 56) u120 120),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3424,Z6881,Z3424,Z3424⟩⟩,⟨⟨Z683,(R (R Z4798 u76 76) u127 127),Z683,Z683⟩,⟨(R u80 Z1635 80),Z5473,(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨Z2602,Z6104,Z2602,Z2602⟩,⟨Z3608,Z7047,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3875,Z7266,(R u65 Z30 65)⟩,⟨(R u84 Z1009 84),Z4953,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1899,(R (R Z5622 u56 56) u120 120),Z1899,Z1899⟩,⟨(R u57 Z2939 57),Z6532,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z296,(R Z4380 u93 93),(R Z7643 u92 92),Z296⟩,⟨(R (R (R Z1204 u20 20) u23 23) u56 56),Z5258,(R (R (R Z1204 u20 20) u23 23) u56 56),(R (R (R Z1204 u20 20) u23 23) u56 56)⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R Z5735 u56 56) u120 120),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u64 Z3221 64),Z6771,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R Z490 u76 76),(R (R Z4682 u56 56) u120 120),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1400,(R Z5407 u127 127),Z1400,Z1400⟩,⟨Z2411,(R Z5856 u127 127),Z2411,Z2411⟩,⟨Z3456,Z6901,Z3456,Z3456⟩⟩,⟨⟨(R u80 Z800 80),(R (R (R Z4825 u76 76) u93 93) u127 127),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1720,(R Z5502 u127 127),Z1720,Z1720⟩,⟨Z2643,Z6184,Z2643,Z2643⟩,⟨Z3661,(R Z7108 u92 92),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4040 u56 56) u76 76) u120 120),(R Z7359 u92 92),(R u65 Z62 65)⟩,⟨Z1056,Z5013,Z1056,Z1056⟩,⟨(R u40 Z1925 40),Z5648,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u121 Z2958 121),Z6596,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z334,Z4464,(R Z7694 u92 92),Z334⟩,⟨(R u57 Z1253 57),(R (R Z5295 u56 56) u120 120),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u108 Z2225 108),(R (R Z5780 u56 56) u120 120),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3325,Z6812,Z3325,Z3325⟩⟩,⟨⟨Z549,(R (R Z4723 u56 56) u120 120),Z549,Z549⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5425 u93 93),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u64 (R u40 Z2462 40) 64),Z5960,(R u64 (R u40 Z2462 40) 64),(R u64 (R u40 Z2462 40) 64)⟩,⟨Z3521,(R Z6961 u92 92),Z3521,Z3521⟩⟩,⟨⟨(R u65 Z847 65),(R Z4852 u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1746,(R Z5519 u93 93),Z1746,Z1746⟩,⟨(R Z2690 u20 20),Z6260,(R Z2690 u20 20),(R Z2690 u20 20)⟩,⟨Z3712,Z7146,Z3712,Z3712⟩⟩⟩,⟨⟨⟨Z159,Z4224,Z7516,Z159⟩,⟨Z1103,(R (R Z5051 u56 56) u120 120),Z1103,Z1103⟩,⟨(R u71 Z2018 71),Z5673,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3029 57),Z6719,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4524,(R Z7745 u92 92),(R u1 Z398 1)⟩,⟨Z1319,(R Z5330 u93 93),Z1319,Z1319⟩,⟨(R u108 (R Z2292 u76 76) 108),Z5809,(R u108 (R Z2292 u76 76) 108),(R u108 (R Z2292 u76 76) 108)⟩,⟨Z3376,(R Z6840 u92 92),Z3376,Z3376⟩⟩,⟨⟨Z621,(R (R (R Z4748 u56 56) u76 76) u120 120),Z621,Z621⟩,⟨(R Z1574 u23 23),(R Z5442 u127 127),(R Z1574 u23 23),(R Z1574 u23 23)⟩,⟨(R u121 Z2548 121),Z6030,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3570,Z7001,Z3570,Z3570⟩⟩,⟨⟨(R u84 Z892 84),(R Z4874 u76 76),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u35 Z1767 35),(R Z5542 u93 93),(R u35 Z1767 35),(R u35 Z1767 35)⟩,⟨Z2746,Z6400,Z2746,Z2746⟩,⟨Z3780,Z7203,Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3835,Z7245,(R u1 Z17 1)⟩,⟨(R u84 Z947 84),Z4921,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1860,(R Z5582 u93 93),Z1860,Z1860⟩,⟨(R (R Z2846 u39 39) u56 56),Z6484,(R (R Z2846 u39 39) u56 56),(R (R Z2846 u39 39) u56 56)⟩⟩,⟨⟨Z267,Z4322,(R Z7595 u92 92),Z267⟩,⟨(R u71 Z1161 71),(R Z5224 u93 93),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2117 121),(R Z5704 u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3197 126),Z6752,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z462,(R (R Z4612 u56 56) u120 120),Z7852,Z462⟩,⟨Z1385,(R Z5389 u127 127),Z1385,Z1385⟩,⟨(R u126 Z2386 126),(R (R (R Z5836 u56 56) u120 120) u127 127),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3430,Z6885,Z3430,Z3430⟩⟩,⟨⟨(R u80 Z692 80),(R Z4803 u76 76),(R u80 Z692 80),(R u80 Z692 80)⟩,⟨Z1659,(R Z5480 u127 127),Z1659,Z1659⟩,⟨Z2610,Z6124,Z2610,Z2610⟩,⟨Z3613,Z7060,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3984 u76 76),Z7290,(R u65 Z34 65)⟩,⟨(R (R u84 Z1018 84) u92 92),(R Z4965 u127 127),(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,⟨Z1905,Z5630,Z1905,Z1905⟩,⟨(R u57 Z2946 57),(R Z6546 u92 92),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4400 u93 93),(R Z7651 u92 92),(R u7 Z308 7)⟩,⟨(R u84 Z1209 84),(R (R Z5274 u56 56) u120 120),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2171,(R (R Z5744 u56 56) u120 120),Z2171,Z2171⟩,⟨(R u64 (R u62 Z3268 62) 64),Z6794,(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨Z500,Z4696,Z500,Z500⟩,⟨Z1407,Z5413,Z1407,Z1407⟩,⟨(R Z2425 u39 39),(R (R (R Z5861 u56 56) u120 120) u127 127),(R Z2425 u39 39),(R Z2425 u39 39)⟩,⟨Z3491,(R Z6907 u92 92),Z3491,Z3491⟩⟩,⟨⟨(R u80 (R (R Z807 u76 76) u79 79) 80),(R (R (R Z4835 u56 56) u76 76) u120 120),(R u80 (R (R Z807 u76 76) u79 79) 80),(R u80 (R (R Z807 u76 76) u79 79) 80)⟩,⟨Z1729,(R (R Z5506 u56 56) u120 120),Z1729,Z1729⟩,⟨(R Z2660 u99 99),(R Z6196 u92 92),(R Z2660 u99 99),(R Z2660 u99 99)⟩,⟨Z3668,(R Z7118 u92 92),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4060,Z7367,(R u65 Z66 65)⟩,⟨Z1072,(R (R Z5018 u56 56) u120 120),Z1072,Z1072⟩,⟨Z1955,(R Z5652 u127 127),Z1955,Z1955⟩,⟨(R u121 Z2962 121),Z6628,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z340 7),Z4478,Z7703,(R u7 Z340 7)⟩,⟨(R u121 Z1271 121),(R (R Z5307 u56 56) u120 120),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u108 Z2269 108),Z5789,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3333,(R Z6819 u92 92),Z3333,Z3333⟩⟩,⟨⟨(R (R Z572 u16 16) u44 44),(R (R (R Z4728 u56 56) u120 120) u127 127),(R (R Z572 u16 16) u44 44),(R (R Z572 u16 16) u44 44)⟩,⟨(R u126 Z1542 126),(R Z5429 u93 93),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u57 Z2509 57),Z5980,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3531,(R Z6972 u92 92),Z3531,Z3531⟩⟩,⟨⟨(R u65 Z854 65),(R Z4857 u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1753,(R Z5524 u93 93),Z1753,Z1753⟩,⟨Z2700,Z6284,Z2700,Z2700⟩,⟨Z3733,Z7160,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R (R Z165 u3 3) u20 20),(R (R Z4244 u56 56) u120 120),(R Z7529 u92 92),(R (R Z165 u3 3) u20 20)⟩,⟨Z1107,(R Z5056 u127 127),Z1107,Z1107⟩,⟨(R u40 Z2041 40),Z5680,(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨(R u57 Z3034 57),Z6723,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4543 u56 56) u120 120),(R Z7757 u92 92),(R u65 Z421 65)⟩,⟨(R Z1337 u92 92),Z5346,(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨Z2308,(R (R (R Z5815 u56 56) u120 120) u127 127),Z2308,Z2308⟩,⟨Z3384,(R Z6847 u92 92),Z3384,Z3384⟩⟩,⟨⟨Z632,(R Z4774 u76 76),Z632,Z632⟩,⟨Z1584,Z5454,Z1584,Z1584⟩,⟨Z2560,Z6048,Z2560,Z2560⟩,⟨Z3579,Z7010,Z3579,Z3579⟩⟩,⟨⟨(R u84 Z901 84),(R Z4879 u76 76),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R (R u35 (R Z1787 u3 3) 35) u39 39),(R Z5551 u93 93),(R (R u35 (R Z1787 u3 3) 35) u39 39),(R (R u35 (R Z1787 u3 3) 35) u39 39)⟩,⟨Z2758,(R Z6412 u92 92),Z2758,Z2758⟩,⟨Z3795,Z7207,Z3795,Z3795⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3841,(R Z7254 u92 92),(R u65 Z21 65)⟩,⟨Z969,Z4939,Z969,Z969⟩,⟨Z1876,(R (R Z5586 u93 93) u127 127),Z1876,Z1876⟩,⟨Z2863,(R Z6494 u92 92),Z2863,Z2863⟩⟩,⟨⟨Z272,Z4350,Z7602,Z272⟩,⟨(R u71 Z1169 71),(R (R (R Z5232 u56 56) u93 93) u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2125 121),(R (R Z5714 u56 56) u120 120),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 Z3205 126),Z6756,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z476,Z4624,Z476,Z476⟩,⟨(R Z1389 u92 92),Z5395,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u126 Z2393 126),(R Z5842 u127 127),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3441,Z6890,Z3441,Z3441⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z4810 u56 56) u76 76) u120 120),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1692 65),(R (R Z5485 u56 56) u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u35 Z2619 35),(R Z6132 u92 92),(R u35 Z2619 35),(R u35 Z2619 35)⟩,⟨Z3635,Z7084,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4008 u76 76),Z7323,(R u1 Z38 1)⟩,⟨Z1023,(R (R Z4978 u93 93) u127 127),Z1023,Z1023⟩,⟨Z1914,(R Z5637 u127 127),Z1914,Z1914⟩,⟨(R u121 Z2950 121),(R Z6562 u92 92),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z4412 u56 56) u93 93) u120 120),Z7659,(R u71 Z321 71)⟩,⟨(R u84 Z1220 84),Z5281,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2180,(R (R (R Z5751 u56 56) u120 120) u127 127),Z2180,Z2180⟩,⟨Z3317,Z6798,Z3317,Z3317⟩⟩,⟨⟨(R Z517 u3 3),Z4704,(R Z517 u3 3),(R Z517 u3 3)⟩,⟨(R Z1416 u20 20),(R Z5417 u127 127),(R Z1416 u20 20),(R Z1416 u20 20)⟩,⟨Z2432,(R (R Z5866 u56 56) u120 120),Z2432,Z2432⟩,⟨Z3498,Z6914,Z3498,Z3498⟩⟩,⟨⟨(R u1 Z814 1),(R Z4840 u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1736,(R Z5510 u93 93),Z1736,Z1736⟩,⟨(R Z2664 u99 99),Z6224,(R Z2664 u99 99),(R Z2664 u99 99)⟩,⟨Z3689,Z7127,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4084,Z7386,(R u65 Z70 65)⟩,⟨Z1076,Z5027,Z1076,Z1076⟩,⟨Z1968,Z5658,Z1968,Z1968⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6672,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z4488,Z7722,(R u80 (R u71 Z362 71) 80)⟩,⟨Z1288,(R Z5312 u127 127),Z1288,Z1288⟩,⟨(R u108 Z2274 108),(R Z5795 u127 127),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3352,Z6828,Z3352,Z3352⟩⟩,⟨⟨Z603,(R Z4736 u76 76),Z603,Z603⟩,⟨(R Z1547 u93 93),Z5433,(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨(R u57 Z2521 57),(R Z5992 u92 92),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3547,(R Z6982 u92 92),Z3547,Z3547⟩⟩,⟨⟨Z869,(R Z4864 u76 76),Z869,Z869⟩,⟨Z1757,(R Z5532 u93 93),Z1757,Z1757⟩,⟨(R u84 Z2708 84),Z6352,(R u84 Z2708 84),(R u84 Z2708 84)⟩,⟨Z3739,Z7176,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4260 u93 93),Z7543,(R Z189 u76 76)⟩,⟨Z1115,Z5200,Z1115,Z1115⟩,⟨(R (R u40 (R Z2054 u39 39) 40) u56 56),(R Z5686 u127 127),(R (R u40 (R Z2054 u39 39) 40) u56 56),(R (R u40 (R Z2054 u39 39) 40) u56 56)⟩,⟨(R u121 Z3058 121),Z6735,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4570,(R Z7768 u92 92),(R u65 Z428 65)⟩,⟨Z1341,(R (R Z5360 u56 56) u120 120),Z1341,Z1341⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R Z5820 u56 56) u120 120),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3390,Z6854,Z3390,Z3390⟩⟩,⟨⟨(R (R Z651 u79 79) u93 93),(R Z4784 u76 76),(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨(R (R Z1604 u79 79) u127 127),Z5459,(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z6062 u92 92),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3585,Z7026,Z3585,Z3585⟩⟩,⟨⟨(R u84 Z905 84),(R (R (R Z4886 u56 56) u76 76) u120 120),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1818,(R Z5561 u93 93),Z1818,Z1818⟩,⟨Z2767,Z6428,Z2767,Z2767⟩,⟨Z3803,Z7221,Z3803,Z3803⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3818,(R Z7228 u92 92),(R u1 Z6 1)⟩,⟨Z915,(R (R (R Z4895 u56 56) u76 76) u120 120),Z915,Z915⟩,⟨(R u40 (R u35 Z1825 35) 40),(R (R (R Z5569 u56 56) u93 93) u120 120),(R u40 (R u35 Z1825 35) 40),(R u40 (R u35 Z1825 35) 40)⟩,⟨(R u126 Z2806 126),Z6452,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4279,Z7577,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1123,(R Z5207 u127 127),Z1123,Z1123⟩,⟨(R u57 Z2089 57),Z5696,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u64 Z3076 64),Z6740,(R u64 Z3076 64),(R u64 Z3076 64)⟩⟩,⟨⟨Z441,Z4592,Z7785,Z441⟩,⟨Z1358,Z5377,Z1358,Z1358⟩,⟨Z2345,(R (R Z5825 u56 56) u120 120),Z2345,Z2345⟩,⟨Z3417,Z6862,Z3417,Z3417⟩⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),(R Z4795 u76 76),(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨(R u64 Z1615 64),(R (R Z5470 u56 56) u120 120),(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨Z2596,Z6092,Z2596,Z2596⟩,⟨Z3594,(R Z7043 u92 92),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3864,Z7262,(R u65 Z27 65)⟩,⟨(R u84 Z1003 84),Z4950,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R Z1895 u39 39),(R (R Z5614 u56 56) u120 120),(R Z1895 u39 39),(R Z1895 u39 39)⟩,⟨(R (R Z2875 u120 120) u127 127),Z6512,(R (R Z2875 u120 120) u127 127),(R (R Z2875 u120 120) u127 127)⟩⟩,⟨⟨Z293,(R Z4368 u127 127),Z7622,Z293⟩,⟨Z1177,(R Z5246 u127 127),Z1177,Z1177⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R Z5729 u56 56) u120 120),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨(R (R u126 Z3210 126) u128 128),Z6767,(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨(R Z487 u76 76),(R (R Z4663 u56 56) u120 120),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1395,(R Z5402 u127 127),Z1395,Z1395⟩,⟨Z2404,(R Z5852 u127 127),Z2404,Z2404⟩,⟨Z3449,Z6898,Z3449,Z3449⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4818 u76 76) u93 93),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1706 u99 99),(R Z5498 u127 127),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R u35 Z2630 35),Z6168,(R u35 Z2630 35),(R u35 Z2630 35)⟩,⟨Z3647,(R Z7097 u92 92),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4020 u76 76),Z7347,(R u1 Z43 1)⟩,⟨(R Z1046 u23 23),(R Z5001 u127 127),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨Z1922,(R (R Z5644 u56 56) u120 120),Z1922,Z1922⟩,⟨(R u121 Z2955 121),Z6578,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z329 71),Z4452,(R Z7688 u92 92),(R u71 Z329 71)⟩,⟨(R u57 Z1239 57),Z5290,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2212 u44 44),(R (R Z5771 u56 56) u120 120),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3322,(R Z6808 u92 92),Z3322,Z3322⟩⟩,⟨⟨(R Z543 u76 76),(R Z4719 u127 127),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1464,(R Z5422 u93 93),Z1464,Z1464⟩,⟨(R (R Z2452 u79 79) u127 127),(R Z5871 u127 127),(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3506,Z6926,Z3506,Z3506⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z4846 u56 56) u76 76) u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1741,(R Z5516 u93 93),Z1741,Z1741⟩,⟨Z2674,Z6252,Z2674,Z2674⟩,⟨Z3707,(R Z7135 u92 92),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4208,(R Z7502 u92 92),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5044 u56 56) u120 120),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R Z1974 u104 104),Z5666,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u57 Z3020 57),Z6715,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z387,(R (R Z4504 u56 56) u120 120),(R Z7739 u92 92),Z387⟩,⟨(R (R Z1311 u30 30) u58 58),Z5323,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R u108 Z2285 108),(R (R Z5804 u56 56) u120 120),(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3372,Z6836,Z3372,Z3372⟩⟩,⟨⟨Z615,(R Z4745 u76 76),Z615,Z615⟩,⟨Z1560,Z5439,Z1560,Z1560⟩,⟨(R u121 Z2542 121),Z6022,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3566,(R Z6998 u92 92),Z3566,Z3566⟩⟩,⟨⟨(R Z887 u20 20),(R Z4869 u76 76),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1762,(R (R (R Z5539 u56 56) u93 93) u120 120),Z1762,Z1762⟩,⟨(R (R Z2740 u54 54) u61 61),Z6368,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3775,Z7185,Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3825,Z7237,(R u1 Z14 1)⟩,⟨(R (R (R Z942 u3 3) u20 20) u23 23),(R (R (R Z4901 u56 56) u76 76) u120 120),(R (R (R Z942 u3 3) u20 20) u23 23),(R (R (R Z942 u3 3) u20 20) u23 23)⟩,⟨(R u40 Z1837 40),(R (R (R Z5578 u56 56) u93 93) u120 120),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u126 Z2818 126),Z6464,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4312 u127 127),(R Z7589 u92 92),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1127,(R (R Z5219 u56 56) u120 120),Z1127,Z1127⟩,⟨(R u57 Z2099 57),Z5700,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R Z3119 u92 92) u128 128),Z6747,(R (R Z3119 u92 92) u128 128),(R (R Z3119 u92 92) u128 128)⟩⟩,⟨⟨Z459,Z4603,Z7815,Z459⟩,⟨Z1378,Z5382,Z1378,Z1378⟩,⟨(R u126 Z2380 126),(R Z5831 u127 127),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3425,Z6882,Z3425,Z3425⟩⟩,⟨⟨(R u80 Z689 80),(R (R Z4799 u76 76) u93 93),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R u80 Z1640 80),Z5475,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2605,Z6108,Z2605,Z2605⟩,⟨Z3609,Z7051,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3881,Z7269,(R u65 Z31 65)⟩,⟨(R u84 Z1012 84),Z4956,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1900,(R Z5624 u127 127),Z1900,Z1900⟩,⟨(R u57 Z2940 57),(R Z6536 u92 92),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z297,(R Z4383 u93 93),(R Z7646 u92 92),Z297⟩,⟨(R (R (R Z1205 u20 20) u23 23) u56 56),Z5261,(R (R (R Z1205 u20 20) u23 23) u56 56),(R (R (R Z1205 u20 20) u23 23) u56 56)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z5738,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3231,Z6773,Z3231,Z3231⟩⟩,⟨⟨Z491,(R (R Z4683 u56 56) u120 120),Z491,Z491⟩,⟨Z1401,Z5408,Z1401,Z1401⟩,⟨Z2413,(R (R Z5857 u56 56) u120 120),Z2413,Z2413⟩,⟨Z3458,Z6903,Z3458,Z3458⟩⟩,⟨⟨(R u80 Z804 80),(R Z4828 u76 76),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1723,(R (R Z5503 u56 56) u120 120),Z1723,Z1723⟩,⟨Z2646,Z6188,Z2646,Z2646⟩,⟨Z3663,Z7110,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4044 u76 76),(R Z7360 u92 92),(R u65 Z63 65)⟩,⟨Z1062,Z5015,Z1062,Z1062⟩,⟨(R u40 Z1928 40),(R Z5649 u127 127),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u121 Z2959 121),Z6598,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4468 u127 127),(R Z7695 u92 92),(R u7 Z335 7)⟩,⟨(R u57 Z1254 57),Z5296,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2228,(R (R Z5783 u56 56) u120 120),Z2228,Z2228⟩,⟨Z3326,Z6815,Z3326,Z3326⟩⟩,⟨⟨Z554,(R (R Z4724 u56 56) u120 120),Z554,Z554⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5426 u93 93),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u108 (R u80 Z2487 80) 108),Z5964,(R u108 (R u80 Z2487 80) 108),(R u108 (R u80 Z2487 80) 108)⟩,⟨Z3522,Z6963,Z3522,Z3522⟩⟩,⟨⟨(R u65 Z849 65),(R Z4853 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1749,(R (R Z5520 u93 93) u127 127),Z1749,Z1749⟩,⟨(R (R Z2691 u20 20) u56 56),Z6264,(R (R Z2691 u20 20) u56 56),(R (R Z2691 u20 20) u56 56)⟩,⟨Z3713,Z7149,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u20 20),Z4236,(R Z7522 u92 92),(R (R Z162 u3 3) u20 20)⟩,⟨Z1104,(R Z5053 u127 127),Z1104,Z1104⟩,⟨(R u71 Z2019 71),Z5675,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3030 57),Z6720,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z410,Z4528,(R Z7746 u92 92),Z410⟩,⟨Z1322,(R Z5332 u93 93),Z1322,Z1322⟩,⟨(R u108 (R Z2293 u76 76) 108),(R Z5810 u127 127),(R u108 (R Z2293 u76 76) 108),(R u108 (R Z2293 u76 76) 108)⟩,⟨Z3378,(R Z6842 u92 92),Z3378,Z3378⟩⟩,⟨⟨Z623,(R Z4749 u76 76),Z623,Z623⟩,⟨(R Z1577 u23 23),Z5443,(R Z1577 u23 23),(R Z1577 u23 23)⟩,⟨(R u121 Z2550 121),Z6032,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3572,Z7003,Z3572,Z3572⟩⟩,⟨⟨(R u84 Z894 84),(R (R Z4875 u76 76) u127 127),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u35 Z1768 35),(R Z5546 u93 93),(R u35 Z1768 35),(R u35 Z1768 35)⟩,⟨Z2748,Z6404,Z2748,Z2748⟩,⟨Z3782,Z7204,Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z3837,(R Z7248 u92 92),(R (R u1 Z18 1) u3 3)⟩,⟨(R u84 Z948 84),Z4927,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u108 Z1864 108),(R (R Z5583 u93 93) u127 127),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R (R (R Z2848 u23 23) u39 39) u56 56),Z6486,(R (R (R Z2848 u23 23) u39 39) u56 56),(R (R (R Z2848 u23 23) u39 39) u56 56)⟩⟩,⟨⟨Z268,Z4323,(R Z7596 u92 92),Z268⟩,⟨(R u71 Z1163 71),(R Z5226 u93 93),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2119 121),(R (R Z5705 u56 56) u120 120),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3198 126),Z6753,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z464,(R Z4618 u127 127),Z464,Z464⟩,⟨Z1386,Z5390,Z1386,Z1386⟩,⟨(R u126 Z2388 126),(R Z5837 u127 127),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3433,Z6887,Z3433,Z3433⟩⟩,⟨⟨(R u80 Z693 80),(R Z4805 u76 76),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨(R u35 (R u1 Z1663 1) 35),Z5481,(R u35 (R u1 Z1663 1) 35),(R u35 (R u1 Z1663 1) 35)⟩,⟨Z2611,Z6126,Z2611,Z2611⟩,⟨Z3620,Z7062,Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z35,(R Z3988 u76 76),Z7291,Z35⟩,⟨(R (R u84 Z1020 84) u92 92),(R Z4966 u93 93),(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨Z1908,(R Z5631 u127 127),Z1908,Z1908⟩,⟨(R u57 Z2947 57),(R Z6548 u92 92),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R (R u7 (R Z317 u3 3) 7) u23 23) u39 39),(R Z4404 u93 93),Z7652,(R (R (R u7 (R Z317 u3 3) 7) u23 23) u39 39)⟩,⟨Z1210,Z5275,Z1210,Z1210⟩,⟨(R u108 Z2173 108),(R Z5746 u127 127),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u64 (R u62 Z3276 62) 64),Z6795,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨Z503,(R (R Z4698 u56 56) u120 120),Z503,Z503⟩,⟨Z1410,(R Z5414 u127 127),Z1410,Z1410⟩,⟨(R Z2427 u39 39),(R Z5862 u127 127),(R Z2427 u39 39),(R Z2427 u39 39)⟩,⟨Z3493,Z6908,Z3493,Z3493⟩⟩,⟨⟨(R u80 (R Z808 u79 79) 80),(R (R Z4837 u76 76) u127 127),(R u80 (R Z808 u79 79) 80),(R u80 (R Z808 u79 79) 80)⟩,⟨Z1730,(R (R (R Z5507 u56 56) u120 120) u127 127),Z1730,Z1730⟩,⟨Z2661,Z6200,Z2661,Z2661⟩,⟨Z3670,Z7120,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4067 u93 93),Z7371,(R u65 Z67 65)⟩,⟨(R Z1073 u93 93),Z5019,(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨Z1956,Z5653,Z1956,Z1956⟩,⟨(R u121 Z2963 121),Z6664,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u40 (R u7 Z341 7) 40),Z4480,Z7706,(R u40 (R u7 Z341 7) 40)⟩,⟨(R u121 Z1276 121),(R Z5309 u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 Z2270 108),Z5791,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3337,Z6820,Z3337,Z3337⟩⟩,⟨⟨Z599,(R Z4730 u127 127),Z599,Z599⟩,⟨(R u126 Z1544 126),(R (R Z5430 u93 93) u127 127),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u57 Z2512 57),Z5984,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3534,Z6973,Z3534,Z3534⟩⟩,⟨⟨(R u65 Z856 65),(R Z4860 u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1754,(R Z5526 u93 93),Z1754,Z1754⟩,⟨(R u84 Z2701 84),Z6286,(R u84 Z2701 84),(R u84 Z2701 84)⟩,⟨Z3735,Z7170,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R (R Z166 u3 3) u20 20),Z4248,Z7531,(R (R Z166 u3 3) u20 20)⟩,⟨Z1108,Z5193,Z1108,Z1108⟩,⟨(R u40 Z2048 40),Z5681,(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨(R u121 Z3046 121),Z6725,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4544 u56 56) u120 120),(R Z7758 u92 92),(R u65 Z422 65)⟩,⟨(R Z1338 u92 92),Z5348,(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨Z2310,(R Z5816 u127 127),Z2310,Z2310⟩,⟨Z3385,Z6848,Z3385,Z3385⟩⟩,⟨⟨(R (R Z646 u79 79) u93 93),(R Z4780 u76 76),(R (R Z646 u79 79) u93 93),(R (R Z646 u79 79) u93 93)⟩,⟨(R (R Z1600 u79 79) u93 93),Z5455,(R (R Z1600 u79 79) u93 93),(R (R Z1600 u79 79) u93 93)⟩,⟨Z2563,Z6052,Z2563,Z2563⟩,⟨Z3581,Z7015,Z3581,Z3581⟩⟩,⟨⟨(R u84 Z902 84),(R (R (R Z4880 u56 56) u76 76) u120 120),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R (R u35 (R Z1788 u3 3) 35) u39 39),(R (R (R Z5556 u56 56) u93 93) u120 120),(R (R u35 (R Z1788 u3 3) 35) u39 39),(R (R u35 (R Z1788 u3 3) 35) u39 39)⟩,⟨Z2761,Z6416,Z2761,Z2761⟩,⟨Z3799,Z7209,Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3854,(R Z7255 u92 92),(R u65 Z22 65)⟩,⟨(R u84 Z997 84),Z4940,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1879,(R (R Z5595 u56 56) u120 120),Z1879,Z1879⟩,⟨Z2864,(R Z6496 u92 92),Z2864,Z2864⟩⟩,⟨⟨Z288,Z4352,Z7603,Z288⟩,⟨(R u71 Z1171 71),(R (R Z5234 u93 93) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2126 121),Z5715,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3206 126),Z6758,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z483,Z4636,Z483,Z483⟩,⟨(R Z1390 u92 92),(R Z5396 u127 127),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u126 Z2394 126),(R (R Z5844 u56 56) u120 120),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3443,(R Z6891 u92 92),Z3443,Z3443⟩⟩,⟨⟨(R u7 Z719 7),(R Z4811 u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1694 65),Z5486,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2620,Z6136,Z2620,Z2620⟩,⟨Z3641,(R Z7085 u92 92),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4011 u76 76),Z7326,(R u1 Z39 1)⟩,⟨Z1028,Z4981,Z1028,Z1028⟩,⟨Z1918,Z5639,Z1918,Z1918⟩,⟨(R u121 Z2951 121),(R Z6564 u92 92),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4416 u93 93),Z7661,(R u71 Z322 71)⟩,⟨Z1222,(R (R Z5282 u56 56) u120 120),Z1222,Z1222⟩,⟨Z2187,(R Z5752 u127 127),Z2187,Z2187⟩,⟨Z3318,Z6800,Z3318,Z3318⟩⟩,⟨⟨(R Z519 u3 3),(R Z4707 u127 127),(R Z519 u3 3),(R Z519 u3 3)⟩,⟨(R Z1419 u20 20),(R Z5418 u93 93),(R Z1419 u20 20),(R Z1419 u20 20)⟩,⟨Z2438,(R (R (R Z5867 u56 56) u120 120) u127 127),Z2438,Z2438⟩,⟨Z3500,Z6915,Z3500,Z3500⟩⟩,⟨⟨(R u1 Z817 1),(R Z4841 u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1737,(R Z5511 u93 93),Z1737,Z1737⟩,⟨(R Z2665 u99 99),Z6232,(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3690,(R Z7128 u92 92),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4088,Z7396,(R u65 Z71 65)⟩,⟨Z1077,Z5029,Z1077,Z1077⟩,⟨Z1969,(R (R Z5660 u56 56) u120 120),Z1969,Z1969⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6708,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z363 71),Z4494,Z7731,(R u71 Z363 71)⟩,⟨Z1290,(R Z5313 u93 93),Z1290,Z1290⟩,⟨(R u108 Z2276 108),Z5797,(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨Z3353,(R Z6829 u92 92),Z3353,Z3353⟩⟩,⟨⟨Z606,(R (R Z4737 u76 76) u93 93),Z606,Z606⟩,⟨Z1553,Z5434,Z1553,Z1553⟩,⟨(R u57 Z2524 57),Z5996,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3550,Z6986,Z3550,Z3550⟩⟩,⟨⟨Z873,(R (R (R Z4865 u56 56) u76 76) u120 120),Z873,Z873⟩,⟨Z1758,(R Z5533 u93 93),Z1758,Z1758⟩,⟨(R u84 Z2712 84),Z6356,(R u84 Z2712 84),(R u84 Z2712 84)⟩,⟨Z3752,(R Z7178 u92 92),Z3752,Z3752⟩⟩⟩,⟨⟨⟨Z194,Z4264,Z7565,Z194⟩,⟨Z1116,Z5203,Z1116,Z1116⟩,⟨(R (R u40 (R Z2055 u39 39) 40) u56 56),(R (R Z5690 u56 56) u120 120),(R (R u40 (R Z2055 u39 39) 40) u56 56),(R (R u40 (R Z2055 u39 39) 40) u56 56)⟩,⟨(R u121 Z3059 121),Z6736,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4576,Z7770,(R u65 Z430 65)⟩,⟨Z1346,(R (R Z5370 u56 56) u120 120),Z1346,Z1346⟩,⟨Z2330,Z5821,Z2330,Z2330⟩,⟨Z3410,Z6855,Z3410,Z3410⟩⟩,⟨⟨Z652,(R (R Z4785 u76 76) u93 93),Z652,Z652⟩,⟨(R (R (R Z1605 u79 79) u93 93) u127 127),Z5460,(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6064 u92 92),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3586,Z7034,Z3586,Z3586⟩⟩,⟨⟨(R u84 Z906 84),(R (R Z4888 u76 76) u127 127),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u40 (R u35 Z1819 35) 40),(R Z5562 u93 93),(R u40 (R u35 Z1819 35) 40),(R u40 (R u35 Z1819 35) 40)⟩,⟨Z2769,Z6440,Z2769,Z2769⟩,⟨Z3805,Z7224,Z3805,Z3805⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3821,Z7229,(R u1 Z7 1)⟩,⟨Z917,(R (R Z4897 u76 76) u127 127),Z917,Z917⟩,⟨(R u35 Z1828 35),(R (R (R Z5574 u56 56) u93 93) u120 120),(R u35 Z1828 35),(R u35 Z1828 35)⟩,⟨(R u126 Z2807 126),(R Z6454 u92 92),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4280,(R Z7578 u92 92),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1124,(R Z5208 u93 93),Z1124,Z1124⟩,⟨(R u57 Z2091 57),(R Z5697 u127 127),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u64 Z3089 64),Z6742,(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩,⟨⟨Z452,Z4594,Z7786,Z452⟩,⟨Z1363,(R (R Z5379 u56 56) u120 120),Z1363,Z1363⟩,⟨Z2346,(R Z5827 u127 127),Z2346,Z2346⟩,⟨Z3418,Z6871,Z3418,Z3418⟩⟩,⟨⟨(R u80 Z679 80),(R (R (R Z4796 u56 56) u76 76) u120 120),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R u64 Z1624 64),Z5471,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨Z2598,Z6094,Z2598,Z2598⟩,⟨Z3595,Z7044,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3866,Z7263,(R u65 Z28 65)⟩,⟨(R u84 Z1006 84),(R Z4951 u127 127),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R Z1897 u39 39),(R Z5616 u127 127),(R Z1897 u39 39),(R Z1897 u39 39)⟩,⟨(R (R Z2876 u120 120) u127 127),Z6524,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨Z294,(R Z4372 u93 93),(R Z7633 u92 92),Z294⟩,⟨Z1182,Z5248,Z1182,Z1182⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z5730,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R u64 Z3217 64),(R Z6769 u92 92),(R u64 Z3217 64),(R u64 Z3217 64)⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4664 u56 56) u120 120),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1397,Z5404,Z1397,Z1397⟩,⟨Z2407,(R (R Z5854 u56 56) u120 120),Z2407,Z2407⟩,⟨Z3451,Z6899,Z3451,Z3451⟩⟩,⟨⟨(R u80 Z798 80),(R (R (R (R Z4823 u56 56) u76 76) u93 93) u120 120),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨Z1712,Z5499,Z1712,Z1712⟩,⟨(R u35 Z2632 35),Z6172,(R u35 Z2632 35),(R u35 Z2632 35)⟩,⟨Z3649,Z7101,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4036 u76 76),(R Z7353 u92 92),(R u1 Z44 1)⟩,⟨(R Z1047 u23 23),(R (R Z5009 u56 56) u120 120),(R Z1047 u23 23),(R Z1047 u23 23)⟩,⟨Z1923,(R Z5646 u127 127),Z1923,Z1923⟩,⟨(R u121 Z2956 121),Z6580,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z332 71),Z4456,(R Z7689 u92 92),(R u71 Z332 71)⟩,⟨(R u57 Z1242 57),(R Z5291 u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u108 Z2219 108),(R (R Z5776 u56 56) u120 120),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3323,Z6809,Z3323,Z3323⟩⟩,⟨⟨(R (R Z544 u76 76) u79 79),(R Z4720 u127 127),(R (R Z544 u76 76) u79 79),(R (R Z544 u76 76) u79 79)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5423 u93 93),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2453 u79 79) u127 127),(R (R (R Z5872 u56 56) u120 120) u127 127),(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,⟨Z3517,(R Z6949 u92 92),Z3517,Z3517⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4848 u76 76) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1743,(R Z5517 u93 93),Z1743,Z1743⟩,⟨Z2680,(R Z6254 u92 92),Z2680,Z2680⟩,⟨Z3708,(R Z7136 u92 92),Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z141,Z4216,Z7506,Z141⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5046 u127 127),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1975,(R (R Z5669 u56 56) u120 120),Z1975,Z1975⟩,⟨(R u57 Z3021 57),Z6717,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4510 u127 127),(R Z7740 u92 92),(R u1 Z389 1)⟩,⟨(R (R Z1313 u30 30) u58 58),(R (R Z5324 u56 56) u120 120),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u108 (R Z2290 u76 76) 108),(R Z5806 u127 127),(R u108 (R Z2290 u76 76) 108),(R u108 (R Z2290 u76 76) 108)⟩,⟨Z3373,Z6838,Z3373,Z3373⟩⟩,⟨⟨Z618,(R Z4746 u76 76),Z618,Z618⟩,⟨Z1566,(R (R Z5440 u56 56) u120 120),Z1566,Z1566⟩,⟨(R u121 Z2544 121),Z6024,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3568,(R Z6999 u92 92),Z3568,Z3568⟩⟩,⟨⟨(R Z888 u20 20),(R Z4870 u76 76),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1763,(R Z5540 u93 93),Z1763,Z1763⟩,⟨(R (R Z2741 u54 54) u61 61),Z6380,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3776,Z7187,Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3830,(R Z7238 u92 92),(R u1 Z15 1)⟩,⟨(R (R Z943 u3 3) u23 23),(R (R (R (R Z4902 u56 56) u76 76) u120 120) u127 127),(R (R Z943 u3 3) u23 23),(R (R Z943 u3 3) u23 23)⟩,⟨(R u108 Z1858 108),(R (R Z5580 u93 93) u127 127),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R Z2821 u120 120),Z6470,(R Z2821 u120 120),(R Z2821 u120 120)⟩⟩,⟨⟨Z247,(R Z4316 u93 93),(R Z7591 u92 92),Z247⟩,⟨Z1128,(R Z5221 u127 127),Z1128,Z1128⟩,⟨(R u121 Z2112 121),(R Z5701 u127 127),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6748,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z460,Z4608,Z7840,Z460⟩,⟨Z1379,Z5383,Z1379,Z1379⟩,⟨(R u126 Z2382 126),(R (R Z5832 u56 56) u120 120),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3427,Z6883,Z3427,Z3427⟩⟩,⟨⟨(R u80 Z690 80),(R Z4800 u76 76),(R u80 Z690 80),(R u80 Z690 80)⟩,⟨(R u80 Z1646 80),(R (R Z5478 u56 56) u120 120),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨Z2607,Z6116,Z2607,Z2607⟩,⟨Z3610,Z7052,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3975 u76 76),Z7270,(R u65 Z32 65)⟩,⟨(R u84 Z1015 84),Z4960,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1902,Z5625,Z1902,Z1902⟩,⟨(R u57 Z2941 57),(R Z6538 u92 92),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z298,(R Z4392 u93 93),(R Z7649 u92 92),Z298⟩,⟨(R (R (R Z1207 u20 20) u23 23) u56 56),(R (R Z5265 u56 56) u120 120),(R (R (R Z1207 u20 20) u23 23) u56 56),(R (R (R Z1207 u20 20) u23 23) u56 56)⟩,⟨(R u108 Z2164 108),(R (R Z5740 u56 56) u120 120),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u64 (R u62 Z3265 62) 64),Z6776,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨(R Z492 u76 76),(R (R Z4684 u56 56) u120 120),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1404,(R (R Z5409 u56 56) u120 120),Z1404,Z1404⟩,⟨Z2417,(R Z5859 u127 127),Z2417,Z2417⟩,⟨Z3488,Z6905,Z3488,Z3488⟩⟩,⟨⟨(R u80 (R (R Z805 u76 76) u79 79) 80),(R Z4832 u76 76),(R u80 (R (R Z805 u76 76) u79 79) 80),(R u80 (R (R Z805 u76 76) u79 79) 80)⟩,⟨Z1724,Z5504,Z1724,Z1724⟩,⟨Z2652,Z6192,Z2652,Z2652⟩,⟨Z3665,Z7112,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4048 u76 76) u127 127),(R Z7361 u92 92),(R u65 Z64 65)⟩,⟨(R Z1070 u93 93),Z5016,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u40 Z1937 40),(R (R Z5650 u56 56) u120 120),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u121 Z2960 121),Z6600,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4472,(R Z7696 u92 92),(R u7 Z337 7)⟩,⟨(R u121 Z1265 121),(R (R Z5300 u56 56) u120 120),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2234,(R (R Z5786 u56 56) u120 120),Z2234,Z2234⟩,⟨Z3327,Z6817,Z3327,Z3327⟩⟩,⟨⟨Z560,(R (R (R Z4726 u56 56) u120 120) u127 127),Z560,Z560⟩,⟨(R u126 Z1539 126),(R Z5427 u93 93),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u108 (R u80 Z2493 80) 108),Z5968,(R u108 (R u80 Z2493 80) 108),(R u108 (R u80 Z2493 80) 108)⟩,⟨Z3524,Z6965,Z3524,Z3524⟩⟩,⟨⟨(R u65 Z851 65),(R Z4855 u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1750,(R Z5521 u93 93),Z1750,Z1750⟩,⟨(R (R Z2692 u20 20) u56 56),Z6270,(R (R Z2692 u20 20) u56 56),(R (R Z2692 u20 20) u56 56)⟩,⟨Z3715,Z7150,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R Z163 u3 3),Z4240,(R Z7525 u92 92),(R Z163 u3 3)⟩,⟨Z1105,(R (R Z5054 u56 56) u120 120),Z1105,Z1105⟩,⟨(R u71 Z2023 71),(R (R Z5677 u56 56) u120 120),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3032 57),(R Z6721 u92 92),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4536,(R Z7747 u92 92),(R u65 Z415 65)⟩,⟨Z1331,(R Z5336 u93 93),Z1331,Z1331⟩,⟨(R u108 (R Z2294 u76 76) 108),(R (R Z5811 u56 56) u120 120),(R u108 (R Z2294 u76 76) 108),(R u108 (R Z2294 u76 76) 108)⟩,⟨Z3380,(R Z6845 u92 92),Z3380,Z3380⟩⟩,⟨⟨Z624,(R (R Z4750 u76 76) u127 127),Z624,Z624⟩,⟨(R Z1578 u23 23),(R (R Z5451 u56 56) u120 120),(R Z1578 u23 23),(R Z1578 u23 23)⟩,⟨(R u121 Z2551 121),Z6036,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3574,Z7007,Z3574,Z3574⟩⟩,⟨⟨Z897,(R Z4876 u76 76),Z897,Z897⟩,⟨(R u35 Z1773 35),(R Z5549 u93 93),(R u35 Z1773 35),(R u35 Z1773 35)⟩,⟨Z2751,Z6408,Z2751,Z2751⟩,⟨Z3783,(R Z7205 u92 92),Z3783,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3839,(R Z7249 u92 92),(R u65 Z19 65)⟩,⟨(R u84 Z950 84),(R (R Z4934 u56 56) u120 120),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R (R Z1867 u99 99) u104 104),(R (R (R Z5584 u56 56) u93 93) u120 120),(R (R Z1867 u99 99) u104 104),(R (R Z1867 u99 99) u104 104)⟩,⟨(R (R (R Z2850 u23 23) u39 39) u56 56),Z6488,(R (R (R Z2850 u23 23) u39 39) u56 56),(R (R (R Z2850 u23 23) u39 39) u56 56)⟩⟩,⟨⟨Z269,Z4324,Z7597,Z269⟩,⟨(R u71 Z1165 71),(R Z5227 u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2121 121),(R (R (R Z5706 u56 56) u120 120) u127 127),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 Z3199 126),(R Z6754 u92 92),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z472,(R Z4619 u127 127),Z472,Z472⟩,⟨Z1387,Z5393,Z1387,Z1387⟩,⟨(R u126 Z2390 126),(R (R Z5840 u56 56) u120 120),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3437,Z6888,Z3437,Z3437⟩⟩,⟨⟨Z695,(R Z4807 u76 76),Z695,Z695⟩,⟨(R u1 Z1666 1),Z5483,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2612,Z6128,Z2612,Z2612⟩,⟨Z3632,Z7067,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4000 u76 76),Z7314,(R u1 Z36 1)⟩,⟨(R (R u84 Z1021 84) u92 92),(R Z4969 u93 93),(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,⟨Z1909,(R (R Z5635 u56 56) u120 120),Z1909,Z1909⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6558 u92 92),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4408 u93 93),Z7654,(R u71 Z318 71)⟩,⟨(R u84 Z1213 84),Z5277,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u108 Z2175 108),(R (R Z5747 u56 56) u120 120),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u64 (R u62 Z3277 62) 64),(R Z6796 u92 92),(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨(R Z514 u3 3),(R (R Z4699 u56 56) u120 120),(R Z514 u3 3),(R Z514 u3 3)⟩,⟨Z1413,(R (R Z5415 u56 56) u120 120),Z1413,Z1413⟩,⟨Z2428,(R (R Z5863 u56 56) u120 120),Z2428,Z2428⟩,⟨Z3495,Z6909,Z3495,Z3495⟩⟩,⟨⟨(R u80 (R (R Z809 u76 76) u79 79) 80),(R Z4838 u76 76),(R u80 (R (R Z809 u76 76) u79 79) 80),(R u80 (R (R Z809 u76 76) u79 79) 80)⟩,⟨Z1734,(R Z5508 u127 127),Z1734,Z1734⟩,⟨(R Z2662 u99 99),Z6204,(R Z2662 u99 99),(R Z2662 u99 99)⟩,⟨Z3675,Z7122,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4076,Z7374,(R u65 Z68 65)⟩,⟨(R Z1074 u93 93),(R Z5020 u127 127),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨Z1957,Z5654,Z1957,Z1957⟩,⟨(R u121 Z2964 121),Z6666,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u40 (R u7 Z344 7) 40),Z4484,Z7720,(R u40 (R u7 Z344 7) 40)⟩,⟨(R u121 Z1277 121),(R (R Z5310 u56 56) u120 120),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 Z2271 108),(R (R Z5793 u56 56) u120 120),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3339,Z6821,Z3339,Z3339⟩⟩,⟨⟨Z600,(R Z4732 u127 127),Z600,Z600⟩,⟨(R u126 Z1545 126),Z5431,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u57 Z2515 57),Z5988,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3545,Z6974,Z3545,Z3545⟩⟩,⟨⟨Z859,(R Z4862 u76 76),Z859,Z859⟩,⟨Z1755,(R (R (R Z5529 u56 56) u93 93) u120 120),Z1755,Z1755⟩,⟨(R u84 Z2702 84),Z6288,(R u84 Z2702 84),(R u84 Z2702 84)⟩,⟨Z3737,Z7171,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4250 u127 127),Z7533,(R u84 Z183 84)⟩,⟨Z1112,Z5197,Z1112,Z1112⟩,⟨(R u40 (R Z2052 u39 39) 40),Z5682,(R u40 (R Z2052 u39 39) 40),(R u40 (R Z2052 u39 39) 40)⟩,⟨(R u121 Z3047 121),Z6728,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4560,(R Z7766 u92 92),(R u65 Z424 65)⟩,⟨Z1339,(R (R Z5349 u56 56) u120 120),Z1339,Z1339⟩,⟨(R (R Z2316 u46 46) u61 61),Z5817,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3386,Z6850,Z3386,Z3386⟩⟩,⟨⟨(R (R Z649 u79 79) u93 93),(R (R (R Z4781 u56 56) u76 76) u120 120),(R (R Z649 u79 79) u93 93),(R (R Z649 u79 79) u93 93)⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),Z5456,(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,⟨Z2576,Z6056,Z2576,Z2576⟩,⟨Z3582,Z7024,Z3582,Z3582⟩⟩,⟨⟨(R u84 Z903 84),(R Z4881 u76 76),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R (R u35 (R Z1790 u3 3) 35) u39 39),(R Z5557 u93 93),(R (R u35 (R Z1790 u3 3) 35) u39 39),(R (R u35 (R Z1790 u3 3) 35) u39 39)⟩,⟨Z2764,Z6420,Z2764,Z2764⟩,⟨Z3800,(R Z7217 u92 92),Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3858,(R Z7256 u92 92),(R u65 Z23 65)⟩,⟨(R u84 Z999 84),Z4946,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1888,(R Z5597 u127 127),Z1888,Z1888⟩,⟨(R (R Z2872 u120 120) u127 127),Z6500,(R (R Z2872 u120 120) u127 127),(R (R Z2872 u120 120) u127 127)⟩⟩,⟨⟨Z289,(R (R Z4358 u56 56) u120 120),Z7606,Z289⟩,⟨(R u71 Z1172 71),Z5239,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2128 121),Z5717,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3207 126),Z6761,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z484,(R (R Z4640 u56 56) u120 120),Z484,Z484⟩,⟨(R Z1391 u92 92),Z5399,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2396,(R (R Z5847 u56 56) u120 120),Z2396,Z2396⟩,⟨Z3445,Z6892,Z3445,Z3445⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4812 u76 76) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1695 65),(R Z5487 u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u35 Z2623 35),Z6146,(R u35 Z2623 35),(R u35 Z2623 35)⟩,⟨Z3642,Z7087,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4012 u76 76),Z7329,(R u1 Z40 1)⟩,⟨Z1030,(R Z4990 u127 127),Z1030,Z1030⟩,⟨Z1919,(R (R Z5640 u56 56) u120 120),Z1919,Z1919⟩,⟨(R u121 Z2952 121),(R Z6566 u92 92),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4418 u93 93) u127 127),Z7675,(R u71 Z325 71)⟩,⟨(R u84 Z1225 84),Z5283,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2189,Z5753,Z2189,Z2189⟩,⟨Z3319,Z6803,Z3319,Z3319⟩⟩,⟨⟨Z535,(R (R Z4711 u56 56) u120 120),Z535,Z535⟩,⟨(R Z1420 u20 20),(R Z5419 u93 93),(R Z1420 u20 20),(R Z1420 u20 20)⟩,⟨(R Z2449 u79 79),(R Z5868 u127 127),(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3501,Z6919,Z3501,Z3501⟩⟩,⟨⟨(R u1 Z823 1),(R Z4842 u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1738,(R Z5512 u93 93),Z1738,Z1738⟩,⟨Z2666,Z6240,Z2666,Z2666⟩,⟨Z3691,(R Z7129 u92 92),Z3691,Z3691⟩⟩⟩,⟨⟨⟨Z87,Z4092,(R Z7491 u92 92),Z87⟩,⟨Z1079,Z5032,Z1079,Z1079⟩,⟨(R Z1971 u104 104),(R Z5662 u127 127),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6712,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z4500,(R Z7733 u92 92),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1291,Z5317,Z1291,Z1291⟩,⟨(R u108 Z2279 108),(R (R Z5799 u56 56) u120 120),(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3355,Z6830,Z3355,Z3355⟩⟩,⟨⟨Z609,(R Z4738 u76 76),Z609,Z609⟩,⟨Z1554,Z5435,Z1554,Z1554⟩,⟨(R u121 Z2535 121),Z6006,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3551,(R Z6992 u92 92),Z3551,Z3551⟩⟩,⟨⟨Z882,(R Z4866 u76 76),Z882,Z882⟩,⟨Z1759,(R Z5534 u93 93),Z1759,Z1759⟩,⟨(R Z2713 u120 120),Z6360,(R Z2713 u120 120),(R Z2713 u120 120)⟩,⟨Z3754,Z7179,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4268,(R Z7568 u92 92),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1118,Z5204,Z1118,Z1118⟩,⟨(R (R u40 Z2056 40) u56 56),(R Z5692 u127 127),(R (R u40 Z2056 40) u56 56),(R (R u40 Z2056 40) u56 56)⟩,⟨(R u121 Z3060 121),Z6737,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4578 u56 56) u120 120),Z7774,(R u65 Z431 65)⟩,⟨Z1347,Z5371,Z1347,Z1347⟩,⟨Z2336,(R Z5822 u127 127),Z2336,Z2336⟩,⟨Z3412,Z6857,Z3412,Z3412⟩⟩,⟨⟨Z657,(R Z4787 u76 76),Z657,Z657⟩,⟨Z1606,(R (R Z5461 u56 56) u120 120),Z1606,Z1606⟩,⟨(R (R Z2586 u54 54) u58 58),Z6068,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3589,Z7037,Z3589,Z3589⟩⟩,⟨⟨Z908,(R Z4890 u76 76),Z908,Z908⟩,⟨(R u35 Z1821 35),(R (R (R Z5563 u56 56) u93 93) u120 120),(R u35 Z1821 35),(R u35 Z1821 35)⟩,⟨Z2770,Z6442,Z2770,Z2770⟩,⟨Z3806,Z7225,Z3806,Z3806⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42544 ok42544)
