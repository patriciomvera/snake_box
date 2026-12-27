import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s14920 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 137999849701414) (lf 155653) (lf 155653)) (lf 44535120453701) (lf 1040507) (lf 8412697165899917639704)) (node (node (lf 88520954929289) (lf 74773770108936) (lf 88520954929289) (lf 88520954929289)) (lf 12544200349672429617172) (lf 3326223) (lf 128657491050586)) (node (node (lf 1333122667527831560) (lf 91264431472666) (lf 1333122667527831560) (lf 1333122667527831560)) (lf 53332287299617) (lf 3391845) (lf 8486484160886587736122)) (node (node (lf 1126004373065261234) (lf 130849266532440) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 7315742765) (lf 136351925076026) (lf 137997836746760))) (node (node (node (lf 1638537) (lf 16442523690) (lf 1638537) (lf 1638537)) (lf 48933703852041) (lf 2105581) (lf 125355869110316)) (node (node (lf 10404369013426501148690) (lf 7305793433487435923464) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 66526426865737) (lf 3457321) (lf 139654620758136)) (node (node (lf 129754184655012) (lf 101166076461092) (lf 129754184655012) (lf 129754184655012)) (lf 15504023779) (lf 3424633) (lf 9150539933640156676168)) (node (lf 11732696719070832476190) (lf 69826438324303) (lf 126457528238156) (lf 16442392588))) (node (node (node (lf 5435957257) (lf 138001460576318) (lf 5435957257) (lf 5435957257)) (lf 42336231399437) (lf 1153061709118554334) (lf 123158187999296)) (node (node (lf 123708011454617) (lf 90166933094412) (lf 123708011454617) (lf 123708011454617)) (lf 137453853434066) (lf 3440955) (lf 8265060173910305767468)) (node (node (lf 11215908654132681342992) (lf 6980042794) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 9003074083391570215076) (lf 3408255) (lf 9371999943915899535436)) (node (lf 106115288670369) (lf 1007699) (lf 139653010145376) (lf 134700241453078))) (node (node (node (lf 1252017190694215698) (lf 16844980298) (lf 1252017190694215698) (lf 1252017190694215698)) (lf 53331750395977) (lf 3350935) (lf 119860458373196)) (node (node (lf 1867941) (lf 81369766379540) (lf 1867941) (lf 1867941)) (lf 53332690034767) (lf 3195211) (lf 8486529189186280128556)) (node (node (lf 12416508055) (lf 122058139566174) (lf 12416508055) (lf 12416508055)) (lf 66527500738633) (lf 1884262) (lf 9371999954911015813216)) (node (lf 125907840344261) (lf 1126034062429536434) (lf 136349643374616) (lf 16845176858)))) (node (node (node (node (lf 548899) (lf 137999850012710) (lf 548899) (lf 548899)) (lf 57729796874311) (lf 2089211) (lf 9371954879332323426328)) (node (node (lf 101715631349909) (lf 738665112659066888) (lf 101715631349909) (lf 101715631349909)) (lf 9003002017000365523092) (lf 3227927) (lf 126458870415456)) (node (node (lf 10994736881380318601250) (lf 6980042778) (lf 10994736881380318601250) (lf 10994736881380318601250)) (lf 12986944727638820388896) (lf 3457383) (lf 8634103149472806371386)) (node (lf 12953559227) (lf 13429720636300764741676) (lf 116561118134336) (lf 134699302060040))) (node (node (node (lf 1207006482650996740) (lf 1130525564072607792) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 13490503816) (lf 2007261) (lf 112162668904506)) (node (node (lf 2080595991) (lf 891787498379329544) (lf 2080595991) (lf 2080595991)) (lf 53332287234073) (lf 3260715) (lf 7822284272944942678060)) (node (node (lf 3288719403) (lf 828759099599880230) (lf 3288719403) (lf 3288719403)) (lf 1876069) (lf 3539321) (lf 9371954905720602493000)) (node (lf 17114325179) (lf 140203773485287) (lf 126458065109076) (lf 1103469879568367636))) (node (node (node (lf 1543675923) (lf 134702925938750) (lf 1543675923) (lf 1543675923)) (lf 14765629636) (lf 2105599) (lf 136352327729216)) (node (node (lf 123158188531864) (lf 12348637196) (lf 123158188531864) (lf 123158188531864)) (lf 6241869901) (lf 3375425) (lf 9150503889449974857772)) (node (node (lf 483379) (lf 891820490707484740) (lf 483379) (lf 483379)) (lf 57731273252903) (lf 109961363914776) (lf 8634085149367948017748)) (node (lf 9445602264933595545760) (lf 679987) (lf 136354877866086) (lf 137999446966298))) (node (node (node (lf 152834129715218) (lf 138004682096714) (lf 152834129715218) (lf 152834129715218)) (lf 12396644407632502259728) (lf 3178761) (lf 136353133035596)) (node (node (lf 1884327) (lf 891794097059708948) (lf 1884327) (lf 1884327)) (lf 12913153249393756454942) (lf 3244369) (lf 9371999926323713490988)) (node (node (lf 101167016493206) (lf 891820484265033796) (lf 101167016493206) (lf 101167016493206)) (lf 1925227) (lf 112161729380396) (lf 134699301306376)) (node (lf 116561924391109) (lf 8523817079) (lf 8486276976612030644248) (lf 134702523744288)))) (node (node (node (node (lf 2483101701) (lf 1130534359494672422) (lf 2483101701) (lf 2483101701)) (lf 57729259986953) (lf 1007725) (lf 9150638986443679940632)) (node (node (lf 720660063086346376) (lf 747672311913824264) (lf 720660063086346376) (lf 720660063086346376)) (lf 14899888326) (lf 3195163) (lf 126459138850916)) (node (node (lf 24741897609229) (lf 87967910150176) (lf 24741897609229) (lf 24741897609229)) (lf 123709958095008) (lf 3342701) (lf 8412670166292385923136)) (node (lf 1564735) (lf 1941733) (lf 123158724870216) (lf 134700912082956))) (node (node (node (lf 647215) (lf 16845832266) (lf 647215) (lf 647215)) (lf 58829979607107) (lf 1810621) (lf 125356808634426)) (node (node (lf 6375858207) (lf 74772696924168) (lf 6375858207) (lf 6375858207)) (lf 52233044189211) (lf 3375413) (lf 7527172396562072010796)) (node (node (lf 4228243499) (lf 855775193632063526) (lf 4228243499) (lf 4228243499)) (lf 59930162274341) (lf 3391869) (lf 9372062992111659581512)) (node (lf 175926223028272) (lf 17181819116) (lf 123159932829786) (lf 137998642249748))) (node (node (node (lf 5704425491) (lf 134703328460868) (lf 5704425491) (lf 5704425491)) (lf 5436465227) (lf 17249018081) (lf 119860189937736)) (node (node (lf 1351717) (lf 6979928076) (lf 1351717) (lf 1351717)) (lf 15101305051) (lf 3522881) (lf 9150539918246993887276)) (node (node (lf 3422855189) (lf 108863999836230) (lf 3422855189) (lf 3422855189)) (lf 131407143297191) (lf 1523770) (lf 9371999948313946046548)) (node (lf 5033746499) (lf 2007251) (lf 139654620758136) (lf 138000520839194))) (node (node (node (lf 48929945346069) (lf 138004682096720) (lf 48929945346069) (lf 48929945346069)) (lf 14698586323) (lf 3195149) (lf 125358553464916)) (node (node (lf 3288653833) (lf 1071938082557460500) (lf 3288653833) (lf 3288653833)) (lf 17114603743) (lf 3539285) (lf 7822338323837052616762)) (node (node (lf 16711688377) (lf 108858631077958) (lf 16711688377) (lf 16711688377)) (lf 61030076604459) (lf 136350985551916) (lf 137997836304392)) (node (lf 1630279) (lf 1693419988264484952) (lf 8265042148516679974936) (lf 137999447310368)))) (node (node (node (node (lf 4899151881) (lf 16844931114) (lf 4899151881) (lf 4899151881)) (lf 57730333745221) (lf 2056429) (lf 112161729380396)) (node (node (lf 50031738707987) (lf 882806691161735176) (lf 50031738707987) (lf 50031738707987)) (lf 122059885166742) (lf 3178785) (lf 136354877866086)) (node (node (lf 103915728511141) (lf 101166075953188) (lf 103915728511141) (lf 103915728511141)) (lf 140752589652128) (lf 3391859) (lf 8633995070778330677320)) (node (lf 69823350956079) (lf 15906676909) (lf 116561923440716) (lf 16443179020))) (node (node (node (lf 3288473613) (lf 138003608961118) (lf 3288473613) (lf 3288473613)) (lf 1679437) (lf 14093884496544902529118) (lf 139650460008506)) (node (node (lf 53330676293649) (lf 81370839941132) (lf 53330676293649) (lf 53330676293649)) (lf 104576584816600607743361050) (lf 3506485) (lf 9150485875051465343020)) (node (node (lf 7449600047) (lf 96761989693482) (lf 7449600047) (lf 7449600047)) (lf 13134568226422339960868) (lf 3506557) (lf 8634085144969901506636)) (node (lf 106115691389089) (lf 1007735) (lf 139652607492186) (lf 137998775959574))) (node (node (node (lf 1245333) (lf 1130525565549002822) (lf 1245333) (lf 1245333)) (lf 5302214727) (lf 17248821441) (lf 128656283091016)) (node (node (lf 6778363941) (lf 81370839990292) (lf 6778363941) (lf 6778363941)) (lf 15101305037) (lf 3162439) (lf 8486511174787770613804)) (node (node (lf 12416606375) (lf 12348883018) (lf 12416606375) (lf 12416606375)) (lf 66527500755045) (lf 1736788) (lf 9371999951612480929882)) (node (lf 55531042054213) (lf 2056371) (lf 116558433779736) (lf 16844931098))) (node (node (node (lf 18143619751945) (lf 138004682096728) (lf 18143619751945) (lf 18143619751945)) (lf 51133264076821) (lf 3211535) (lf 139652204838996)) (node (node (lf 7046832165) (lf 891795196571336726) (lf 7046832165) (lf 7046832165)) (lf 53332690051105) (lf 3318163) (lf 8265096210403906191418)) (node (node (lf 34638576050203) (lf 6979977290) (lf 34638576050203) (lf 34638576050203)) (lf 137454793089250) (lf 119859250413626) (lf 134702523547656)) (node (lf 1468229558850871362) (lf 17181909236) (lf 8412670144302153367576) (lf 134700912672800))))) (node (node (node (node (node (lf 548869) (lf 1130507971215212582) (lf 548869) (lf 548869)) (lf 48933166964805) (lf 1007723) (lf 8412724187497681911832)) (node (node (lf 101715631349911) (lf 666607518621007880) (lf 101715631349911) (lf 101715631349911)) (lf 1098999269653364932) (lf 3227925) (lf 136354072559706)) (node (node (lf 58827831877675) (lf 12348882970) (lf 58827831877675) (lf 58827831877675)) (lf 12986944728738600517712) (lf 3424613) (lf 8634058113476532584506)) (node (lf 137451705696443) (lf 7315693645) (lf 139650460008506) (lf 134699301928968))) (node (node (node (lf 13423018121) (lf 16845176874) (lf 13423018121) (lf 13423018121)) (lf 57729796874249) (lf 2105565) (lf 126455380754476)) (node (node (lf 2214846491) (lf 882780299124572168) (lf 2214846491) (lf 2214846491)) (lf 48933972287513) (lf 3522857) (lf 7527109346167288709164)) (node (node (lf 129754989985965) (lf 90166933520420) (lf 129754989985965) (lf 129754989985965)) (lf 15772459235) (lf 3449251) (lf 9371900862525073948744)) (node (lf 12953575611) (lf 16040943847) (lf 128656551526476) (lf 16442523660))) (node (node (node (lf 3288604689) (lf 138001460625470) (lf 3288604689) (lf 3288604689)) (lf 59928820162629) (lf 1153061709118554302) (lf 125357211287616)) (node (node (lf 12886220952) (lf 5905924108) (lf 12886220952) (lf 12886220952)) (lf 1810525) (lf 3277119) (lf 8412634126500250615852)) (node (node (lf 12953460909) (lf 101166881767472) (lf 12953460909) (lf 12953460909)) (lf 1099008066820014244) (lf 3441023) (lf 8412697198885266473044)) (node (lf 141300197695665) (lf 1007667) (lf 126459138850916) (lf 1130525562327777302))) (node (node (node (lf 1252017190694215698) (lf 16845045834) (lf 1252017190694215698) (lf 1252017190694215698)) (lf 101553310987325458780586000) (lf 3449251) (lf 123158993305676)) (node (node (lf 15302230181) (lf 81370840121364) (lf 15302230181) (lf 15302230181)) (lf 69825498701915) (lf 3244363) (lf 8634103141776224976940)) (node (node (lf 12819161239) (lf 130854232637544) (lf 12819161239) (lf 12819161239)) (lf 8121032805) (lf 1917034) (lf 9372063005305799114848)) (node (lf 125908377215173) (lf 2040053) (lf 139648178307096) (lf 138004682096666)))) (node (node (node (node (lf 1161964990027153412) (lf 137999850078246) (lf 1161964990027153412) (lf 1161964990027153412)) (lf 44535120453641) (lf 2056427) (lf 8486529178191163850776)) (node (node (lf 101715094446217) (lf 8781388844198808289288) (lf 101715094446217) (lf 101715094446217)) (lf 1098999269653250196) (lf 3277079) (lf 128657893703776)) (node (node (lf 1417261) (lf 738678306798600224) (lf 1417261) (lf 1417261)) (lf 123710025212065) (lf 3457387) (lf 9150639005135377612858)) (node (lf 12685107373) (lf 1941739) (lf 126456722931776) (lf 134700106678284))) (node (node (node (lf 9887797121270329483268) (lf 134701986414640) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 13490487432) (lf 2007229) (lf 116560715481146)) (node (node (lf 4228112411) (lf 891787498916200456) (lf 4228112411) (lf 4228112411)) (lf 66526963769369) (lf 3391789) (lf 8265006130714777223212)) (node (node (lf 4228259887) (lf 792724800862027814) (lf 4228259887) (lf 4228259887)) (lf 59930162520101) (lf 3187075) (lf 8486529204579442917448)) (node (lf 139650863194298) (lf 139654017663206) (lf 128657088397396) (lf 134702523645972))) (node (node (node (lf 1812111379) (lf 138001460822078) (lf 1812111379) (lf 1812111379)) (lf 15839371460) (lf 17249067233) (lf 139650862661696)) (node (node (lf 2885984291) (lf 12348686348) (lf 2885984291) (lf 2885984291)) (lf 6510321749) (lf 3408193) (lf 9371864818334892130348)) (node (node (lf 417827) (lf 107764488159300) (lf 417827) (lf 417827)) (lf 61029808136231) (lf 123155503644696) (lf 9150593983432754987092)) (node (lf 9445602264933595480224) (lf 13651140118577370775602) (lf 139653412798566) (lf 137999715434522))) (node (node (node (lf 1253527) (lf 138003608223824) (lf 1253527) (lf 1253527)) (lf 1728595) (lf 3227913) (lf 139651667968076)) (node (node (lf 3288653861) (lf 81370840383508) (lf 3288653861) (lf 3288653861)) (lf 105785658228184424664121374) (lf 3342673) (lf 7822320309438543102010)) (node (node (lf 104465954029718) (lf 107758045757508) (lf 104465954029718) (lf 104465954029718)) (lf 61030211084387) (lf 125355869110316) (lf 137997836189704)) (node (lf 125358017413317) (lf 8121147495) (lf 9371720692151699734552) (lf 101165808181280)))) (node (node (node (node (lf 1409392645) (lf 16845832234) (lf 1409392645) (lf 1409392645)) (lf 48933703852101) (lf 893021) (lf 9371999915328597213208)) (node (node (lf 828750302635278484) (lf 8781397851398063046664) (lf 828750302635278484) (lf 828750302635278484)) (lf 14899888278) (lf 3244315) (lf 128658162139236)) (node (node (lf 26941055082509) (lf 6494001601647080685604) (lf 26941055082509) (lf 26941055082509)) (lf 1153045214564941984) (lf 3285391) (lf 8412697187890150195264)) (node (lf 35738356244527) (lf 1941709) (lf 126457259802696) (lf 137999446966284))) (node (node (node (lf 1216014783430770704) (lf 16443179088) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 12175256455500821782594) (lf 9445858999802391134396) (lf 126456320278586)) (node (node (lf 1318945) (lf 74773770665992) (lf 1318945) (lf 1318945)) (lf 52232909905947) (lf 3391797) (lf 7822320301741961707564)) (node (node (lf 7449468971) (lf 91265371340838) (lf 7449468971) (lf 7449468971)) (lf 13134568226422340206660) (lf 3416479) (lf 8634031101774372962380)) (node (lf 175926223028256) (lf 140753462198448) (lf 126458467762266) (lf 137998775828502))) (node (node (node (lf 5704458261) (lf 134703328591940) (lf 5704458261) (lf 5704458261)) (lf 5436465223) (lf 17249018049) (lf 123158724870216)) (node (node (lf 303139) (lf 6979977228) (lf 303139) (lf 303139)) (lf 14832853205) (lf 3547567) (lf 8412697176895033917484)) (node (node (lf 20669939748) (lf 108864000032838) (lf 20669939748) (lf 20669939748)) (lf 130857387704518) (lf 1572928) (lf 9372062998708729348180)) (node (lf 1613893) (lf 2007219) (lf 94568200896536) (lf 16845832218))) (node (node (node (lf 18143619768329) (lf 138003608223832) (lf 18143619768329) (lf 18143619768329)) (lf 1794259) (lf 3244301) (lf 126458065109076)) (node (node (lf 7046832167) (lf 738672809240461334) (lf 7046832167) (lf 7046832167)) (lf 17114587355) (lf 3359067) (lf 8043699252721969889338)) (node (node (lf 16711622809) (lf 108857557385286) (lf 16711622809) (lf 16711622809)) (lf 109412288176133265261609034) (lf 139649520484396) (lf 1103469878763061256)) (node (lf 1468216364308684866) (lf 206716307161192) (lf 9150485864056349065240) (lf 137999447359520)))) (node (node (node (node (lf 9740205143287027277828) (lf 16844980266) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 48933166948361) (lf 2056413) (lf 116559775957036)) (node (node (lf 1270046982769172498) (lf 891813890416492552) (lf 1270046982769172498) (lf 1270046982769172498)) (lf 53332287332425) (lf 3211553) (lf 139653412798566)) (node (node (lf 130304007577765) (lf 90165859401764) (lf 130304007577765) (lf 130304007577765)) (lf 1859683) (lf 3252619) (lf 9371864833728054919240)) (node (lf 69823350956063) (lf 15906480301) (lf 119860458373196) (lf 138001460477964))) (node (node (node (lf 5435957261) (lf 16443179112) (lf 5435957261) (lf 5435957261)) (lf 44535388921925) (lf 14093884496544902529086) (lf 112163071557696)) (node (node (lf 10625612834976808763408) (lf 82470351585292) (lf 10625612834976808763408) (lf 10625612834976808763408)) (lf 1126021967399051474) (lf 3522869) (lf 9371846803936382615596)) (node (node (lf 1450033) (lf 96762929217578) (lf 1450033) (lf 1450033)) (lf 125909316706469) (lf 3539325) (lf 9371954907919625748556)) (node (lf 106115691323553) (lf 974947) (lf 125359358771296) (lf 1130507970141470742))) (node (node (node (lf 14228324501) (lf 138001997692998) (lf 14228324501) (lf 14228324501)) (lf 6375989323) (lf 3195139) (lf 136352864600136)) (node (node (lf 1409189) (lf 720657311219318804) (lf 1409189) (lf 1409189)) (lf 14832804045) (lf 3227975) (lf 8634085127377715462188)) (node (node (lf 12416606359) (lf 12348751952) (lf 12416606359) (lf 12416606359)) (lf 7047274597) (lf 1785946) (lf 8486529217773582450784)) (node (lf 55531042086981) (lf 1859795) (lf 125354526933016) (lf 16844980250))) (node (node (node (lf 88520954929301) (lf 138003608305758) (lf 88520954929301) (lf 88520954929301)) (lf 48933972254741) (lf 3244303) (lf 123159932829786)) (node (node (lf 7046733833) (lf 82470352011286) (lf 7046733833) (lf 7046733833)) (lf 53332690018385) (lf 3440993) (lf 8412670162993851039802)) (node (node (lf 11585104751532957909034) (lf 6980042826) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 1941613) (lf 123157785346106) (lf 138001058430984)) (node (lf 15503794375) (lf 140754200461496) (lf 8486457120597125791768) (lf 1130534359092019232))))) (node (node (node (node (node (lf 286739) (lf 1130512369261789222) (lf 286739) (lf 286739)) (lf 40136939708425) (lf 1007707) (lf 8486511163792654336024)) (node (node (lf 101715094462601) (lf 6125057697579801018376) (lf 101715094462601) (lf 101715094462601)) (lf 1098999269653364884) (lf 3162391) (lf 139652607492186)) (node (node (lf 10994520702001000833058) (lf 104458571202586) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 12986944728738600517664) (lf 3457381) (lf 9150566947541339553850)) (node (lf 137451571470514) (lf 7315693613) (lf 109964048269376) (lf 137997836812296))) (node (node (node (lf 13423018121) (lf 138004682096682) (lf 13423018121) (lf 13423018121)) (lf 57730333745161) (lf 2105533) (lf 128654404042796)) (node (node (lf 2214846487) (lf 882780299661443080) (lf 2214846487) (lf 2214846487)) (lf 66526426865689) (lf 3162411) (lf 8633913990591875072044)) (node (node (lf 129754989961380) (lf 1071946878650482724) (lf 129754989961380) (lf 129754989961380)) (lf 15772475619) (lf 3473785) (lf 8634085142770878251080)) (node (lf 140200686117051) (lf 17114718443) (lf 136353133035596) (lf 16845176844))) (node (node (node (lf 5436088337) (lf 138001460691006) (lf 5436088337) (lf 5436088337)) (lf 44535388872717) (lf 1153061709118423230) (lf 126456722931776)) (node (node (lf 15033704600) (lf 96762929217548) (lf 15033704600) (lf 15033704600)) (lf 6510321755) (lf 3309887) (lf 8486421102795223040044)) (node (node (lf 12886352044) (lf 104465953275966) (lf 12886352044) (lf 12886352044)) (lf 1892455) (lf 3539327) (lf 8412724220483030745172)) (node (lf 141300197630113) (lf 811091) (lf 136354743648356) (lf 134700241584150))) (node (node (node (lf 152833727062034) (lf 138003608223818) (lf 152833727062034) (lf 152833727062034)) (lf 12396576851988690042896) (lf 3514795) (lf 125358016593996)) (node (node (lf 1368103) (lf 792714904183635988) (lf 1368103) (lf 1368103)) (lf 69825498701903) (lf 3178833) (lf 9371972904725949218860)) (node (node (lf 104465954128038) (lf 104460584681534) (lf 104465954128038) (lf 104465954128038)) (lf 7047258185) (lf 2031736) (lf 9150621013826612281444)) (node (lf 125908377247941) (lf 2007269) (lf 7822194189957278826520) (lf 1130494776672829472)))) (node (node (node (node (lf 872488965) (lf 1130525563401519142) (lf 872488965) (lf 872488965)) (lf 57730333745223) (lf 2056411) (lf 8634112137980363456536)) (node (node (lf 101715631349897) (lf 6494001586253917896712) (lf 101715631349897) (lf 101715631349897)) (lf 14967005383) (lf 3326231) (lf 136354475212896)) (node (node (lf 26941055131685) (lf 101165807894560) (lf 26941055131685) (lf 26941055131685)) (lf 141302345490593) (lf 3244397) (lf 9371999934020294885434)) (node (lf 12953559213) (lf 15906726117) (lf 136352327729216) (lf 134700240912396))) (node (node (node (lf 1207006484530069517) (lf 138001461477438) (lf 1207006484530069517) (lf 1207006484530069517)) (lf 58829174317131) (lf 1941725) (lf 119859250413626)) (node (node (lf 6375596059) (lf 891787499989942280) (lf 6375596059) (lf 6375596059)) (lf 66526426767385) (lf 3522861) (lf 9150449846254446313516)) (node (node (lf 7449485359) (lf 101166210678822) (lf 7449485359) (lf 7449485359)) (lf 59930430971941) (lf 3219847) (lf 9150611991234194735176)) (node (lf 1581121) (lf 16040960177) (lf 136353669906516) (lf 134700107235348))) (node (node (node (lf 1812127763) (lf 1130534361105285182) (lf 1812127763) (lf 1812127763)) (lf 15839494349) (lf 17249067201) (lf 112163608428616)) (node (node (lf 6644080675) (lf 12348882956) (lf 6644080675) (lf 6644080675)) (lf 6510321741) (lf 3440961) (lf 8265096202707324796972)) (node (node (lf 417811) (lf 107764488208452) (lf 417811) (lf 417811)) (lf 108203214782563847118798918) (lf 128653061865496) (lf 9371954912317672259668)) (node (lf 9445602263833815416992) (lf 2056437) (lf 136355146301546) (lf 137999849668634))) (node (node (node (lf 1253401) (lf 16442523728) (lf 1253401) (lf 1253401)) (lf 6107603027) (lf 3326217) (lf 119860995244116)) (node (node (lf 2617548809) (lf 81370840432660) (lf 2617548809) (lf 2617548809)) (lf 12913288357382577569822) (lf 3391829) (lf 8043681238323460374586)) (node (node (lf 104465551376534) (lf 107759119499332) (lf 104465551376534) (lf 104465551376534)) (lf 61030211084331) (lf 126455380754476) (lf 1103463281693196296)) (node (lf 125358554284229) (lf 8523800679) (lf 8633913979596758794264) (lf 138001058627616)))) (node (node (node (node (lf 4630683653) (lf 138001460477994) (lf 4630683653) (lf 4630683653)) (lf 57729796874309) (lf 208915397443676) (lf 102266124582956)) (node (node (lf 828746454143238280) (lf 828759097586614280) (lf 828746454143238280) (lf 828746454143238280)) (lf 14094483606) (lf 3277083) (lf 136354743648356)) (node (node (lf 11068532859376786292772) (lf 747687705076613156) (lf 11068532859376786292772) (lf 11068532859376786292772)) (lf 1153045214564941984) (lf 3482023) (lf 8412724209487914467392)) (node (lf 35738356244511) (lf 1941677) (lf 128656283091016) (lf 134701180551180))) (node (node (node (lf 1140957193) (lf 16845832272) (lf 1140957193) (lf 1140957193)) (lf 12175328513094859710530) (lf 2089087) (lf 128655343566906)) (node (node (lf 53330676293663) (lf 74773770731528) (lf 53330676293663) (lf 53330676293663)) (lf 52232909840411) (lf 3424565) (lf 8265042159511796252716)) (node (node (lf 4228243495) (lf 91266445148198) (lf 4228243495) (lf 4228243495)) (lf 13134568226422340206628) (lf 3441021) (lf 8412697194487219961932)) (node (lf 175926222913568) (lf 140753462198448) (lf 128657491050586) (lf 1130491477466808342))) (node (node (node (lf 5704425477) (lf 138001997447238) (lf 5704425477) (lf 5704425477)) (lf 6376005711) (lf 2105569) (lf 125357748158536)) (node (node (lf 368677) (lf 6980042764) (lf 368677) (lf 368677)) (lf 14832853197) (lf 3227973) (lf 8634058105779951190060)) (node (node (lf 20669939732) (lf 1071965575314260038) (lf 20669939732) (lf 20669939732)) (lf 127008761233574) (lf 1638472) (lf 8486529214475047567450)) (node (lf 46734143692867) (lf 2056419) (lf 109961363914776) (lf 138001460477978))) (node (node (node (lf 48930482233367) (lf 16442523736) (lf 48930482233367) (lf 48930482233367)) (lf 1744981) (lf 3326221) (lf 128657088397396)) (node (node (lf 7046750217) (lf 101165136936982) (lf 7046750217) (lf 7046750217)) (lf 139653010940122) (lf 3391835) (lf 8265060181606887161914)) (node (node (lf 136352328261784) (lf 108858631127110) (lf 136352328261784) (lf 136352328261784)) (lf 1126030764565946594) (lf 112162668904506) (lf 137997836435464)) (node (lf 12027736546106405347394) (lf 206716307161176) (lf 9371846792941266337816) (lf 134700912541728)))) (node (node (node (node (lf 1245321) (lf 16845045802) (lf 1245321) (lf 1245321)) (lf 57729259970569) (lf 2056381) (lf 119858310889516)) (node (node (lf 1270064574955216914) (lf 101164197216264) (lf 1270064574955216914) (lf 1270064574955216914)) (lf 66526963769429) (lf 3244321) (lf 136355146301546)) (node (node (lf 103365905588388) (lf 792723700276658212) (lf 103365905588388) (lf 103365905588388)) (lf 7181475939) (lf 3375481) (lf 8265096218100487585864)) (node (lf 69823216705583) (lf 1957999) (lf 123158993305676) (lf 16442327052))) (node (node (node (lf 2214731785) (lf 138004682702958) (lf 2214731785) (lf 2214731785)) (lf 44535388921869) (lf 14093884496544902398014) (lf 116561118134336)) (node (node (lf 10625756950164884619280) (lf 87967909806092) (lf 10625756950164884619280) (lf 10625756950164884619280)) (lf 137453853442267) (lf 3359035) (lf 7822338316140471222316)) (node (node (lf 4362477615) (lf 12348882986) (lf 4362477615) (lf 4362477615)) (lf 1099008066820260036) (lf 3359103) (lf 8634103159368411021388)) (node (lf 106115557171377) (lf 974931) (lf 126458870415456) (lf 137998776221718))) (node (node (node (lf 1736853) (lf 1130534361642156102) (lf 1736853) (lf 1736853)) (lf 7449731147) (lf 3227907) (lf 139651399532616)) (node (node (lf 15302230181) (lf 738671708655091732) (lf 15302230181) (lf 15302230181)) (lf 1008927827197329612) (lf 3260743) (lf 9150593961442522431532)) (node (node (lf 12819308711) (lf 12348883024) (lf 12819308711) (lf 12819308711)) (lf 8121032807) (lf 1835104) (lf 9371972933313251541088)) (node (lf 97926681079912863791333380) (lf 1859763) (lf 126454038577176) (lf 16845045786))) (node (node (node (lf 84122774184073) (lf 1130534363252768862) (lf 84122774184073) (lf 84122774184073)) (lf 12544200349672429731908) (lf 3260687) (lf 125358956118106)) (node (node (lf 7046832137) (lf 82470352060438) (lf 7046832137) (lf 7046832137)) (lf 53332690018337) (lf 3490145) (lf 8265123232001670463546)) (node (node (lf 11585104751532957909018) (lf 122052770775114) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 7315742821) (lf 126456320278586) (lf 1130507969201946632)) (node (lf 15436677319) (lf 140754200461496) (lf 9150539907251877609496) (lf 134702523777060))))) (node (node (node (node (node (lf 548883) (lf 137999849963558) (lf 548883) (lf 548883)) (lf 48933703852103) (lf 1007675) (lf 9150593950447406153752)) (node (node (lf 88520954912905) (lf 6493992579054663139336) (lf 88520954912905) (lf 88520954912905)) (lf 1098995421161226388) (lf 3211543) (lf 125359358771296)) (node (node (lf 10994736874783114616866) (lf 108858631045146) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 12986944728738332016672) (lf 3506533) (lf 9371927876426256826426)) (node (lf 137451705688242) (lf 7315497005) (lf 112163071557696) (lf 1130525561388253192))) (node (node (node (lf 1206988890464952324) (lf 138000521101360) (lf 1206988890464952324) (lf 1206988890464952324)) (lf 110514274869385) (lf 2007277) (lf 139649520484396)) (node (node (lf 4228128799) (lf 882780300735184904) (lf 4228128799) (lf 4228128799)) (lf 66526963769417) (lf 3195179) (lf 9371783753541599313964)) (node (node (lf 1062952877965025444) (lf 91264431505446) (lf 1062952877965025444) (lf 1062952877965025444)) (lf 128658297356515) (lf 3506553) (lf 9150593976835685220424)) (node (lf 17114341567) (lf 17114718439) (lf 125358553464916) (lf 137998641610772))) (node (node (node (lf 5436219409) (lf 1130525565012131902) (lf 5436219409) (lf 5436219409)) (lf 129757137707204) (lf 17249067257) (lf 128655746220096)) (node (node (lf 15033958561) (lf 107764488110092) (lf 15033958561) (lf 15033958561)) (lf 6241869909) (lf 3350935) (lf 8633995055385167888428)) (node (node (lf 1466419) (lf 104465953521726) (lf 1466419) (lf 1466419)) (lf 61029942616103) (lf 1245208) (lf 8486511196778003169364)) (node (lf 9445602264933595545776) (lf 811059) (lf 128658296356966) (lf 1130534358420930582))) (node (node (node (lf 152834129723415) (lf 16845176906) (lf 152834129723415) (lf 152834129723415)) (lf 12396644407632502292496) (lf 3383707) (lf 128656551526476)) (node (node (lf 1324114368627269666) (lf 101165002719252) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 69825364451407) (lf 3211601) (lf 9371981911925203976236)) (node (node (lf 104465954128022) (lf 891820483728162884) (lf 104465954128022) (lf 104465954128022)) (lf 8121032777) (lf 2080894) (lf 9371981942711529554020)) (node (lf 1026937276964864197) (lf 2007253) (lf 8264916047727113371672) (lf 137999447048224)))) (node (node (node (node (lf 1409359877) (lf 137999850209318) (lf 1409359877) (lf 1409359877)) (lf 48933166964745) (lf 2056379) (lf 9150620972045170425880)) (node (node (lf 6789122479188201341064) (lf 828753600028393480) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 14966907031) (lf 3162395) (lf 139653010145376)) (node (node (lf 26941055131661) (lf 101165808025632) (lf 26941055131661) (lf 26941055131661)) (lf 140752589668572) (lf 3309933) (lf 8633995066380284166208)) (node (lf 105565801365676) (lf 15906726061) (lf 112163608428616) (lf 16844537868))) (node (node (node (lf 385041) (lf 138001998348358) (lf 385041) (lf 385041)) (lf 58829979623499) (lf 1941693) (lf 123157785346106)) (node (node (lf 4228112407) (lf 74773770616840) (lf 4228112407) (lf 4228112407)) (lf 1794139) (lf 3211569) (lf 9371810775139363586092)) (node (node (lf 3154468903) (lf 1071957877524906022) (lf 3154468903) (lf 3154468903)) (lf 57731139018789) (lf 3375485) (lf 9150620998433449492552)) (node (lf 35738356162593) (lf 17248936113) (lf 139652204838996) (lf 134700107366420))) (node (node (node (lf 1220629) (lf 134703328395332) (lf 1220629) (lf 1220629)) (lf 129757137707204) (lf 2105593) (lf 116561655005256)) (node (node (lf 2886000675) (lf 108858631045132) (lf 2886000675) (lf 2886000675)) (lf 6241820749) (lf 3506497) (lf 8634031084182186917932)) (node (node (lf 1532083) (lf 107764488405060) (lf 1532083) (lf 1532083)) (lf 108203214782563847118798886) (lf 1409068) (lf 9371981933915436531796)) (node (lf 5033730115) (lf 2007267) (lf 139653681234026) (lf 16844668954))) (node (node (node (lf 18143619768341) (lf 16845176912) (lf 18143619768341) (lf 18143619768341)) (lf 1745107) (lf 3178765) (lf 123159530176596)) (node (node (lf 7046750245) (lf 81370840498196) (lf 7046750245) (lf 7046750245)) (lf 15101321435) (lf 3490133) (lf 8265042167208377647162)) (node (node (lf 12953526425) (lf 107759119564868) (lf 12953526425) (lf 12953526425)) (lf 59930564976683) (lf 128654404042796) (lf 1103464381204840456)) (node (lf 125358554316997) (lf 2039929) (lf 7822320290746845429784) (lf 1130507970812559392)))) (node (node (node (node (lf 4630814725) (lf 138001997414442) (lf 4630814725) (lf 4630814725)) (lf 44535120437257) (lf 2105595) (lf 105564659515436)) (node (node (lf 828750302635278472) (lf 792708308187611144) (lf 828750302635278472) (lf 828750302635278472)) (lf 14899789974) (lf 3293467) (lf 139653278580836)) (node (node (lf 11068532859376786243596) (lf 8781397866791225835556) (lf 11068532859376786243596) (lf 11068532859376786243596)) (lf 140752589668512) (lf 3359091) (lf 7822338331533634011208)) (node (lf 69823350956091) (lf 15906676941) (lf 139651399532616) (lf 16844668940))) (node (node (node (lf 2214731789) (lf 16443179096) (lf 2214731789) (lf 2214731789)) (lf 12175328519692063694914) (lf 69826438225983) (lf 136351925076026)) (node (node (lf 53330676293657) (lf 1071931485487693832) (lf 53330676293657) (lf 53330676293657)) (lf 104576584825608357357961290) (lf 3473717) (lf 8633977040986658373676)) (node (node (lf 7449468967) (lf 1071947978162110502) (lf 7449468967) (lf 7449468967)) (lf 13134550210374361710628) (lf 3473789) (lf 8634058123372137234508)) (node (lf 106115691389105) (lf 17181802672) (lf 136354072559706) (lf 1130494776001740822))) (node (node (node (lf 10182981044251920580612) (lf 138001997496390) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 7449747535) (lf 2105537) (lf 126457259802696)) (node (node (lf 827429) (lf 675621314945531924) (lf 827429) (lf 827429)) (lf 15101305045) (lf 3293509) (lf 8412724198492798189612)) (node (node (lf 20669825044) (lf 12348686410) (lf 20669825044) (lf 20669825044)) (lf 130857387475110) (lf 1671244) (lf 8634103167064992415834)) (node (lf 46734412161093) (lf 2056403) (lf 112160387203096) (lf 138001997414426))) (node (node (node (lf 48929945346057) (lf 8255242328) (lf 48929945346057) (lf 48929945346057)) (lf 48933972369429) (lf 3162383) (lf 136353669906516)) (node (node (lf 3288637449) (lf 855766397539041302) (lf 3288637449) (lf 3288637449)) (lf 1843297) (lf 3277151) (lf 8633995063081749282874)) (node (node (lf 1531963) (lf 108858631192646) (lf 1531963) (lf 1531963)) (lf 137454927315179) (lf 116560715481146) (lf 1130500272620437512)) (node (lf 1468229558850879559) (lf 206716307046488) (lf 8265096191712208519192) (lf 1130525562998865952)))) (node (node (node (node (lf 13423018121) (lf 138003608223786) (lf 13423018121) (lf 13423018121)) (lf 57730333810761) (lf 2105589) (lf 123156845821996)) (node (node (lf 1270064576834289691) (lf 101164197412872) (lf 1270064576834289691) (lf 1270064576834289691)) (lf 53332287332377) (lf 3227943) (lf 139653681234026)) (node (node (lf 1062952877965025444) (lf 792723701350400036) (lf 1062952877965025444) (lf 1062952877965025444)) (lf 7181492323) (lf 3408249) (lf 8634031099575349706824)) (node (lf 11732417495893935505438) (lf 69826438324327) (lf 125358016593996) (lf 16844980236))) (node (node (node (lf 3288473609) (lf 1130512370872401982) (lf 3288473609) (lf 3288473609)) (lf 59928551710789) (lf 140203773386943) (lf 119859653066816)) (node (node (lf 87046201075363972919787536) (lf 90165859352588) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (lf 137453719216338) (lf 3391803) (lf 8043699245025388494892)) (node (node (lf 4362477613) (lf 6979928106) (lf 4362477613) (lf 4362477613)) (lf 1099008066820260004) (lf 3383707) (lf 9371972922318135263308)) (node (lf 106115557105825) (lf 974899) (lf 128657893703776) (lf 137998776270870))) (node (node (node (lf 14228324501) (lf 16442327114) (lf 14228324501) (lf 14228324501)) (lf 53331750412361) (lf 3252619) (lf 116561923440716)) (node (node (lf 15302230181) (lf 747678908983590932) (lf 15302230181) (lf 15302230181)) (lf 1826911) (lf 3342663) (lf 9371954890327439704108)) (node (node (lf 12819308695) (lf 12348883032) (lf 12819308695) (lf 12819308695)) (lf 7047274569) (lf 1867876) (lf 9371981940512506298464)) (node (lf 117111747322053) (lf 1728691) (lf 128653061865496) (lf 138003608223770))) (node (node (node (lf 101715094462613) (lf 134706147213416) (lf 101715094462613) (lf 101715094462613)) (lf 12544200349672429731860) (lf 3293455) (lf 126458467762266)) (node (node (lf 1333122667527847944) (lf 82470352125974) (lf 1333122667527847944) (lf 1333122667527847944)) (lf 53332689952801) (lf 3514795) (lf 8412697184591615311930)) (node (node (lf 11585104751532957843482) (lf 6980042832) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 7315742797) (lf 128655343566906) (lf 137997836697608)) (node (lf 1646665) (lf 2056315) (lf 9371900836136794882072) (lf 134701181108260))))))
set_option maxRecDepth 524288 in
private def p14920 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x20044f18817051e281a4f7c0bb104a103420482f505ee21ec1188817142e27bc41184d9042214ac27282691035285e50888551427094442b4a1184b2094c4304a0790b21ee24f7c409081620640e881f913bf0d141d5487b881202ac1ea840b07560d5414788191002206c3dc813504a22166026845e8953102420784a9035520be0848005800a026a414c843104f057441a4807807a00fc0208843104e27443f947e3836e20ba245c00d005502ee4e180bb10d6207c24580ab13be028c42387f713a2058c41480f11019122e204840b07560d1405d8865100e211c24587e3106309440e887c2900f102420583ab068a09440208131006611e423d852d0a36124425384db00121f0c3f1c8590462203407a887a8f87082c0fa44a9836e20e2245c86504a2010426d84dd0a36144c23d848b006604a40978829101a27440b187f7095227ba05dc0bb0f860ad420d8417081e210443089fb13a20c542bdc7f105fe15ea3e1ca0702620ad40568409081621840208255006611ec28d84db07560d140dc88550462201c07a88668373095410581f68177026450887e30f8610242078a13108e06ac0d680bb0fee06e441c47e38fc60ad450880990812103c4f78841035606b405d87f1037220c2508ca111426211c0af8838942705e440f4a11856a1f8c420815f10611f8e0bc87e294130d541d54a07856a2062500c23110ad27e63dd87bd001208da240c481006527be3e182b50f7927a642382b510811f8e40c82b5103d0bb621b82ec8c2328043f1423786e208da118c40908161842004c13102f2001c00480a1046204224e9c46103ed12a603984a89377096c430484d841609a2408c1790df91f763ee81370272200a3eec811026a21323e8c437056a0bb23e5c17903411e9e003809c8a3314cc28c83ca833f05e40cf461381362724249461186a20eaa2f6c2ff04d1116e005803313a6116a26ac51b09a9137e26384de892f131427c8496897f27a401940bb80e602ea25ec08902e912d601a8027003611ae23584728953013403044a582f20412242c13f03690fe60cb81b0835f14cc25f40bb807a029405d806113c212720b8c513095101ee4fd81af0f4e106c2068409082e01ec00e808700fa281c50487de80f71dc41fc84bd07f206bc1ec84090816103c03d87b302ce05bc0b881c10f9201cc30985ed0c2205240aa84bb09a614a450580fb142501ee1fc81af0f4e01ec02c447589d6131c23a43f98fba1f443f081af0f4e0f3420b80fb01ea0fe43e987cb0f9a05840ae817501b61ecc3ea806d0112042c4f787c90f1e1f3c01e800d0262006c234852b090a12940308005020d06be0278a1100da1f4c0d78083011a1ecc3b887dd001e12d43ea80af13f2121429584690fa2006c01a878e8fa308943f044b582ba27443e841af835e1f4c508816f07fe1024205840f0c8e1a7c31a8149032e12d20d7c7c914221f4c0b783ff0816103c3238635035e26ec3ea80eb02ba1f3250ac52109992846027841b079a102c1eb82851421284e3e5814301b51f463e680f10fa128462ef80530ce9283e1f98a0d882a147c2998530894312dc0e4c515094101ee20e841700fe01ec0e4446588ca13ba505c3e907e5282618c82f489eb14cc27a4a0785be0f5c149452382760e741d945218a46148223fc47f006513b629984ec940b05240aa44bd836e1f4a25ac17d036212d425e4a038292054a29ec53f0a7a26f2500c7cf06e21f624ffc081003926664cc877093fb04ec4fdc41708320eda4ddc14913751ed64f787b301461ed24fcc061009a01243d349f7820e00cc4e984a6893f146c24f49f5810a0072235c51b08d527ce03980ba9377054c4dd817c93e314fc25e44b382a612cc1f949ef814a02a43e44471900e0d2c42a44678a5a11c221ec4670a7a10f24f6c857051e21aa4f5c52d094d27a623b852b08dd118626f803308c212024f3c47b0065279628d84da93c70d2c0e881f893c3146c244445f806611ec22f848900d1277e05480ad0f852776295848493b7144c24a49d9815201824ebc52d0921275620e84190245274e296847893a3103c20481bb0355273e207840b0ac6040c2a841b9881e10240dc81aa939b01344e5c03308f6272622f848900c5271e1f4843b13160fc24e2c43b0a7a119c297c52f0829270e20c8417076126361f4898c938311241d3844283bf0f9c0ef82db050526ee4dd84bc88cb119429349bf80d605a24dec3e9087926ce4d984bc8967147c229c53309650ff61f1845302e20ff2227c3e3089e0fe225ac467099110f6200843c88c712d40d98463099926ee29f84b0937305544d1c415134612d24dbc393086513ce29f84f2936b13cc4d9c53f0a3926c61f183f8935f148c25a49ad85b60e5c123c1e5048d26ae18184fb8a42148c27d49a987ca0cf42168282841b083445882091155083645688b3041a22a20c2c40f031606124d3c40f030922b610f820711592696289848a8aef06142bb4503882a140c4d1c5230a6926861ed829284cf0944133499f811a00724cec3e307f9266e20b841b063126663bf82b50f0d265e06180c508b20c2c2194995882a06c429885330995264e1f983350a3e1406299850093230b64219498f880a0b2411782b8931b0fcc21d898b8a3a262629f853c930f0d9c15383f6930b0fd44c1c3bf02a5) (ReplayFast.packedGroup 6 0x102c03b808102720eac09ac1fb003d02ee01d879680ef206c3e78819102a106c20684170fce011443d8315103e0ad4050406380c604c4097880280c702ec40a400180c601dc0ae80010fa5031612c8231107d018e03189c2817f20941a58800813f106c20684190f1e093404f87d8817704d4400406380021f5400087db0002018c03b82310fad01de00087cd01ea1f82031c40b0812099c1d5834500c604c400082530176000c019847b0a36136c0dc87de80c700043e7400381621f7a000c26713f60004001806300ee018c12c886080c7094c12b825110d208c442a40038002000c03180ab106a1ed203bca011385018e0018001104e000c031884300ee206a001c001000602ac05487b513a200643dd828f107e1e6c30988408007000400181910fc6000c00080bf1386057405d8838817f000c0f8800102c60f5c16f82988007000c4e1800100c610342078231107e002440b40bb8416103420482f505ee20ba001c9c300c6106c206841900061e6c1268841013f08f42cd40038812102c1d5834500c6103420785790b72000c0ce803280ef05e4098803308f214b4248809e803302ac0568846800711ec28d84db08f214b424888310f8602ec420400187b210242078001035606dc0b480190006270c09c828f00ed000e42c80028033000405f800113a2018c20d840d082e216418a80190fca2034050c2ff0b6100664e880a1081e10240d581b70322018c1e6840d07fe105c00c83fb0b7216dc07a898c817f103c20487b8803302fc204840f035606b400c84a8817f102420781ab036e27443f64019826e00cc23b852b09ca126417f80bf003217b2050c0ad01461fda03bc9bb10d50006000880b1011000600080a100ee095c128882910d101de0508001081a102417a882905ee1f7403b820b0f7a0312119c52d09c1028600080630466095c12880a110d108ce055800100c602843ee803308f211ec296851b0922129c27084db0912031411987c7051e21344fc89e2846710342048063014202ac019847b0a36136c06284770a56139417a82f70f6d0316105847081431034207887b001305e42bc4001800600044238803015a212c40a8223025e0312001c25504a22192000c0030fba1034055803308f214b427080630812103c0008221001202840bc8707046e21e2050c47d0a2613dc23c852d09c202ac031880710490026055803308fa144c27b84790a5a12440318007014205e417688248003103423c852d09c2124423b852b08d202ac0318409081e1e9c00481790e0e0284000801b00da08cc11bc237102108ce3fd88051079002623e851309ee02ac0318825103e10dc17582fb1039000e031840d0812102c20781390756000c004880f1002088c0bc81fb0dd900260558063026a00cc23c852d09c203141118867001208ca062c03308ee14ac272826501ea219c004c23d0f49000e0558003001220344078223100203140988032818b11dc295846909ca006c13485ed00da0bdc06287e4801302ac09a803308f203d429688670922129c0048822902310dc4324807903e10dc175826104662062176c2ed10e51e9e23c852d092202ac03187a6900b070406147fb882e106c18a8063081a103c43e87fb104a0bfc408447183e207cc0fb81d108e221a205dc0ab00c6001c0e880a102f22062031c063100e27ec402840d0176102417a8063106a266a402c063100a215c3f1c9c30812105c20c840f046220fc0d587e3076d215e42b89c290b3103420482f50836105c4e8831880ef20fc14787bb108a013405480771395215e05d806313f620a6206840905ea106c20b8419081604e41d5831903f627443cd824d1096210411e82230b1d2016031880510ae20a23dac0a30f6a058c3f74857881a02ec20482f505ee082c4e1882f84a6102420583ab068a20ba41ac9d1108520be3de81f6900b07c43dfc13913851ef626c852b09ca09a23dcc1ab036e20d2309c00d03a208f401484730a36136c402406380c6099e01a80410f3d04e61ea840908162822031c13902f202ac05d80631422099c42a828f0f7a218c02680770c25099e05d8063142209741288267140221c2133c19107b2215c147816c80c704e409880ab017600cc23c847b0a5a146c24884a709121ee4133882f10aa0a3c3de804d00c601dc43142678f7204e409880ab006611ec28d848908ee14ac27280bb0f8e1efc133884d10aa0a3c3de47bf881a102417a82f70f7d1f1e3e3804d00c601dc43c47bf940208c43dbc2690446216a133c40d0176102417a82f7027204c4055803308f6146c24484790a5a129c23b852b09ca05e416f87b7019e0424117884d04ce27b43df47c790ba0a3c3e3484d81562162405c0f510dd1ee609c8131015600cc23d851b09b611e429684a7092205e43dc882f109a202c0f9484d84162182405c491101520be0bc813101560dc4417480b800e026a3dcc139026202ac01984770a56139405d840d08121ee417a886105ee21323dcc139026202ac019847b0a36136c23c852d094e124400488050812102c0fc8345075621c209cc9ef0272095c12e8860827327bc09c80ab017600cc23d851b09b6122440c880b102e0a3c3dc804d00c601dc40e480b83a2206c402c20b03e51ede402828f0f6e013403180771015278e09c80ab006611ec28d84db1032)) (q (ReplayFast.packedGroup 6 0x14d2299c1a70a651c1e1f483f08ddb0c8412b4613858a0b8c15b4611864217b60fd83548b0710042018583030e15fa2d5c2d90b55073606081cc8b870f5c13e452d870e14b22dfc51f08a628122d5c3930499167e1c1837f0ad611cc2b744b781c204921bcc379096d16660c68143024515ee16b84f88a9f0d741b185c28a7f268c501453d8a3e114c501453b863a0cd2296c381070a14b229cc26d04fd09c616982708a6f151c02985588a6b09fc0aa843709e109c613882828a6711341454123872a048a298c32107c114b62d184730b3d04de13982f3026d145e203851688d7003400d846b091514ae2ce829d0b31146e2d5829d0b7d0d0e1a1827c8a2f0e04081852f13e205ea143c2d5050d145629e851c8a2708f401444cd935e13320d1c1a302e10e8617383a10871144606082d70631143e16b84328a1b0b5c0cf450b871610ca284c391076d14161c8843286870f5c1a144ff85c60b14182428585a609c414243c589da140419983c504f905fe0cb817e8373078c13781b889fb115418c44f984de0a1227bc1e5046113be035816689d70c8c0c144e5832204e2270c06b0525136e0f189a889b30fa41fa44d3816e0c22133c27104cd13460c5843285730b1c15c44c7942a06ca262c37507720fd2261ca0d07e112fe50683f488df14841fa42b984da0ae218bc2d50505009e0098037004e00ce01989dd08dd0c4618b842306210eb613982d105de099a0e2c3ad086506fe0e281bf086512ee137819e895b06f421944ab88960bc4145446d8442006c236837704d111ce1c5847289530c8c12b418787160e940c344a7858a0cf2252c2db0865126e0bc80ab0135077e13781de817b02f40148467093511ce19182888887110c23944a387160a2224cc14902f5125612280288923022c00e41218026009a08ec121085e0472247c04d014627242394489888e2672241c44b05e20a6223ec087003911ee1a183fb060511e603f8058817f012c05f4069809a01a205fc131017d11de200898c8067029401944718802271a22ec22111590dce2018372856f101415b4439880210e20bdc40702f50ae620282b882ff101c0bf417d880e05f221dc40108750d062998340888b14cc255400b8a36002a221c51b0905110626984d0886f134c25d441589a612b21ffc4d309450fee27f84fc87af13fc27743cb8a2a142a1c4c5150a110de628a850485f714fc17d42ed898e0bb21bbc4c709d50bae27c82ea86eb14ec20a43438a7210521a0c53108290cfe29b8414867b14d420a42fb8a2e0f2a176c51107110bae287838885d314341c4400b88ba002a160c04d13b10afe20489c0857b0f9419f42bb8812110a14cc40908810a2e2048444850b0f9c142428988160de2143c40d05790a0e20682be84cf103415d425787ca0cf211bc3e5068508c61f2834083f30f9c14541b987ce0a1a0cfc3e7050506761f38288830f102c1bb418388160dd20c0c40f030d05c620781828273103c0c04137881a0b02000c0010f0904d6000877e821300043bb40c5831a047a05fc0ab02f2026c057810881770bd413982be815f05c424a40a189f2131204fc4230862071a031c3d900c605a404f828f0f7d027e20d800313a2105c20c809f0f921f7c3c7824d0fb60c5417f823d0cc5027e001840f081206ac206809f056a156a04fc81f0286273c2a740638006102420781b703550186237852b091d00ce024806f00c10016000877a800700143ec800300c608c43eb81d104b21f543e7813100021dc43ed87e1041200cc05787c88067102420580a7008a00cc23d851b09b6277c0fa4005813e20b404f80050002267c3be409f800a000404f80af0efd027e002809f014202be4cf83d913fe059a050c17900021e0420d8419081e1dac126823d0ae9027e00280010eea00740468812800b27ec00289c280ef07ec14a400580061024205823107560d1400288410fde03144218077107e212c0e8820903ea136429584e504d20c0442240058006102420583ab068a08c405580051032218405d885510ce04c4129820913a50016001840908160eac1a282310142051404f8135021605e409880bf015600cc23c852d0922129c00284a48143000c11880bf081610241d58345035a02840578135826a1fcc01d8792826b011401b879e817f096450940af826202ac019847d0a26130c0cf40a18462027e3f3881b142e208c40b8045041207440fa84d90a5613941348301103901ee019847d0a2613dc174401988fa00ca004c4bf0055000e00489c300321f54057800300f61eca00cc0ab015200643dd807b851e04e2004c3d9001205b2031c61100f500264e1806300021024205809f02720eac14780a100121dc2050c08102690026000840d081e2664004877c813f106c20b8419014201ec3ec87db0f9204e4147809f062a1f7c126822f05fe1672050c06302720a3c05080010f0e27d441c40a1882e106c1478315081e02844f482b502f215ec43040a1882e106c1478315081a02fc0bc884301421fba05fc40d081e15e205dc861008a1fc203bc843008a1fba031c063103201dc412825d017e02ec01940bf9032209412e847b08fa146c28984db09ee04dc05f881e826f2064412825d026e1f3a05dc0bb103501f603e801c817f0a3c40b81d1017e07e209bc7d1102901de00087750812) (q (ReplayFast.packedGroup 6 0x78c376435186a203a21c5c38b074513de3f985c282430e5c27b4037806e0482288c4010de91146228853a849711642884249849610b4124474985920cf23a0c2d708951ce617883108e4b0eac1d8471f8e4a1c7c15387488e4301ac270816787be059a2a5c2c70fed15262a582a7055615222a5c54b055a164238ec9d100051c3e49188b501da24d208ac10302291c3649088cd022224f237ec14902f91bd620384030e19126624c86fd05921bd237bc38707021bda24cc2c5059a1bca086c10d09310ece1c383810e1d044e21283b2821f043c49d88c502222472087c10f021a044c461410f917e043c48d417d832e05f2084c9fd02110c2616583088df3059439c81748ddf09cc1f043a38746060a35cc6b90dde0a8437c46b9853a1ae2093c143024d118e23181528dd706bc28c82b302f91b7607489be892f012c24d84970f951b460cb81b28d730a9c37546b381aa280a104c2090446226a2f8c6b5053a1aca14dc6b90dba0a6c36845ef8be217bc155871c8be30a9414e85f08be70fa439042a9928225940bc890884c30b341308308853f0a7c2f982a90e951cc644f894301e224b2394c7310e521d020b5c06b02d51cc6398875305361d8a394c2a1053a1ca23eec7dd125203d444a481f8a7a282a3eec0f301fa223a3cdc7dd0f351f7e06c881e8ea3100420187508f9f1f3c19a44e58a3a2624272451587d21452197c29d059613141a087f7065e1f7a41fc449072620fa420c449107d0aee22482ba907f0e9c1d8483d889226da1abc1fb06ad14ee0b9899c86f303641bc853a8dc7101420187568d8f1b8c363483985ea0a4a390c3f5131610ea154c2a90e4120d620284030e6d06960d281709063074c3c0482f83f608a21e5c2a5079513be0b784ee905b07ec1a9482985be0a2a3acc3910f651d361c882bc8e7b02dc0da473387221cf2367c9ab07e91af635e838706fe1b3a35ec73307021af239cc06b02d91c9e136898e8a630f9429846db88061d62262c4c5086e054c1e183bf097d1b0636d837f07021b0236dc739070e1b6a14fc29f0be50a8e14e82a1054a17c214fc29f05461c9a3a0c74d054e1c8a303c74d055617fa2fec13f036117ce30385f3053617f2262c52909891ba6374837f07021b2a374c6e9070e1d02413c0d502a5209619081fc8fcf0e5c3f34759880210143ac4139829e06a409c47f7880a1fda411c2cd0ccd207e505881d9326147c1e387868f9f0efc1bc42858f9e0a1240dc395098120661c88236902f1a4c1c28624902b0b8c21c477187ce0e4c16d87709027098418148118d1e0b14342480f84de0a42406c3910dd9202e1be83810c41190634382cd0cc918ee32082cd0c75202634782cd0cd5150e171854309cb13944de47c3872a1f0a2e1c5c30cd9201e4d587068303053c0c045c3858a19ba283c5c30a0d200e21b898290030a6c0ec827c8ffb11541d847fb87d612fa21cc39f07da10e23fbc26d06851fce16382cb0cf50f2e029850286e70b64187433f867e0f2c1b9473d81a21eca371c37d0fe50dce18f839f06e51b1e371838507061b1a371c6e3070e1cf23f9c38106fe1b0a331c6630cbe0b343374663859e0b2c33147e5853a140e29a87e489a30dfc1be8664863b100c18e837d0a060cd2260c40f09a1079616d81e5033d11be26083e908dd1fc603582968fdf05d43fe47e388060c7c1f585190fc51fb60cb8a0b136612623eec7dd0a851c9614e82a10e491f9e0f086ec8fcb0fd40aac51f08a613b40aa478f8f1e0fda3edc4010fb51f8e28f83f28fbf147c1fb461380a6178a22ec26d0c260fa43ef420d841a1172238c6490c9619141cf84708fc30b8c09a47df936a0fca27dc4fb07ed145628a83f48fbb148450547c382861f0a3edc3410a3e282a3ecc4010682147c38347d785360a7432d427f8a3e0fc20aac27f079205523eac40107d212fa3e9ca0d07ed1dde1558776817b00dc05e47d184e613823e5c1310f951dae1f3876a8f9b11541db44b5801a12d2245c0350915113622687cc89d70e34275459f870e167a2c1c4070b050a6622482988f9f013c0ab47cd834e0aea3e4c1c1018d1f1e191838d0579039e06780e68f6f0b1c3db47b992b2258c1b8893c8f6f0b3c330420d8f6e083222ec7b71166117445a47b78f721eda3e1c4570769005e00b8215065e07723dfc0d501ae1882199c38306651ef6163826d04f902f600980bc8f77029402189ca85ab0b541264029802600dc0144061802a018202bc013006e015a256c1c30959119623283f68f73083c105821112fd04d628a8a0a80c7018c09a4539858e14e23dbc7b70442088c4bb47b792e608944ba47b588a226c23d9c32105791e9e1ed82948ef71dec448477188ae1dc23d2c45302ad1e7e102894c8a0b0f94282479b87d210e23cbc19713791e4e05489cc8f1f147c3c3c45302a516fe06b8a02888716fc1fb40578052110c02b47858efe226a21fc43f02d91e061c882568eff082c10b89488efb0e64219428180a60a021bcc37902a51dee075889689c703cc4434447888e26c224ac18b0271018601d80ad056a1254030877a89ab1354271477b80960272034c0a900d1039e09780e68eef02dc263c4c707ed112e178844b061d068e0c481a28eeb176c02986708ee3103c0c4843285330e9c14c476b84de0f8229ac3bd077e) (ReplayFast.packedGroup 6 0x42c01a826508d50ae61f1806d02ea20ca132c2650f390abe1f181750f31099642f8241109d08d63ca80fd028608d4036824d821612d211ac3e30fdd08ce13284e7046608d20f9c351076107b61f181750f55079e020846c82ff00fc3d5408981121e0c01f876c827b00ac23a8264822b0f941f381ec81fb026407e886c82270f8c0ba877881fb03f410a821310e903f61ca81ff08520f941f380fd10a6087c42840fd849a079a003c9cb08c2001c0f940f58bba014c33940f38fba1cc2077c0ef01ea222a078c0f101e603f419540f381e203e407d80ef111902663e4847307221f7c2718099021605140798115022615f208ac0990f92042c2f240f389c6026408587c90fbe03cc2f2858a81e7138c04c810b028a13943e487df08e613141b3813f055e03cc2ca85c70b761dec2f385cf032e1fda079c4050702040c1ba8939082a08bc08a87330239026604c80f30b4e1542079c0db0ad5026627283670fbe1f2404c80f306fe151c08ec5930b761682079c4730ac502663e484c509ca0d9c15787df08e6101404c80f30b8d026627187df0f9202643bd858b09ca13141b382af0fbe1f2420280e90ada164c2dd85a10a7e047411780ef124e05e4480409982ee13142728367055e138c3ef87c9080a06ac04c85cb01e715dc3ac4099898a13941b382af080a14bc4f884f30682150427187df0f920fa41d0817f0aa61394281806d098a0d9c1578099080a0d042a084cb032e1fdc36889bd01e604f43dd82b511ee25140b0893082ff0ae40bf858b0b0a0e8c2c4417f832e05fc21d837112090ae639382b90b0e065c0bf83710875138e28185990f920e442a7816f0fbe11cc06d87590ad6171c2be80d509c5153e2a785ae8fbf0d7427245918592155a157c2af105616422c3c5870b161f9c2c245478aaa1f9c2ab44c58ab61f2426284e506ba1582262c4e508e609c43eb875901a2158c2ac83670aaa1f9c2ab837f098a0a741d6855c8a07140c2a387df1057156c3eb82c903be155a3efc2710faf156416782cb0aae16ac2ae45478a8e15522c8c2c9058a163c2d585908a8f0d9c27245038a0613943eb80590a8e0aac2bd855c8faf140c13884e50f9211cc1c882470ab6158c2ab840506fe13143fd80d10eb215823e4c4e506c6157a281c4e50a6e151c2ac82a50a05091e16d82468af315e42ba822f0afd1e1e20284070af1167633b859b8b3a0b142cd46778592196e16685b08ad713941b1835d0ad61d642b645e78a5a167c2f344bb83c612ea2ddc1e1049116be0c489a68957069c255411d880e1fdc29f813b01a2047207ec0f501fa03ec48945ad829e269a089c14f079a0eac08989a68b4f053c0c2457781a214fa2a7c0db07ba0af2272c44f0ac9138e0818918879b06a40c0432b89c6221213dc03b047a099213cc423136109de209809586c61f7a041c62d058a18ba01fc54f1076020c13d87c9007d01962808787078e0cda024c3830d8900fe13d85bb011a02543eb806d0a9e1e243e2882b001e012401f801b08d2277403240958fae09ec2dd854f03fe02540468789044221b20b8c04900c9025602780210129054612981f6810709ec2dd854f02a2020c41d415187ca0f9c0a885a70a9e0f4414982f102a205c413b83e70b5d09de1e9842b079a0f9c40e857682e3196c0a8c3d105260bc413d85bb018202cc2a783e504ee09e427281510cee0cac0b88a0a8657035c34b41718a52110428f82df07ca10ac20083e9026a1f6c28c81910656190c0b886d10c6113962d683d105260bc416f854f07ca0f4c215882d0d2e282c272881f0c6120b636283830b56155a3ebc27b0b76020c2a7883a8e8f035c06a86d68cef035c33b4695878e054a13dc5bb009e09ec346c06b012109ee2dd854f0852107c1e8869504f620ec429808506321a3411382948d1b0f8c3eb868d0542194a34ac54f0ff21a5441687470602153c436482d8a9e1ffc414c3e501c11d1e1f283e701ae1d1234ac42909f90f161c283c48cef0f941f186948bf71d1c15585fa8cb70f8c1f386768c0b0a7415286048b770f9c29b45ad87c615922a7c5ad0a9e0d6c1b183650b76196c41681fb07a220a414a482d87c6014c307465b86b60d8c1b285bb07c61a641e881fb09a916ee1f1865a8a9f16b41f283e30a9e0a8434a454f87ca0f8c34a85ad07ca0a742dd865507ca07ec2a745bb87ca19541e885bb052920a61f3806b0a6d16ee21483e5083e08a44ff83190b7516b61f283e70b4e0f8c1f383630b59207606b881e8fef101c4ca43c581b21b1213fc3c504fd1fce1d3882c8fbf035c362477b88920e9c07bc391076103c6078877b111103c607b80f101da247a07bc91501ee24aa00cc12900311f3e1f483850fbd1f2e13784d580d60a520eec1cf046a13540ee438b864a0e2a1cbc397046d17162e280d90ae11d8e0e8825903e91b2607080db04af0e6412b464b8c961a3c05b85e28d8b1b141dd87ce8d8b20741f946c394061a8a2f3c44f0d920d741b186c50d86179606d875886970d2c2f3829d0bc90d2e15582a50d990d1e1a5834712a5005e11d80168ea709640e881f28067012c051809c805300cc014474b832220a20c1c32503051bd616587e48b870b341a043078a52110429383fb01720c1c0dac04703690bee203814905f513ae1d284ea83070e3c0c143a38722)))) (q (q (ReplayFast.packedGroup 6 0xc0c121801706de0bac26b40eb84da0a74165840707ee1f4c28f8527035e13b427a83fb02f61ef415b830304860dbc066c25103b9027614e804f07de0ad40c6809d019205d448682ff12b5027621282df0516034414e82cb085e01ac3f889a103f602741fb832d0a5202cc17f8441012606c40ae80eb126502761ae82bd0d21006602782b50862006427c809d0d1e0a7433c409d809e10c427c80830506065c021829d05fa0274171866c813b065c3cb81350a8a110407c83f880870ad42ae40198106052420382b50506042c00c809d0d1e065c1f483a108d213642f982e706b20c54051851f0a520ac40d78341065e11040bd80cd06d60fe4094804313ed027614182b5010600641fa85668033052433d8685032e0e8423484d905ca0c5405a80b90a3e14a402580188017020c0a48283041e093c1bc8051001607bc0cb83a108d21364172831507ea02d405c851f0a52006604e81af0882276c0bd801907f107be32e868504da0cc434b836704da0fdc3c7851f01a213b43de81d3040a07bc190869f0fc61a6a198c36108ca118a005c00b03ad0ba606b867c83af0a0c2ad400b86f20154028820f05060ad4218804f09f213dc0418149080e09b424b83f70f1e1f4c28f80d1035e13b427a87bd03a60cc425481d503ae002c2b08183064208120c1c1830d260afc14c819105be05ec1b782b683070ea40c1400b87ee147c08583eb0fc61464066800b05d112a632a81ef040a196419087e30cad125e217836710820d7432b43f585c611a21bcc431009e13e42ac432d87ee149c1fd8425098e1d2c182424f8862013c27c82b50cde0ad4218804f09f2194c107828309ee020c0a484070cf609b41b383f70fa6147c27687bd0f1e074c06883310d0e07bc102868b06421f8c344420f8862013c27c82b5041e194c150866e841f10c402784f9053a0a9c32740838862013c27c818b09520a0c316826d056a18bc24b8083041e074c2a5827d09e20f5c21b852707ea0fdc26c898507d60cb425e420f880a062c217824f0c520de43188383041d0de637683790c6618d41bf87fa849f10c4217824e897b18e4319877b0c6112a60c5862a892f10c40c582b5009e13e4315829d0c5d0ad615a84310896159a15ac46d056a10c4212831901660c3c16f844f0da213244c487970ac911ee0d58720836706cc50a8a0a88df184c33c446d8316154204bc06b012d11ae0fe87a6856b06342a9407b856a096c03d425d84ba117a1b6c36d020d0a0e139843105050c5623786fc85df0bbc18a43a18742136221ec43d0d1511a60cb8514869f0fb41a74007808a001a03fc04500fd118e1658800871b0d8c40e405b814a016a093c395024d0de61c684a8865f101c3754231872a0492107c405065d081e055849684070e041bc41a5881a1bba093c18d024d06260c481a4822b08c408a820f040e080c45142318462118c10d82131151118e4b38221114108c6118896888c31e144a8437388aa0dca21ec5df016e191a13fc2cd03b60a7413f443b84d60f6c418827c84cf0bcc169826688430e9c226441583f6203a1e8c39b09810e8e1f2877c810308a4040829681f70f9c07d43a1942a1b42118c23112e50d3e18f839f069d07be1c681ee872f0bcc3e842fd87d20524501835908c612c417e843c866b1a5419a42f9832e1f5426c85150a520be422086d086b314f426c432b859a204a0e2c3af0389097e153825f05ca201a0f0c1e1072d0c061ac83eb09650ae61d2844c847f08ec11f847a84d3115413442af8c96032448642a3874a0aea14fc0d7029212ca144c39308aa264207dc4550a1d03be1c1837d0e6d03b60778937124a03b445b40ef81de224c07d891684d3102c28542658b6209361328483049a09961f485b882f3251c49e8179120509361f583a70cfd08d630285fa838f108421781c68463045410b88aa840b0e6411841f5871e0a220f9c3dd02c901d604c88b8800f094c0528075040e001a0f7c323046107b603a826483a310b41db417f83a207d200bc1cf002d04c609889e6827b17f42668826822b0454452820b12d5045610082051161009e201802682270a7c2f782a3055a0a9c2fb40fd870a0e0c365408d854a0aac3a240898e2a0a74388405b807a27ca020c6a90d560a74356403f8ba6014c30d4027880a101c381401b807608f4128813c8023050c008801b004e044c3b9808900221de4013c02700360f8c0a1804102ea02343d4803f0fe9010641b817f004f006c1f3849100b6021c3f4401b8286006c1f3805b0081006e00d802701fa01f40bf883681fb02cc00d83e7012f01740494027816600440a1811301fa025a00dc01b083e0f441ca816103e60a5200dc027003603f60a1801100d6044a00dc027028601f402080850f56009c0a1807d0082021400d404187c605d4020407f84a60c041038268804f00441f3810b00fe1dbc3b4802700ba1db203fc07f0922042c07e803f01321eba07ec7a10f82009c3d6407f87a605a2020c1ed003700fc41b401183de00440a180fd022a010411a801b08d22774126879900fe1e2c01f87a080ff0f8c157807f097a1e341328790849b03f411a824c84cb0294033423583de0f8c0a1806d02ea03ec41d41ef905208d208ac3e507ce050c08582b904ca04540ff81ef04721e7401a846a84cb03f43ce81430572) (q (ReplayFast.packedGroup 6 0xf940b78457132e072a094c431021f016427c41058f8e0e4422b821e819701642bd4039807203161cc80c48073032c01c86dd07ba1d32065c16f007306b402f8099021e00fc03a88dd11c2239406581290072050425789eb0886041207ac16f0399024e3e384ab075a1b6c02e81d3013205540f6827b01ea0304035809282ab1f1c25583ad0db6074c04c816f03da09ec07ac0f507d60fc428f84ed050103d607a81550e9d07b61f487070a3e13b40f6408f80d6023a0aac53502aa0fc2172c2e50c4901fe290807f0a3e100c32d83408503178c14086788307198c0c187d90cf10cae2028684856b0b0c2254215853a0852151c6bf07021cda0f6c1ed05461af43de86bf06fe1b5213ec41304fa1af2152c2b50e460a942fa421184220a8435e42eb85421ef216bc2d70dee0baa09ac1350fa508d6074801d01e104d609a8234864b0fdc3e985270d8208441fd8305016e0cac2eb430787221f32181c40910790b1e248870e85471af41c383810f7a1cda146c2a30d0d088e20384030e1507b626183f1051a1edc29081ec81fb03f4111427f816e187a112c61b058e1872111c73f070e1b92110c3870cc9087e1d583b4843b14b42cf8568820715c40818580843308d43074217880209fa10ac2a50c1106560ca858e841725ec105894082e30a840b88216842707a41098215044a086410f88a28437102c192876a8427085410e821b042622ca10ec8a7044225b210bc7db05690856111821d042a085c45a421d916208744bf422392de25ac11188a484170dc44c042098412082a100c46104021e7c44e420b913e2574105895284031dfc1008898855b2554497834912c505c62ec82ad02e10bfe2c8855a83db07b432f41dd83ba19c217ec3eb07d2083a0f6c37f03d90bce1ca84b685d70dfc35142e784e21672172c37f0c310b5e37b86a482130c84235407d853a01f2022c1090089006e01d801a826704cc1b642d3883a1064092429f86c60a7a14dc4070a7d0336066829a859b190c2ed80b70d0d0b0622a881a819b17c406682a70d990ade1ca80fa856b0a8415685fe85470b1433e428d8cea0b3c333428b85a612ea141c1e3103109fe2018751053a1d82107c74f053a1d7a046c08d041d09ee33c82cf0cd5098e33882cf0cc9094e4058816849f208c345421184221ac41bf86b684230e041c387188413082444e821112a1091633e82c90cc9060e0c183c104f9090e06a835884831b0414e86bc821b136429484410a3e06bc0cb8359021a0fe211fc37f045e0cfa107c603053a17e2102c3830b85075e1ae86908367101c0eb410986c60d9c0d9406380c604220fcc00b024907de213841f076d07be1ed828d06a507b603f866c83a3074418741e587d20b1417186ce83bb0b1c33e41d788061c220c6c1fb0f9502760c6809d0e2d073622c81cc82e305c432741b386ba1caa0cac195036608f411d88c68367252c12288c8832b232c4ab82411299064e1ca8840831b0b3c326418386860ef425f417f85e614ca03ec2cf03b601f41dd83bd0a0e0cca0bdc3a5090505c6163865082a30b64225413587d6283a083c4570a1103ae1c980ea814b0dfc507407f880a1d2203ec38304fd01c616b830e808b01143b283650e5d01161af835b0e5900de0d482a2800f001c010402b84a208f41318475005500c61ca87cc805f0b5c0fc4007800e03a407083210d9100b613982f4800f0264016800711fa05844ae401b8026144a003c02d005e001c06d810b03fe00c44ff88d71176006c47d403183fe236c45e89110037004c00d402f800e007406d810b01d20d14113802d005e094c018807f00d623fa018c1ff09d2139c4f2846702fe23ac01b88d0805f23e40b08952805b001c11381ff005e23b44bf897500e200b40b8402f81d207fc1a2802f0062123426f81508063001c034801d00da05c446c402f800e089c0ff897711d201c448382c1091a0ddc4b8825112e209ec467402d891a137c3a98978800f01f4083822703fe007403680e9068a001c4ba897904b200ba003c02d003a01b4248807d020e089c022800712a500b60748345003a01b403e8107044e07fc018802f12ea00b408580da805f07dc26e89a503da0b04484402d805e233c4b88907047a123c0164007814a094c00389cb009a242203ec07d092223d2083c47d003a022c48740f9819e04bc08340eb87ce1292066c2a1053a1ad204ec2cf0c9d020e250810080ab07941ed81208017002c272404383fa1f2a005c2b50aba002c2368a05086e14a44c3846d0292101c00582830862010c02a85550976077c04182c5059a1982041c1df1372157c1c1855680ab002c0218283056a13dc3f2855880a70f1c1a6400b831a002c2a9401987d60d741f94017832e06ca005c431009e13e42ac82b50aba006400581d700aa0144041809904da10940c8828b05be06540c9829d059605241fb878f0a3e149c18380d309da13d41fd87bd056e0c0c0e7825108b5002e141855b00aa014c14e82cb0032002c0ff80830292101c1368017140614fc3c784b109720d8c1ae84f313e20f5c1fd817b0f7a074c04e82df019a1774348843b09c1033621786ed0305027615b830306de08fc066401784da015414e82cb0032002c0ff80830292042c06b809d01d603e43fb81b10996133c0d784ed09ea0fec0bd87bd056e) (ReplayFast.packedGroup 6 0x65c0c0870481e30e1c19e40ed85a20bba071c0d10159030e1c982d4817b02e40da830881770f6c19d819c811707d40714087832e059a042c2d9015901ee0428087000e0264466889f127a25644818035025e03cc03d80bb11ea258c054804d04b901ee03581ff000e0214308808b010e026449e812f113e233401a890312b211cc22780f3017602f40aa87b9051e15344af8961055601ea05dc09912b224f44668473000e00140428611007603441d583af0b760f344ae80db047a002c1d185a30aea0b0c1b7829a811702644ac88cd023a08f44ae4085800e07fc074834503f60264466889f127a25644a98903006a1d8c12c84dd13ca269403488f502c6251c055813080db03a4078403b80da00ec22781e100021d6434c87c7000e03a42e683ab073e03b2036c1e10002113c350803b8722078400087c7089e007604c85cd0b4a04dc2db83cd03f208bc081893e800f001c40c874d044e1e9c1c881e10002113c04c81f9003a15c4042870c800f001c30880bb013216ec239801d075601b406d8409026e112400583a300d600ec4cf808b0e7206e416e403b810e25744ac88cd127a240c47a8251007604bc3c940bb87221ff400e80c3044e1e041d883db07aa108c22480bb09c1030e1c887fd0762105c211844901761fc205ec3470559021e04c892c81031ec43d7843280af04fc06a84130a3e14a4222845300ae045a038c0990789015e4138157029a04fc22083ff0bfa12140808079014e015c16580bc80c7000c031815d000901860018432805700ac22a800f06e6008403882128057003c2aa4013885a0492007c311001e1154187842d0f9a0dcc22a8311002602b44d880c3100a00c404c870d0ae1004e1888013018600c406d40138622003e06080610366115403882f700da0514040810b03fe089c04c805d002601d446888d311aa2204128800e8027003400984b51165004e015897b12fa22bc0ca81e6801b0034009888280c30c44115801d133e021c04c88e712c2240c4ae8959119a01844a741b388aa07420cac25504b625e2007c00f03cd060e1ba8803141d05c604c87ce812f0b2404b416b81a20a6a0b3c09908ed040e08185cc82ab02643dc85cc8287114429d8489082e108c21280bb0b5a11ea09ac401080e1a9a094c0d70639046e035844d034e05ac0b3835109a9041e1588796820b0e6c08d80ac8087077c02140fd842a181a01fc0dd007d03d60e98336819b0a84153866e81931874162861e818b076417540ad8002023e047855e813f002c0c7408f811e155a04ec40d0e3a10244cd82f4812f100c11f407b815a01ea01fc0990b3200fc000809705721b1c04a4097807e000404b81a30572108432086c70366283c1ba83bf07d610dc41386e0812f12ac01f407f859e01fa01fc599007d01fe1c183408063050c018403f800200fc03f80fd0129023e1c1809480ff00fc04c87cf012a0e0c30c403f80021a5c0008621007e0264505851f08a60fa42008221141e091406a8284807f0264000803e80bf076c19c403f84c608843ed403984020652000c759000100ae01d802a8003000401f80390e82023a000c05f007200fc239874100020264141804304ce01fc41a859b0fa501fe1fb807f01920fbc127843d0fa605d43f5405f80720a0c01c804301320fdc29383fb007e11cc3a0800100be11cc333838106f607e430c405f86fe10f434582610cb100fe01f805f0072023e14180430a9100fe01c8283007d017e01c828300020fbc01f804300be05d4157405f80be002c1c8812480bf0004239809900720a0c01f805f04e20b9c021808f08021f6c19286c105c60a8a047c4010cee1f6c19286c106fe0e1c17186d480bf18ec3ed83b305c900fe02180ca807300e400582308073000401f809907de05d401c403f807e01ac1c8874d08920f744d083b101d210fa01fc81903a6023c33187c70132017c01f408f80020514183405f85fa090410b8a0e807f0fdc28f845309da060c13e83c9104e0b92000c0010506017c01f8107036e02640a1803880bf00fc08381bb036e025a01fc00105061d6401f808f00be05fc16e840907ca0e4408284ad0469023e01f808f00be1f1c10b86630132049c1208134811f027404c8127011d027601f86630132017c3d9887706f61f4a02fc16f020900fe3e3803e8073017c3868038807f12ac22c83910eb21c9201cc03f11cd000601c8001013a152201cc4ab004b00940a18001007203142a44039813e00e2062c0390196027e3ac8042807300043e3809907de084404e80390225027603581090e990096000809d0a9202740658024813b0094125809384e20502012c0c507de1f1c00081a3004a198c38f8113019a1ae40b7806b0292042428b8191038e0af2012c7c70002084404c802500730eb415287db02e20272012c45901ea0304218831880031d640008099004a03a43874001808600e40a18000811f017c4a0892311aa23bc088803e8003206404980010252023c0d187c70132027a094c1a7020b03a40f9874c811f000402e8039004203a404781bb02d5000604981a3007205bc0118001037a070c0b787c70132141416e817f013f1444331813505ca0b5c12186e880731d6401c812902aa04140d3809f021d05560218038828309bc0358838825305bc01c8105025214cc0d384090722))) (q (ReplayFast.packedGroup 6 0x172a01cc09907ee04541dc8a0b007200b40028053135a01540688057054e1b7c39d8809009a03c202bc039022a0fac04c8a0b0b96026401c802d00a6015406889ad000a04541dc8a0b013609c438d8811009a03c435d4053805a001404c83f7022a0fac5058053054e015c01e86e700e21d9a02bc65500e21aea029c75d00e21b7a020c5c1054e165a01ec41504e20bd2016c09907ee04541f58a0b07de1ca407e820f00d607ec03b802d0fe100e604c83f7022a0fac01c80410cde0a842aa803d0b79010604c83f7022a0fac14e82a70aaa16a401ec3a7057e0a640fd835703de058c14a4039801202641fb800501be01040028009022a037c01c83eb077e00f436b875b057e064409e403d8892102403886d9057e06a40c7803c8073002404c83f70072001406f80410e2a01c43554041854e15540ef80ac8073002404c83f7022a0fac1f7808900e201040c98038809b26bc29080628097060c1dc83c3096500de02580710599009e139853080331a1400c801d889e1a0a00cc6510032009c04c801d0b7602b42ce818701a216642da821d00d1009e00e80990cfa0ae42cc8071019204a436a401d8aaa003e178800e8033006401b8555009a007437f86f3004a014c24c870107d613ac04c8027014a1c0a00ec04d080e007412680250e6a05ec04c875706fe022a00ec0e3140610dc294801d04ca045200eca03086e14a4026814901320fcc3c783eb05560a7400e86010e8606343aa404d830e026407780f2806f00640548099072600dc37f88410e020fac06b8074806f05241c9867d1082035c180867e8033020c05182390156026401b81a9057e006406b804d078a0c7436a40198da61c4c3aa87570dc60fac1c0801900ae283a055c0a3015316ec32840a38106016404ec0dd0159022e1228a0e8107062c09c407587e6147c2298a030c5901b60c880e50df1018e08b815280b30094004403d81d602b201dc0b709fd00e603886230b32191200fc32901b9004e0b7811a801b002c15b4005800a000c0704005800600ec006826f07ce00140358013007201dc00f4013801609bc009819e807300e400181ea80730e6c0fc401f864e0b4c1f0400580b2002c00984f8800700ec001876b003e00140358108800b001401e859902e9007e002826f0372078c286801d051611e441c400580f600ec001876b04de14c400586dd000a0b6c1cc801f024a209419d8038800b00ec001876b0732002c00280bb02490016001803b04de14c436e80588007106c25d826f000600140af8293013a2752002c021000900f61fe80fb04f2043a01dc3d900160adc031803b089e00241388599028200f2031c00b073626b425b403d829e00340ba81ab01510036005838f024a00341ee8473011500ee00582f2801b102c3b58323071e002c25b4009803a0264239803b047226b4031806d02160084063805d010614dc46d8075110623ac46c88e3007a10f4051800d06e200241d388f0801307f407488df11d209640978008810700ec4d6805d00c6031c00e80210d1901b60318391003a008406d81450f6601b200dc0990035018e2cc83fd034e00ec4d680990722007406d82bd07ba13bc00dc113003500ee01d839108920ec41d389b1017d00ee22489b1043a11cc1e6800b07220494068844908120e8c00e8583026e0ec41d381fd01560b740058123027600842cc80990f96031c0ba8059121e020c104806311cd0076223809908e600ec0c881a7072216ec00e800101a2014c067821d0016048c09d801b01ce06e4027855303621e9426540e781ce0dfc28d405386421fca00ec0f7079a16042e685a5003a0dfc0b5403b807611cc04c8447057e0aec1c885bb073a033c10e800b024a03a400386f901a208a41ef83dd03e2006c26d80e706fe171c02985cc81cf14ac2d240cf888e02fe2398137079a1e1c05580f7017e05ac00e40bf81ee1e1c04c800101a2283c1f58100815703dc1e680990afa16042bf857507d60292054c09902f215e44ac403b8b32036c01d405387d60fcc28f852508a60e24029815281370f940fd8611064201ec0ac815d02c2069414b82bf05e901a62018182809b104c362404b8ba609fc30b4035940618ba00dc95f1212250400d88ff02c2057c49a89650552033c055803511de012c05f809b040e0da41058493086a127c1d5834501cd00d64af801b08f223fa00dc9411212257c034804d090e275c00d88ef006a057424d8964806b2424034848708ce27ac054804d12f623544a08935025e0b1c06d8491021622d407c8035091608b422f401b921201a4243846712f6235400d897e822f0efc08ac09907e5040e4ca829b0276034408f405580aa000207dc173028503de17387d68107020c50140f381c61b12076c1210001025e11c80ac80f30b641e84025804a03cc22a80ec80c701e42ea4025805603dc2d582df072202643da82f102060084012800b00c603ec0f4880d0aca07f43cd81150b2d009623985ab0f6a0bc4081802505fe1b6c2f280db000217242e885a50b9a025c2c640258b320092081c47307221ff4003882f0755009606d80250ac903de1ce80f681e703cc1c883e508aa00ac18583b707621c740df81c502320512080c5b30b4215f4164829a81e71ed407940f788aa03da079c5ab0002159204bc39f07da0dfc04b89c50322) (q (ReplayFast.packedGroup 6 0x280a00dc2df050e005a008c01f0046004c28f802101a2114c00d802b14060044378402b81320122011c023004100462d3801080470264009851f0a020344015801108a6006c50181530c52051c0c24021803602b200fc0050021006e009851f0132035c03281d304910066009852908820fe42918086802301c419487bf0022068c009851f08a6280c30a401180320084009851f0046101c102801b0022063c16d807f00e2007a011c01100e21852010c071002218540388009003f0e343134019802200640c7801f05b20084194805504a5008600f8011031e004c28e89890a3e008c06c8021005a04d41a081af002e18540a486170c4e041c0be402d881a016a011c0130a3e114c28080990669007e009851f08a6140404c80ad01a2006c1c183348037026405680d10026147c229850100220cd41c286c280330ca400880230025004613b83290022006c038801f0032013400b4019806e004c29484410a4e0fec04c8177079a006427f808b054e15540ef802c80331abc00c85ea803f006c04440198556134c3bb873d016e00ec023812b003202c4170803c80370f3400880cb003602640088329003e012c1c2861b0796174a00fc09900960102008c011003e01c430d401f829e00bc00f80ad0087086c021402f8026147c229850101320ca401780ad0d8e034419a402f803616ac00b84050026147c1948071019201da00dc3290099004600880ad01a202641e280490c31004600d82d90652004200dc09904ea01c404487d700fa186414e80130a52110429383fb0a3e13b404c827500120ca430b8627017a1f6c40580c3002e031422e87bd00360792015c38300bd004627e800b810600ac185830d010203042d580ad01ba002c017839503560042015c02b01070074040808305be1f4400b808d0d2e0b8c343408d80e2022417186268107020c009852707f602cc0468071011d02363eb80130a52110429383fb0a3e114c3108687011a1214359863d03461bea047c7d70c36187c046c29d06090226038861e8107024c040c00f00121d040634061879a063c03f40118022018203fc0110605019e00882c080b700441444055802209a2017c0111035008e28f8453007d00760058022802f0074008805b0026147c01780090d0a100400b82f704ca19f4336817100fe187433082d905820a7c316402f802e015400980990a3e019c05680d108a614043d28153009e0f1c07a802e80cf16ac00b405580aa005a02dc025002d0156012867c802f113c02d863f0cf61a0c00b80550c5a053c03381850c39019e038867c80ab11cc00b80130a3e01541c8862d0b4e016436d806706821a041c0861c80cf1f5c123859c80ab005c31683cd00aa104c03340558db6004c28f83410cfa0df43404017802e034402a4079886e14a40094017802e015650184370a52004c34140178d06025c05682e9065201540f0875901321f5c004855500261a14153825f0a52065c00b82f9021a17cc220867f036202d405c839f025a0bb42404075802201e202dc08103460ff4341800f0d0a0fa404c805b00e902060d183fd0d06003c34283e9013201d4039c0d1024d01be068805480cf025433e405b81aa187200dc2510476073c119401183ee00441e9805b00de05940e0806700d6020c21483cf083e0f8c1f385ed06aa0a3c189801a80df00440db808c80cf016c00883d3011205a202dc0e5002206b409d83e3011a06dc0e0816f02c2026442487f90f8a029c03785e100ce004c4f08525093a072402d80fe80df10a4215841f084e01cc037878909220202046c09910750046008814481170234038834a81070f941e783e70022026425180e101061ffc41087a3001204441d5856f0ae615b41cf887e811306dc0b6408380220f941f1809901c217143ff400980121f5c04180d700f5020e0048329030e004c28f84530fae0d041be825301ae16fc0a98635028e06a424a400980b2061c009851d0a3e002401087d70ce21a4c348868708060c7c1f586f506821dd440583970cfa09b417d80830c61002604480210011022641f80ad0326037203dc41100ad012e11283c503b900860a882b5015a0344010802502f60264363804a8043003c01282f3079a027a007c059001d006627d8304801f0ae4007818902fe10d401081ff0032101400985990a3e114c01f82c500ef094c1a0403f8e8e00d2007c00f0041008e09180e1020a0492010c555007e07f4010816f0046155401f81fd041900860108208807f21041c983a70f8600fa034c63507021852013c02507de002401385a7000a0172013c0690b4e001431b85a7044600943eb85990732009c00486a080bb1f5c28880130002147c06884530682280c31a837f0c51009e32481970016040a003c059000e009402e82f5081a009a02ec44f01d2166402c80070b4e06ac37c400780b20f7412b83df0b32009417a8005062e07a4063805d089e01ec003817502b60242034c66906fe1a72031c39f010d015e04c804a80a71014253404d81860272020c0130a3e02641a087db065500f60d080a108fd004e00985ab0026009404740398862269a016c0050139004e04c83f7022a0fac01c802d0572108400486890556004c08a83eb077e02641fb83ef043218343058005040617a2016c09907ee282c020802d013204541f58a0b007a) (ReplayFast.packedGroup 5 0x44f0aca0004239801d0006004400280070012035400681d700150036008877500f2055a005c00901aa001406e80970026147c2298157001601ac48588f300522302004c00500221882003c0050022188400280dd015a077c009851f08a60fbc00180450022000406a86b3104e24840a386310ee2010c0ba400588e60002001c38b000300240038001064203b400180da8003000413880068003005c009851d1312003c002800100360054009851f08a61484006838100a6035401a40018b320002003c0010026147c22987d700321acc06a807b0b32004c28f87d70346001a00cc00900021664009851d131214941c4851f08a61f5c00280990c4a100c00a80071406052406887590c4e188c1f4831f08720e7c3f1834d05be09ac0f88290802b068c000400780d20d02000c005001200640008015135a00042a880090722001400c8001002a007c009851f08a6280c068823703a607842aa8a05000e13b4010846f0cf20bac3e880168043003c00280090032000400a80130a3e114c50180d103c21554066801f0e9a0f7418d875901a6042c29283890a3a02641f783e905f60084323864508e201b41a740218026147c2298a05074211a418a80870fda0acc01980af0265007e009851f08a601a43598a030c4a03443ac86170c4e018c31140158026147c229802705ae007c02e40018032003c00480050b4e000400a82e507020e1c33340158b4e104c00985290882149c1fd851d1312147c2768453013216ec0618555002e0a84175853903a600540ea880d00a2006c1c088270c8e1a7c345814b017a17f412f81990336116a00dc6250c4e187c40a8622800300242d38019000226b430d83810ce900060a780090b4e103c00c80130a3e114c00086bd01a2055c027876b007202ea00cc0050012006c00c80db0001006600280190186010200cc0190011006e009851f0b4e009c2888341003326b43eb400f804a0022006c6250d6618d2004c0110012001434b809904a61f6c02682450b560a32004c0050012004434b4009801200443494009801200c41ca8009001a0044318845500220064321400d8012115403380750586021406884d100ad002600886870132282c29080110012134400686310316053c0618543002d00362688a0b0a3a2624008800d0c86065c3cb87e100350036039881e8013026400887db0c82030c146400580b2002420480050b5602b400680dc800b01641e6800f0026147c2298009000a00fa007c009000a004c2908021002e014c02c8009001e1b1c16d806080430164026401f80de)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14920 : (runProg 6 (evenMask 217) (s14920,get4 s14920 0) p14920).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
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
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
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
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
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
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h14 h28 h30 h64 h69 h78 h84 h90 h91 h104 h107 h108 h116 h120
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u69 (R u65 Z20 65) 69)
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u71 (R u69 Z318 69) 71)
  have u79 := (R u71 (R u69 Z324 69) 71)
  have u87 := (R u71 (R u69 Z325 69) 71)
  have u103 := (R u71 (R u69 Z326 69) 71)
  have u27 := (R u91 Z1341 91)
  have u43 := (R u107 Z2189 107)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u121 (R u107 (R u91 Z3060 91) 107) 121)
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R u69 (R Z3898 u14 14) 69) u78 78)
  have u20 := (R (R (R u69 (R Z4052 u14 14) 69) u78 78) u84 84)
  have u26 := (R (R (R u69 (R Z4060 u14 14) 69) u78 78) u90 90)
  have u70 := (R u71 (R u69 (R u65 Z221 65) 69) 71)
  have u77 := (R u71 (R u69 (R u65 Z231 65) 69) 71)
  have u85 := (R u71 (R u69 (R u65 Z232 65) 69) 71)
  have u101 := (R u71 (R u69 (R u65 Z233 65) 69) 71)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s14920 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z6404 u85 85),(R u1 Z5 1),(R u1 Z5 1)⟩,Z1819,(R u62 (R u57 Z3125 57) 62),Z4877⟩,⟨⟨Z577,(R (R Z6729 u70 70) u116 116),Z577,Z577⟩,(R Z2162 u58 58),Z3390,(R (R Z5032 u14 14) u78 78)⟩,⟨⟨(R (R u20 Z996 20) u28 28),(R (R Z7326 u77 77) u101 101),(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,Z2472,Z3776,Z5561⟩,⟨⟨(R Z1495 u85 85),(R (R Z7851 u108 108) u116 116),(R Z1495 u85 85),(R Z1495 u85 85)⟩,(R u62 Z2781 62),(R u69 Z4416 69),(R Z6012 u104 104)⟩⟩,⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u84 84),(R (R Z6486 u85 85) u116 116),(R (R (R (R Z190 u66 66) u67 67) u72 72) u84 84),(R (R (R (R Z190 u66 66) u67 67) u72 72) u84 84)⟩,Z1836,(R u126 Z3201 126),(R (R Z4931 u14 14) u78 78)⟩,⟨⟨(R Z625 u5 5),Z6856,(R Z625 u5 5),(R Z625 u5 5)⟩,Z2256,Z3512,(R (R Z5056 u14 14) u78 78)⟩,⟨⟨(R (R Z1125 u70 70) u85 85),(R (R Z7529 u28 28) u116 116),(R (R Z1125 u70 70) u85 85),(R (R Z1125 u70 70) u85 85)⟩,(R u121 Z2535 121),Z3860,Z5670⟩,⟨(R Z1579 u27 27),Z2839,(R u69 Z4536 69),(R (R Z6086 u70 70) u108 108)⟩⟩,⟨⟨⟨(R u7 Z341 7),(R Z6580 u101 101),(R u7 Z341 7),(R u7 Z341 7)⟩,Z1931,(R Z3258 u123 123),(R (R Z4984 u14 14) u78 78)⟩,⟨⟨Z803,(R (R Z6957 u70 70) u116 116),Z803,Z803⟩,(R (R Z2347 u77 77) u101 101),Z3593,Z5261⟩,⟨⟨(R Z1206 u56 56),(R (R (R Z7683 u85 85) u108 108) u116 116),(R Z1206 u56 56),(R Z1206 u56 56)⟩,Z2611,Z3882,Z5749⟩,⟨Z1649,(R u57 Z2943 57),(R u69 Z4672 69),(R Z6218 u108 108)⟩⟩,⟨⟨⟨(R (R Z514 u3 3) u27 27),(R (R Z6656 u101 101) u104 104),(R (R Z514 u3 3) u27 27),(R (R Z514 u3 3) u27 27)⟩,Z2041,Z3328,(R (R Z5004 u14 14) u78 78)⟩,⟨⟨(R (R (R (R Z914 u66 66) u81 81) u84 84) u90 90),(R (R Z7114 u85 85) u108 108),(R (R (R (R Z914 u66 66) u81 81) u84 84) u90 90),(R (R (R (R Z914 u66 66) u81 81) u84 84) u90 90)⟩,Z2403,Z3663,Z5298⟩,⟨⟨(R u91 Z1375 91),(R (R Z7766 u28 28) u116 116),(R u91 Z1375 91),(R u91 Z1375 91)⟩,Z2680,(R (R u69 (R Z4104 u14 14) 69) u78 78),Z5849⟩,⟨Z1750,(R (R u121 Z2964 121) u123 123),(R (R Z4749 u14 14) u78 78),(R (R Z6288 u77 77) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z6432 u104 104),(R u1 Z17 1),(R u1 Z17 1)⟩,Z1824,(R u126 (R u121 Z3151 121) 126),Z4888⟩,⟨⟨Z584,(R Z6804 u116 116),Z584,Z584⟩,Z2187,Z3425,(R (R Z5037 u14 14) u78 78)⟩,⟨⟨(R Z1049 u5 5),(R (R (R Z7393 u77 77) u108 108) u116 116),(R Z1049 u5 5),(R Z1049 u5 5)⟩,(R Z2480 u64 64),Z3789,Z5573⟩,⟨(R u126 Z1530 126),(R Z2795 u56 56),(R u69 Z4432 69),(R Z6022 u116 116)⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u14 14),Z6524,(R (R Z269 u5 5) u14 14),(R (R Z269 u5 5) u14 14)⟩,(R (R (R Z1869 u104 104) u108 108) u116 116),(R u126 Z3205 126),(R (R Z4968 u14 14) u78 78)⟩,⟨⟨(R u7 Z716 7),(R Z6864 u104 104),(R u7 Z716 7),(R u7 Z716 7)⟩,Z2260,Z3522,Z5237⟩,⟨⟨(R u7 Z1132 7),(R Z7578 u28 28),(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2560,Z3864,Z5692⟩,⟨(R u91 Z1592 91),Z2862,(R u69 Z4572 69),Z6110⟩⟩,⟨⟨⟨(R u1 Z389 1),(R Z6594 u116 116),(R u1 Z389 1),(R u1 Z389 1)⟩,(R (R (R Z1972 u70 70) u101 101) u104 104),(R u126 (R u120 Z3292 120) 126),(R (R Z4989 u14 14) u78 78)⟩,⟨⟨(R (R Z810 u72 72) u78 78),(R (R (R Z6995 u28 28) u70 70) u101 101),(R (R Z810 u72 72) u78 78),(R (R Z810 u72 72) u78 78)⟩,(R u62 Z2356 62),Z3614,Z5266⟩,⟨⟨(R u57 (R u26 Z1242 26) 57),(R Z7741 u28 28),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,Z2623,(R u69 Z4004 69),Z5770⟩,⟨Z1655,(R u57 Z2947 57),(R u69 Z4704 69),(R Z6236 u77 77)⟩⟩,⟨⟨⟨(R (R (R Z519 u3 3) u27 27) u43 43),(R Z6672 u101 101),(R (R (R Z519 u3 3) u27 27) u43 43),(R (R (R Z519 u3 3) u27 27) u43 43)⟩,(R Z2055 u56 56),Z3351,(R (R Z5010 u14 14) u78 78)⟩,⟨⟨(R (R (R (R Z966 u67 67) u81 81) u84 84) u87 87),(R Z7156 u116 116),(R (R (R (R Z966 u67 67) u81 81) u84 84) u87 87),(R (R (R (R Z966 u67 67) u81 81) u84 84) u87 87)⟩,(R Z2423 u43 43),Z3691,Z5309⟩,⟨⟨(R (R u91 Z1391 91) u123 123),(R Z7799 u108 108),(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,Z2719,(R u69 Z4212 69),(R Z5954 u70 70)⟩,⟨(R (R Z1760 u66 66) u97 97),(R u57 Z3019 57),Z4779,(R Z6310 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z6448,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1828,(R u62 Z3181 62),Z4899⟩,⟨⟨(R Z594 u108 108),(R Z6816 u116 116),(R Z594 u108 108),(R Z594 u108 108)⟩,(R (R (R u107 Z2236 107) u108 108) u123 123),Z3443,(R (R Z5042 u14 14) u78 78)⟩,⟨⟨Z1082,(R (R Z7477 u101 101) u116 116),Z1082,Z1082⟩,(R (R Z2502 u104 104) u108 108),Z3817,Z5611⟩,⟨Z1553,(R u126 (R u120 Z2809 120) 126),(R u69 Z4488 69),(R Z6042 u70 70)⟩⟩,⟨⟨⟨(R u7 Z316 7),(R (R Z6548 u28 28) u101 101),(R u7 Z316 7),(R u7 Z316 7)⟩,Z1888,(R u126 Z3209 126),(R (R Z4973 u14 14) u78 78)⟩,⟨⟨(R u7 Z725 7),(R (R Z6874 u104 104) u108 108),(R u7 Z725 7),(R u7 Z725 7)⟩,Z2299,Z3563,Z5247⟩,⟨⟨(R u7 Z1143 7),(R Z7599 u101 101),(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2579,Z3874,Z5707⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R u120 (R (R Z2925 u104 104) u116 116) 120),(R u69 Z4624 69),(R Z6164 u116 116)⟩⟩,⟨⟨⟨(R u26 Z450 26),(R Z6614 u108 108),(R u26 Z450 26),(R u26 Z450 26)⟩,(R u7 Z1981 7),(R u126 Z3302 126),(R (R Z4994 u14 14) u78 78)⟩,⟨⟨Z864,(R (R (R Z7025 u70 70) u101 101) u116 116),Z864,Z864⟩,(R u126 Z2377 126),Z3619,Z5275⟩,⟨⟨(R u26 Z1296 26),(R (R Z7749 u28 28) u104 104),(R u26 Z1296 26),(R u26 Z1296 26)⟩,Z2658,(R (R u69 (R Z4068 u14 14) 69) u78 78),Z5785⟩,⟨(R u1 Z1672 1),(R u121 Z2952 121),(R u69 Z4732 69),(R Z6252 u77 77)⟩⟩,⟨⟨⟨Z550,(R Z6688 u104 104),Z550,Z550⟩,(R u121 Z2115 121),Z3373,(R (R Z5015 u14 14) u78 78)⟩,⟨⟨(R u20 Z976 20),(R Z7172 u116 116),(R u20 Z976 20),(R u20 Z976 20)⟩,(R u107 Z2433 107),Z3715,Z5532⟩,⟨⟨(R u91 Z1427 91),(R (R Z7821 u101 101) u116 116),(R u91 Z1427 91),(R u91 Z1427 91)⟩,Z2735,(R u69 Z4248 69),(R Z5968 u77 77)⟩,⟨Z1765,(R (R Z3092 u58 58) u64 64),Z4842,(R Z6328 u101 101)⟩⟩⟩,⟨⟨⟨⟨(R u20 Z161 20),(R (R Z6472 u85 85) u101 101),(R u20 Z161 20),(R u20 Z161 20)⟩,Z1832,(R u126 Z3197 126),(R (R Z4926 u14 14) u78 78)⟩,⟨⟨Z618,(R Z6840 u28 28),Z618,Z618⟩,(R (R u107 Z2241 107) u123 123),Z3469,(R (R Z5049 u14 14) u78 78)⟩,⟨⟨Z1113,(R (R Z7502 u28 28) u85 85),Z1113,Z1113⟩,(R (R Z2506 u104 104) u108 108),Z3835,Z5659⟩,⟨Z1562,(R u126 Z2816 126),(R u69 Z4516 69),(R (R Z6062 u28 28) u70 70)⟩⟩,⟨⟨⟨(R u7 Z337 7),(R Z6560 u28 28),(R u7 Z337 7),(R u7 Z337 7)⟩,Z1924,(R Z3232 u64 64),(R (R Z4978 u14 14) u78 78)⟩,⟨⟨Z778,(R (R Z6899 u70 70) u116 116),Z778,Z778⟩,Z2320,Z3569,Z5256⟩,⟨⟨(R u7 Z1149 7),(R (R Z7637 u85 85) u101 101),(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R Z2586 u58 58),Z3878,Z5734⟩,⟨Z1638,(R u57 Z2938 57),(R u69 Z4648 69),(R Z6188 u85 85)⟩⟩,⟨⟨⟨(R (R (R (R Z487 u66 66) u73 73) u78 78) u90 90),Z6644,(R (R (R (R Z487 u66 66) u73 73) u78 78) u90 90),(R (R (R (R Z487 u66 66) u73 73) u78 78) u90 90)⟩,(R u7 Z1990 7),(R u126 Z3306 126),(R (R Z4998 u14 14) u78 78)⟩,⟨⟨(R u26 Z882 26),(R (R Z7066 u77 77) u116 116),(R u26 Z882 26),(R u26 Z882 26)⟩,(R u126 Z2388 126),Z3642,Z5293⟩,⟨⟨(R u91 Z1369 91),(R (R (R Z7757 u28 28) u101 101) u116 116),(R u91 Z1369 91),(R u91 Z1369 91)⟩,Z2668,(R (R u69 (R Z4084 u14 14) 69) u78 78),Z5834⟩,⟨Z1726,(R u121 Z2960 121),(R (R Z4741 u14 14) u78 78),(R (R Z6272 u77 77) u101 101)⟩⟩,⟨⟨⟨Z557,(R Z6700 u108 108),Z557,Z557⟩,Z2149,Z3384,(R (R Z5020 u14 14) u78 78)⟩,⟨⟨(R u20 Z983 20),(R Z7276 u116 116),(R u20 Z983 20),(R u20 Z983 20)⟩,Z2458,Z3756,Z5544⟩,⟨⟨Z1461,(R (R (R Z7835 u101 101) u104 104) u116 116),Z1461,Z1461⟩,(R (R Z2770 u85 85) u101 101),(R u69 Z4392 69),(R Z5990 u28 28)⟩,⟨(R (R Z1791 u3 3) u43 43),(R (R (R Z3118 u108 108) u116 116) u123 123),Z4862,(R Z6342 u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z6416,(R u1 Z7 1),(R u1 Z7 1)⟩,Z1820,(R u62 (R u57 Z3129 57) 62),Z4883⟩,⟨⟨Z578,(R Z6746 u116 116),Z578,Z578⟩,(R Z2183 u108 108),Z3415,(R (R Z5034 u14 14) u78 78)⟩,⟨⟨Z1032,(R (R (R Z7360 u28 28) u77 77) u116 116),Z1032,Z1032⟩,(R Z2475 u64 64),Z3778,Z5562⟩,⟨(R (R Z1497 u77 77) u85 85),(R u62 Z2789 62),(R u69 Z4420 69),(R Z6014 u108 108)⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u67 67) u84 84),(R (R Z6488 u85 85) u116 116),(R (R (R Z191 u66 66) u67 67) u84 84),(R (R (R Z191 u66 66) u67 67) u84 84)⟩,Z1837,(R u126 Z3202 126),(R (R Z4932 u14 14) u78 78)⟩,⟨⟨(R u7 Z707 7),(R Z6858 u104 104),(R u7 Z707 7),(R u7 Z707 7)⟩,Z2257,Z3515,Z5224⟩,⟨⟨(R (R Z1126 u70 70) u85 85),(R (R Z7562 u108 108) u116 116),(R (R Z1126 u70 70) u85 85),(R (R Z1126 u70 70) u85 85)⟩,(R u121 Z2538 121),Z3861,Z5671⟩,⟨(R u91 Z1580 91),(R u120 Z2852 120),(R u69 Z4540 69),(R (R Z6094 u70 70) u116 116)⟩⟩,⟨⟨⟨(R u7 Z342 7),(R Z6584 u104 104),(R u7 Z342 7),(R u7 Z342 7)⟩,Z1936,(R Z3259 u123 123),(R (R Z4985 u14 14) u78 78)⟩,⟨⟨(R (R (R Z805 u72 72) u78 78) u79 79),(R (R (R Z6978 u70 70) u85 85) u108 108),(R (R (R Z805 u72 72) u78 78) u79 79),(R (R (R Z805 u72 72) u78 78) u79 79)⟩,Z2348,Z3610,Z5262⟩,⟨⟨(R u120 Z1223 120),(R (R Z7695 u28 28) u116 116),(R u120 Z1223 120),(R u120 Z1223 120)⟩,(R Z2612 u116 116),Z3883,Z5762⟩,⟨Z1650,(R u57 Z2944 57),(R u69 Z4676 69),Z6224⟩⟩,⟨⟨⟨(R (R Z515 u3 3) u43 43),(R (R Z6660 u101 101) u108 108),(R (R Z515 u3 3) u43 43),(R (R Z515 u3 3) u43 43)⟩,Z2052,Z3333,(R (R Z5005 u14 14) u78 78)⟩,⟨⟨(R (R (R Z915 u66 66) u81 81) u90 90),(R (R Z7116 u85 85) u116 116),(R (R (R Z915 u66 66) u81 81) u90 90),(R (R (R Z915 u66 66) u81 81) u90 90)⟩,Z2404,Z3665,Z5299⟩,⟨⟨(R u91 Z1384 91),(R (R Z7768 u28 28) u116 116),(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R u20 Z2681 20),(R (R u69 (R Z4108 u14 14) 69) u78 78),Z5852⟩,⟨Z1752,(R u126 (R u121 Z2992 121) 126),(R (R Z4750 u14 14) u78 78),(R Z6292 u77 77)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R Z6436 u108 108),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,Z1825,(R u126 (R u121 Z3155 121) 126),Z4889⟩,⟨⟨Z586,Z6805,Z586,Z586⟩,(R Z2188 u108 108),Z3427,(R (R Z5038 u14 14) u78 78)⟩,⟨⟨Z1076,(R Z7409 u116 116),Z1076,Z1076⟩,Z2484,Z3806,Z5582⟩,⟨(R u126 Z1535 126),(R u126 (R u120 Z2800 120) 126),(R u69 Z4452 69),(R Z6030 u70 70)⟩⟩,⟨⟨⟨(R Z270 u5 5),(R Z6526 u116 116),(R Z270 u5 5),(R Z270 u5 5)⟩,(R (R (R Z1870 u104 104) u108 108) u116 116),(R u126 Z3206 126),(R (R Z4969 u14 14) u78 78)⟩,⟨⟨(R u7 Z719 7),(R Z6865 u108 108),(R u7 Z719 7),(R u7 Z719 7)⟩,Z2261,Z3528,Z5240⟩,⟨⟨(R u7 Z1137 7),(R Z7586 u116 116),(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2567,Z3866,Z5693⟩,⟨(R (R Z1603 u79 79) u87 87),(R (R Z2877 u87 87) u103 103),(R u69 Z4576 69),(R Z6130 u28 28)⟩⟩,⟨⟨⟨(R u1 Z392 1),(R Z6596 u116 116),(R u1 Z392 1),(R u1 Z392 1)⟩,(R (R (R Z1973 u70 70) u101 101) u104 104),(R u126 Z3293 126),(R (R Z4990 u14 14) u78 78)⟩,⟨⟨(R u1 Z817 1),(R (R (R Z6996 u28 28) u70 70) u104 104),(R u1 Z817 1),(R u1 Z817 1)⟩,(R u62 Z2360 62),Z3615,Z5267⟩,⟨⟨(R u57 (R u26 Z1244 26) 57),(R (R Z7742 u28 28) u101 101),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,Z2632,(R u69 Z4024 69),Z5772⟩,⟨Z1656,(R (R u57 Z2948 57) u58 58),(R u69 Z4708 69),(R Z6240 u77 77)⟩⟩,⟨⟨⟨(R u107 (R u91 Z529 91) 107),(R Z6680 u104 104),(R u107 (R u91 Z529 91) 107),(R u107 (R u91 Z529 91) 107)⟩,Z2083,Z3353,(R (R Z5011 u14 14) u78 78)⟩,⟨⟨(R u20 Z971 20),(R (R Z7161 u101 101) u116 116),(R u20 Z971 20),(R u20 Z971 20)⟩,Z2425,Z3696,Z5522⟩,⟨⟨(R (R u91 Z1392 91) u123 123),(R (R Z7808 u104 104) u108 108),(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,Z2720,(R u69 Z4232 69),(R Z5956 u70 70)⟩,⟨(R (R Z1761 u66 66) u97 97),(R u57 Z3020 57),Z4783,(R Z6311 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R Z6456 u28 28) u85 85),(R u1 Z40 1),(R u1 Z40 1)⟩,Z1829,(R u62 Z3191 62),Z4900⟩,⟨⟨(R Z595 u108 108),Z6817,(R Z595 u108 108),(R Z595 u108 108)⟩,(R (R (R u107 Z2238 107) u108 108) u123 123),Z3445,(R (R Z5043 u14 14) u78 78)⟩,⟨⟨Z1088,Z7490,Z1088,Z1088⟩,(R Z2503 u108 108),Z3823,Z5626⟩,⟨Z1555,(R u126 (R u120 Z2812 120) 126),(R u69 Z4496 69),(R Z6044 u70 70)⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R (R Z6550 u28 28) u104 104),(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,(R Z1893 u5 5),(R u126 Z3210 126),(R (R Z4974 u14 14) u78 78)⟩,⟨⟨Z758,(R (R Z6876 u104 104) u116 116),Z758,Z758⟩,Z2308,Z3564,Z5248⟩,⟨⟨(R u7 Z1145 7),(R (R Z7623 u104 104) u108 108),(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R Z2581 u58 58),Z3875,Z5713⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R u120 (R Z2926 u116 116) 120),(R u69 Z4632 69),(R Z6172 u77 77)⟩⟩,⟨⟨⟨(R u26 Z456 26),(R Z6622 u116 116),(R u26 Z456 26),(R u26 Z456 26)⟩,(R u7 Z1984 7),(R u126 Z3303 126),(R (R Z4995 u14 14) u78 78)⟩,⟨⟨(R u26 (R u20 Z866 20) 26),(R (R (R Z7029 u70 70) u104 104) u116 116),(R u26 (R u20 Z866 20) 26),(R u26 (R u20 Z866 20) 26)⟩,(R u126 Z2380 126),Z3620,Z5286⟩,⟨⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R Z7752 u28 28) u116 116),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,(R (R Z2660 u116 116) u123 123),(R (R u69 (R Z4072 u14 14) 69) u78 78),Z5788⟩,⟨Z1712,(R u121 Z2953 121),(R (R Z4734 u14 14) u78 78),(R (R Z6256 u28 28) u77 77)⟩⟩,⟨⟨⟨Z551,(R Z6692 u108 108),Z551,Z551⟩,(R u121 (R u107 Z2121 107) 121),Z3375,(R (R Z5016 u14 14) u78 78)⟩,⟨⟨(R u20 Z977 20),(R Z7213 u116 116),(R u20 Z977 20),(R u20 Z977 20)⟩,(R u107 Z2439 107),Z3733,Z5534⟩,⟨⟨(R u91 Z1430 91),(R (R Z7823 u104 104) u108 108),(R u91 Z1430 91),(R u91 Z1430 91)⟩,Z2740,(R u69 Z4252 69),Z5970⟩,⟨(R (R Z1787 u3 3) u43 43),(R (R (R Z3093 u28 28) u58 58) u64 64),Z4847,(R Z6332 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R Z163 u3 3),(R (R Z6476 u85 85) u104 104),(R Z163 u3 3),(R Z163 u3 3)⟩,Z1833,(R u126 Z3198 126),(R (R Z4927 u14 14) u78 78)⟩,⟨⟨(R (R Z620 u5 5) u14 14),(R Z6841 u28 28),(R (R Z620 u5 5) u14 14),(R (R Z620 u5 5) u14 14)⟩,Z2253,Z3470,(R (R Z5050 u14 14) u78 78)⟩,⟨⟨Z1115,(R (R Z7508 u85 85) u108 108),Z1115,Z1115⟩,Z2507,Z3854,Z5662⟩,⟨Z1563,(R u126 Z2818 126),(R u69 Z4524 69),(R Z6068 u70 70)⟩⟩,⟨⟨⟨(R u7 Z338 7),(R (R Z6562 u28 28) u116 116),(R u7 Z338 7),(R u7 Z338 7)⟩,Z1925,(R Z3233 u64 64),(R (R Z4980 u14 14) u78 78)⟩,⟨⟨(R Z779 u14 14),(R (R Z6915 u70 70) u116 116),(R Z779 u14 14),(R Z779 u14 14)⟩,(R Z2342 u101 101),Z3570,Z5257⟩,⟨⟨Z1182,(R (R Z7639 u85 85) u108 108),Z1182,Z1182⟩,Z2596,Z3879,Z5737⟩,⟨Z1640,(R u57 Z2939 57),(R u69 Z4652 69),Z6200⟩⟩,⟨⟨⟨(R (R (R Z490 u66 66) u73 73) u90 90),(R Z6648 u116 116),(R (R (R Z490 u66 66) u73 73) u90 90),(R (R (R Z490 u66 66) u73 73) u90 90)⟩,(R u7 Z1992 7),Z3319,(R (R Z5000 u14 14) u78 78)⟩,⟨⟨(R (R (R (R Z911 u66 66) u81 81) u84 84) u90 90),(R Z7080 u116 116),(R (R (R (R Z911 u66 66) u81 81) u84 84) u90 90),(R (R (R (R Z911 u66 66) u81 81) u84 84) u90 90)⟩,(R u126 Z2391 126),Z3645,Z5294⟩,⟨⟨(R u91 Z1370 91),(R (R (R Z7759 u28 28) u104 104) u108 108),(R u91 Z1370 91),(R u91 Z1370 91)⟩,(R u20 Z2670 20),(R (R u69 (R Z4092 u14 14) 69) u78 78),Z5838⟩,⟨Z1729,(R u121 Z2961 121),(R (R Z4745 u14 14) u78 78),(R (R Z6276 u77 77) u104 104)⟩⟩,⟨⟨⟨Z573,(R Z6704 u116 116),Z573,Z573⟩,Z2151,Z3385,(R (R Z5029 u14 14) u78 78)⟩,⟨⟨(R u20 Z986 20),(R (R Z7281 u101 101) u116 116),(R u20 Z986 20),(R u20 Z986 20)⟩,Z2459,Z3760,Z5545⟩,⟨⟨(R Z1469 u30 30),(R (R (R Z7838 u101 101) u108 108) u116 116),(R Z1469 u30 30),(R Z1469 u30 30)⟩,Z2772,(R u69 Z4396 69),(R Z5992 u28 28)⟩,⟨(R u107 Z1799 107),(R (R Z3119 u116 116) u123 123),Z4863,Z6348⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z6424,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1822,(R u62 (R u57 Z3130 57) 62),Z4884⟩,⟨⟨Z580,Z6793,Z580,Z580⟩,(R Z2185 u108 108),Z3422,(R (R Z5035 u14 14) u78 78)⟩,⟨⟨(R Z1044 u5 5),(R (R Z7364 u77 77) u101 101),(R Z1044 u5 5),(R Z1044 u5 5)⟩,(R Z2477 u64 64),Z3780,Z5564⟩,⟨(R (R Z1498 u77 77) u85 85),(R u62 Z2790 62),(R u69 Z4424 69),(R Z6016 u108 108)⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u72 72) u84 84),(R Z6492 u85 85),(R (R (R Z192 u67 67) u72 72) u84 84),(R (R (R Z192 u67 67) u72 72) u84 84)⟩,Z1838,(R u126 Z3203 126),(R (R Z4933 u14 14) u78 78)⟩,⟨⟨(R u7 Z710 7),(R Z6859 u108 108),(R u7 Z710 7),(R u7 Z710 7)⟩,Z2258,Z3517,Z5231⟩,⟨⟨(R (R Z1127 u70 70) u85 85),(R Z7566 u116 116),(R (R Z1127 u70 70) u85 85),(R (R Z1127 u70 70) u85 85)⟩,(R u121 Z2544 121),Z3862,Z5689⟩,⟨Z1583,(R u120 Z2853 120),(R u69 Z4548 69),(R (R Z6096 u70 70) u116 116)⟩⟩,⟨⟨⟨(R u7 Z343 7),(R Z6588 u108 108),(R u7 Z343 7),(R u7 Z343 7)⟩,Z1937,(R Z3260 u123 123),(R (R Z4986 u14 14) u78 78)⟩,⟨⟨(R (R (R Z806 u72 72) u78 78) u79 79),(R (R Z6988 u70 70) u108 108),(R (R (R Z806 u72 72) u78 78) u79 79),(R (R (R Z806 u72 72) u78 78) u79 79)⟩,(R u62 Z2351 62),Z3611,Z5263⟩,⟨⟨(R (R (R Z1229 u72 72) u84 84) u87 87),(R (R Z7735 u28 28) u101 101),(R (R (R Z1229 u72 72) u84 84) u87 87),(R (R (R Z1229 u72 72) u84 84) u87 87)⟩,Z2613,Z3886,Z5768⟩,⟨Z1652,(R u57 Z2945 57),(R u69 Z4688 69),(R Z6226 u116 116)⟩⟩,⟨⟨⟨(R (R (R Z517 u3 3) u27 27) u43 43),(R Z6664 u101 101),(R (R (R Z517 u3 3) u27 27) u43 43),(R (R (R Z517 u3 3) u27 27) u43 43)⟩,(R Z2053 u56 56),Z3337,(R (R Z5006 u14 14) u78 78)⟩,⟨⟨Z917,(R Z7124 u108 108),Z917,Z917⟩,Z2409,Z3689,Z5302⟩,⟨⟨(R (R u91 Z1389 91) u123 123),(R (R Z7792 u108 108) u116 116),(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,(R u20 Z2682 20),(R (R u69 (R Z4116 u14 14) 69) u78 78),Z5855⟩,⟨Z1755,(R u126 (R u121 Z2996 121) 126),Z4774,Z6300⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z6440,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1826,(R u126 (R u121 Z3156 121) 126),Z4894⟩,⟨⟨Z589,Z6807,Z589,Z589⟩,(R u107 Z2226 107),Z3430,(R (R Z5040 u14 14) u78 78)⟩,⟨⟨Z1077,(R (R Z7449 u28 28) u108 108),Z1077,Z1077⟩,Z2490,Z3813,Z5583⟩,⟨(R u126 Z1541 126),(R u126 Z2803 126),(R u69 Z4464 69),(R Z6034 u70 70)⟩⟩,⟨⟨⟨(R (R Z271 u5 5) u14 14),(R Z6536 u28 28),(R (R Z271 u5 5) u14 14),(R (R Z271 u5 5) u14 14)⟩,Z1874,(R u126 Z3207 126),(R (R Z4971 u14 14) u78 78)⟩,⟨⟨(R u7 Z720 7),(R Z6867 u116 116),(R u7 Z720 7),(R u7 Z720 7)⟩,Z2262,Z3534,Z5245⟩,⟨⟨(R u7 Z1139 7),(R (R Z7595 u28 28) u116 116),(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2573,Z3868,Z5696⟩,⟨Z1606,(R u120 Z2908 120),(R u69 Z4584 69),(R Z6154 u108 108)⟩⟩,⟨⟨⟨(R u1 Z398 1),Z6600,(R u1 Z398 1),(R u1 Z398 1)⟩,(R (R (R Z1974 u70 70) u101 101) u104 104),(R u126 Z3294 126),(R (R Z4991 u14 14) u78 78)⟩,⟨⟨(R u1 Z821 1),(R (R (R Z6999 u28 28) u70 70) u116 116),(R u1 Z821 1),(R u1 Z821 1)⟩,(R u62 Z2362 62),Z3616,Z5270⟩,⟨⟨(R u57 (R u26 Z1245 26) 57),(R (R Z7743 u28 28) u104 104),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,Z2634,(R u69 Z4036 69),Z5773⟩,⟨Z1658,(R u121 Z2950 121),(R u69 Z4716 69),(R Z6244 u77 77)⟩⟩,⟨⟨⟨Z546,(R (R Z6682 u104 104) u116 116),Z546,Z546⟩,(R u57 Z2089 57),Z3359,(R (R Z5013 u14 14) u78 78)⟩,⟨⟨(R u20 Z973 20),(R (R Z7165 u104 104) u116 116),(R u20 Z973 20),(R u20 Z973 20)⟩,(R Z2427 u43 43),Z3708,Z5524⟩,⟨⟨(R (R u91 Z1393 91) u123 123),(R (R Z7810 u104 104) u116 116),(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,Z2723,(R u69 Z4236 69),Z5958⟩,⟨(R (R Z1762 u66 66) u97 97),(R u57 Z3029 57),Z4822,(R Z6312 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R Z6460 u85 85),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1830,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R Z4923 u14 14) u78 78)⟩,⟨⟨(R Z596 u108 108),(R Z6829 u28 28),(R Z596 u108 108),(R Z596 u108 108)⟩,(R (R (R u107 Z2239 107) u108 108) u123 123),Z3446,(R (R Z5045 u14 14) u78 78)⟩,⟨⟨(R Z1098 u30 30),(R Z7499 u116 116),(R Z1098 u30 30),(R Z1098 u30 30)⟩,(R Z2504 u104 104),Z3830,Z5632⟩,⟨Z1556,(R u126 (R u120 Z2813 120) 126),(R u69 Z4500 69),(R Z6046 u70 70)⟩⟩,⟨⟨⟨(R u7 Z335 7),(R (R Z6552 u28 28) u104 104),(R u7 Z335 7),(R u7 Z335 7)⟩,(R Z1894 u5 5),Z3211,(R (R Z4975 u14 14) u78 78)⟩,⟨⟨Z768,(R (R Z6879 u108 108) u116 116),Z768,Z768⟩,Z2310,Z3566,Z5251⟩,⟨⟨(R u7 Z1146 7),(R (R Z7628 u108 108) u116 116),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R Z2582 u58 58),Z3876,Z5726⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R u120 (R Z2928 u104 104) 120),(R u69 Z4636 69),Z6176⟩⟩,⟨⟨⟨(R u26 Z460 26),(R Z6632 u101 101),(R u26 Z460 26),(R u26 Z460 26)⟩,(R u7 Z1986 7),(R u126 (R u120 Z3304 120) 126),(R (R Z4996 u14 14) u78 78)⟩,⟨⟨(R u26 (R u20 Z875 20) 26),(R (R (R Z7032 u70 70) u108 108) u116 116),(R u26 (R u20 Z875 20) 26),(R u26 (R u20 Z875 20) 26)⟩,(R u126 Z2382 126),Z3635,Z5288⟩,⟨⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R Z7753 u28 28),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,(R (R Z2663 u116 116) u123 123),(R (R u69 (R Z4076 u14 14) 69) u78 78),Z5823⟩,⟨Z1714,(R u121 Z2958 121),(R (R Z4739 u14 14) u78 78),(R Z6260 u77 77)⟩⟩,⟨⟨⟨Z553,(R (R Z6694 u108 108) u116 116),Z553,Z553⟩,Z2136,Z3380,(R (R Z5017 u14 14) u78 78)⟩,⟨⟨(R u20 Z980 20),(R (R Z7255 u28 28) u116 116),(R u20 Z980 20),(R u20 Z980 20)⟩,(R (R Z2451 u79 79) u103 103),Z3735,Z5535⟩,⟨⟨(R (R Z1446 u84 84) u90 90),(R (R Z7825 u104 104) u116 116),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,(R Z2766 u101 101),(R u69 Z4380 69),(R Z5984 u85 85)⟩,⟨(R Z1788 u3 3),(R (R (R Z3094 u28 28) u58 58) u64 64),Z4848,(R Z6334 u108 108)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z188 u66 66) u67 67) u72 72) u84 84),(R (R Z6480 u85 85) u108 108),(R (R (R (R Z188 u66 66) u67 67) u72 72) u84 84),(R (R (R (R Z188 u66 66) u67 67) u72 72) u84 84)⟩,Z1834,(R u126 Z3199 126),(R (R Z4929 u14 14) u78 78)⟩,⟨⟨(R (R Z621 u5 5) u14 14),(R (R Z6843 u28 28) u104 104),(R (R Z621 u5 5) u14 14),(R (R Z621 u5 5) u14 14)⟩,Z2254,Z3471,(R (R Z5052 u14 14) u78 78)⟩,⟨⟨(R (R Z1123 u70 70) u85 85),(R Z7518 u108 108),(R (R Z1123 u70 70) u85 85),(R (R Z1123 u70 70) u85 85)⟩,(R u57 Z2512 57),Z3858,Z5665⟩,⟨Z1568,Z2825,(R u69 Z4528 69),(R (R Z6082 u70 70) u104 104)⟩⟩,⟨⟨⟨(R u7 Z339 7),(R Z6568 u28 28),(R u7 Z339 7),(R u7 Z339 7)⟩,Z1928,(R Z3234 u64 64),(R (R Z4981 u14 14) u78 78)⟩,⟨⟨(R Z780 u14 14),(R (R Z6944 u70 70) u116 116),(R Z780 u14 14),(R Z780 u14 14)⟩,(R (R Z2345 u77 77) u101 101),Z3589,Z5258⟩,⟨⟨(R u20 Z1187 20),(R (R (R Z7650 u28 28) u85 85) u116 116),(R u20 Z1187 20),(R u20 Z1187 20)⟩,(R Z2607 u116 116),Z3880,Z5739⟩,⟨Z1643,(R u57 Z2940 57),(R u69 Z4656 69),(R Z6212 u101 101)⟩⟩,⟨⟨⟨(R (R (R (R Z491 u66 66) u73 73) u78 78) u90 90),Z6652,(R (R (R (R Z491 u66 66) u73 73) u78 78) u90 90),(R (R (R (R Z491 u66 66) u73 73) u78 78) u90 90)⟩,(R u7 Z1993 7),Z3321,(R (R Z5001 u14 14) u78 78)⟩,⟨⟨(R (R (R Z912 u81 81) u84 84) u90 90),(R Z7091 u108 108),(R (R (R Z912 u81 81) u84 84) u90 90),(R (R (R Z912 u81 81) u84 84) u90 90)⟩,(R Z2396 u78 78),Z3647,Z5296⟩,⟨⟨(R u91 Z1372 91),(R (R (R Z7761 u28 28) u104 104) u116 116),(R u91 Z1372 91),(R u91 Z1372 91)⟩,(R u20 Z2675 20),(R (R u69 (R Z4096 u14 14) 69) u78 78),Z5842⟩,⟨Z1735,(R u121 Z2962 121),(R (R Z4746 u14 14) u78 78),(R (R Z6280 u77 77) u108 108)⟩⟩,⟨⟨⟨Z574,Z6708,Z574,Z574⟩,(R Z2157 u58 58),Z3386,(R (R Z5030 u14 14) u78 78)⟩,⟨⟨(R u20 Z989 20),(R (R Z7285 u104 104) u116 116),(R u20 Z989 20),(R u20 Z989 20)⟩,Z2461,Z3762,Z5559⟩,⟨⟨(R Z1470 u30 30),(R (R Z7840 u101 101) u116 116),(R Z1470 u30 30),(R Z1470 u30 30)⟩,(R u62 Z2777 62),(R u69 Z4404 69),Z5996⟩,⟨(R (R (R Z1814 u67 67) u97 97) u103 103),(R (R Z3120 u108 108) u123 123),Z4866,(R Z6362 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z6428 u101 101),(R u1 Z16 1),(R u1 Z16 1)⟩,Z1823,(R u62 (R u57 Z3131 57) 62),Z4887⟩,⟨⟨Z583,Z6795,Z583,Z583⟩,(R Z2186 u108 108),Z3424,(R (R Z5036 u14 14) u78 78)⟩,⟨⟨(R Z1046 u5 5),(R (R Z7381 u77 77) u116 116),(R Z1046 u5 5),(R Z1046 u5 5)⟩,(R Z2479 u64 64),Z3782,Z5565⟩,⟨(R (R Z1499 u77 77) u85 85),(R u62 Z2792 62),(R u69 Z4428 69),Z6020⟩⟩,⟨⟨⟨(R (R Z268 u5 5) u14 14),(R Z6516 u104 104),(R (R Z268 u5 5) u14 14),(R (R Z268 u5 5) u14 14)⟩,Z1848,(R u126 Z3204 126),(R (R Z4936 u14 14) u78 78)⟩,⟨⟨(R u7 Z713 7),(R Z6861 u116 116),(R u7 Z713 7),(R u7 Z713 7)⟩,Z2259,Z3519,Z5234⟩,⟨⟨(R Z1128 u70 70),(R (R Z7572 u85 85) u101 101),(R Z1128 u70 70),(R Z1128 u70 70)⟩,(R (R Z2556 u81 81) u97 97),Z3863,Z5691⟩,⟨(R u91 Z1586 91),(R u120 Z2856 120),(R u69 Z4568 69),(R Z6108 u77 77)⟩⟩,⟨⟨⟨(R u7 Z344 7),Z6592,(R u7 Z344 7),(R u7 Z344 7)⟩,(R (R Z1971 u101 101) u104 104),(R u126 Z3291 126),(R (R Z4987 u14 14) u78 78)⟩,⟨⟨(R (R (R Z808 u72 72) u78 78) u79 79),(R (R Z6993 u28 28) u70 70),(R (R (R Z808 u72 72) u78 78) u79 79),(R (R (R Z808 u72 72) u78 78) u79 79)⟩,(R u62 Z2354 62),Z3613,Z5264⟩,⟨⟨Z1235,(R (R Z7739 u28 28) u116 116),Z1235,Z1235⟩,Z2620,(R (R u69 (R Z3976 u14 14) 69) u78 78),Z5769⟩,⟨Z1654,(R u57 Z2946 57),(R u69 Z4696 69),Z6232⟩⟩,⟨⟨⟨(R (R (R Z518 u3 3) u27 27) u43 43),(R (R Z6668 u101 101) u116 116),(R (R (R Z518 u3 3) u27 27) u43 43),(R (R (R Z518 u3 3) u27 27) u43 43)⟩,(R Z2054 u56 56),Z3341,(R (R Z5008 u14 14) u78 78)⟩,⟨⟨(R (R Z943 u3 3) u27 27),(R (R Z7135 u28 28) u116 116),(R (R Z943 u3 3) u27 27),(R (R Z943 u3 3) u27 27)⟩,Z2415,Z3690,Z5306⟩,⟨⟨(R (R u91 Z1390 91) u123 123),(R Z7798 u104 104),(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩,(R u20 Z2686 20),(R (R u69 (R Z4120 u14 14) 69) u78 78),Z5856⟩,⟨(R Z1759 u97 97),(R u126 (R u121 Z2997 121) 126),Z4777,(R Z6304 u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z6444 u116 116),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1827,(R u126 (R u121 Z3157 121) 126),Z4896⟩,⟨⟨Z593,(R Z6808 u28 28),Z593,Z593⟩,(R u107 Z2233 107),Z3441,(R (R Z5041 u14 14) u78 78)⟩,⟨⟨Z1079,(R (R Z7451 u28 28) u116 116),Z1079,Z1079⟩,(R (R Z2501 u104 104) u108 108),Z3816,Z5604⟩,⟨(R (R Z1547 u78 78) u90 90),(R u126 Z2807 126),(R u69 Z4472 69),(R (R Z6040 u70 70) u77 77)⟩⟩,⟨⟨⟨(R u7 Z305 7),(R Z6544 u28 28),(R u7 Z305 7),(R u7 Z305 7)⟩,Z1879,(R u126 Z3208 126),(R (R Z4972 u14 14) u78 78)⟩,⟨⟨(R u7 Z722 7),(R (R Z6872 u101 101) u116 116),(R u7 Z722 7),(R u7 Z722 7)⟩,Z2295,Z3546,Z5246⟩,⟨⟨(R u7 Z1141 7),(R Z7596 u28 28),(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2576,Z3873,Z5700⟩,⟨Z1614,(R u120 Z2913 120),(R u69 Z4588 69),(R Z6162 u116 116)⟩⟩,⟨⟨⟨Z440,(R Z6610 u104 104),Z440,Z440⟩,(R (R Z1976 u70 70) u104 104),(R u126 (R u120 Z3301 120) 126),(R (R Z4992 u14 14) u78 78)⟩,⟨⟨(R u1 Z823 1),(R (R Z7020 u70 70) u116 116),(R u1 Z823 1),(R u1 Z823 1)⟩,(R u62 Z2365 62),Z3618,Z5273⟩,⟨⟨(R u121 (R u91 Z1274 91) 121),(R (R Z7746 u28 28) u116 116),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,Z2635,(R (R u69 (R Z4056 u14 14) 69) u78 78),Z5782⟩,⟨(R u1 Z1666 1),(R u121 Z2951 121),(R u69 Z4720 69),(R (R Z6248 u77 77) u85 85)⟩⟩,⟨⟨⟨Z547,(R (R Z6684 u104 104) u116 116),Z547,Z547⟩,(R u121 (R u107 Z2112 107) 121),Z3372,(R (R Z5014 u14 14) u78 78)⟩,⟨⟨(R u20 Z974 20),(R (R Z7168 u108 108) u116 116),(R u20 Z974 20),(R u20 Z974 20)⟩,(R u107 Z2428 107),Z3713,Z5525⟩,⟨⟨(R u91 Z1426 91),(R (R Z7813 u108 108) u116 116),(R u91 Z1426 91),(R u91 Z1426 91)⟩,Z2729,(R u69 Z4240 69),Z5962⟩,⟨(R (R Z1763 u66 66) u97 97),Z3071,Z4839,Z6316⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R Z6468 u85 85),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1831,(R u126 Z3195 126),(R (R Z4924 u14 14) u78 78)⟩,⟨⟨(R Z597 u108 108),(R Z6837 u116 116),(R Z597 u108 108),(R Z597 u108 108)⟩,(R (R (R u107 Z2240 107) u108 108) u123 123),Z3447,(R (R Z5046 u14 14) u78 78)⟩,⟨⟨(R Z1102 u30 30),Z7500,(R Z1102 u30 30),(R Z1102 u30 30)⟩,(R (R Z2505 u104 104) u108 108),Z3833,Z5653⟩,⟨Z1557,(R u126 Z2815 126),(R u69 Z4512 69),(R (R Z6056 u70 70) u85 85)⟩⟩,⟨⟨⟨(R u7 Z336 7),(R (R Z6554 u28 28) u108 108),(R u7 Z336 7),(R u7 Z336 7)⟩,(R Z1897 u5 5),Z3231,(R (R Z4977 u14 14) u78 78)⟩,⟨⟨Z777,(R Z6883 u116 116),Z777,Z777⟩,Z2316,Z3568,Z5254⟩,⟨⟨(R u7 Z1148 7),(R Z7632 u116 116),(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R Z2584 u58 58),Z3877,Z5728⟩,⟨Z1637,(R u120 (R (R Z2930 u104 104) u116 116) 120),(R u69 Z4644 69),Z6184⟩⟩,⟨⟨⟨(R Z462 u14 14),(R Z6636 u104 104),(R Z462 u14 14),(R Z462 u14 14)⟩,(R u7 Z1987 7),(R u126 (R u120 Z3305 120) 126),(R (R Z4997 u14 14) u78 78)⟩,⟨⟨(R u26 (R u20 Z879 20) 26),(R Z7051 u116 116),(R u26 (R u20 Z879 20) 26),(R u26 (R u20 Z879 20) 26)⟩,(R u126 Z2386 126),Z3639,Z5292⟩,⟨⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R Z7754 u28 28) u101 101) u104 104),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,(R (R Z2664 u116 116) u123 123),(R (R u69 (R Z4080 u14 14) 69) u78 78),Z5824⟩,⟨Z1723,(R u121 Z2959 121),(R (R Z4740 u14 14) u78 78),(R Z6268 u77 77)⟩⟩,⟨⟨⟨Z555,(R (R Z6695 u108 108) u116 116),Z555,Z555⟩,Z2140,Z3382,(R (R Z5019 u14 14) u78 78)⟩,⟨⟨(R u20 Z982 20),(R Z7259 u101 101),(R u20 Z982 20),(R u20 Z982 20)⟩,Z2454,Z3754,Z5538⟩,⟨⟨Z1447,(R (R Z7828 u108 108) u116 116),Z1447,Z1447⟩,(R (R Z2769 u85 85) u101 101),(R u69 Z4384 69),Z5988⟩,⟨(R (R Z1790 u3 3) u43 43),(R (R (R Z3097 u28 28) u58 58) u64 64),Z4861,Z6340⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R Z6484 u85 85),(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,Z1835,(R u126 Z3200 126),(R (R Z4930 u14 14) u78 78)⟩,⟨⟨(R (R Z623 u5 5) u14 14),(R (R Z6846 u28 28) u116 116),(R (R Z623 u5 5) u14 14),(R (R Z623 u5 5) u14 14)⟩,Z2255,Z3501,(R (R Z5053 u14 14) u78 78)⟩,⟨⟨(R Z1124 u85 85),(R Z7520 u116 116),(R Z1124 u85 85),(R Z1124 u85 85)⟩,(R u57 Z2518 57),Z3859,Z5668⟩,⟨(R Z1574 u27 27),Z2836,(R u69 Z4532 69),(R (R Z6084 u70 70) u104 104)⟩⟩,⟨⟨⟨(R u7 Z340 7),Z6576,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1930,Z3257,(R (R Z4983 u14 14) u78 78)⟩,⟨⟨Z783,(R (R Z6955 u70 70) u108 108),Z783,Z783⟩,(R (R Z2346 u77 77) u101 101),Z3591,Z5260⟩,⟨⟨(R u20 Z1193 20),(R (R (R Z7676 u85 85) u101 101) u116 116),(R u20 Z1193 20),(R u20 Z1193 20)⟩,(R Z2608 u116 116),Z3881,Z5742⟩,⟨Z1646,(R u57 Z2941 57),(R u69 Z4660 69),(R Z6216 u104 104)⟩⟩,⟨⟨⟨(R (R (R Z492 u66 66) u78 78) u90 90),(R (R Z6654 u101 101) u104 104),(R (R (R Z492 u66 66) u78 78) u90 90),(R (R (R Z492 u66 66) u78 78) u90 90)⟩,Z2035,Z3322,(R (R Z5002 u14 14) u78 78)⟩,⟨⟨(R (R (R Z913 u66 66) u81 81) u84 84),(R Z7105 u116 116),(R (R (R Z913 u66 66) u81 81) u84 84),(R (R (R Z913 u66 66) u81 81) u84 84)⟩,Z2401,Z3651,Z5297⟩,⟨⟨(R u91 Z1373 91),(R (R (R Z7764 u28 28) u108 108) u116 116),(R u91 Z1373 91),(R u91 Z1373 91)⟩,(R u20 Z2676 20),(R (R u69 (R Z4100 u14 14) 69) u78 78),Z5846⟩,⟨Z1749,(R u121 Z2963 121),(R (R Z4747 u14 14) u78 78),(R Z6284 u77 77)⟩⟩,⟨⟨⟨Z575,(R Z6710 u116 116),Z575,Z575⟩,(R Z2159 u58 58),Z3388,(R (R Z5031 u14 14) u78 78)⟩,⟨⟨(R (R u20 Z995 20) u28 28),(R (R Z7288 u108 108) u116 116),(R (R u20 Z995 20) u28 28),(R (R u20 Z995 20) u28 28)⟩,Z2463,Z3763,Z5560⟩,⟨⟨(R Z1471 u30 30),(R (R (R Z7844 u104 104) u108 108) u116 116),(R Z1471 u30 30),(R Z1471 u30 30)⟩,(R u62 Z2780 62),(R u69 Z4408 69),(R Z6008 u101 101)⟩,⟨Z1818,Z3124,Z4867,(R Z6394 u116 116)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14920 ok14920)
