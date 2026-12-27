import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s14527 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 127557845450760) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 129204227498147) (lf 9371954918371161129118) (lf 94568469331996)) (node (node (lf 1302673) (lf 999917877820375110) (lf 1302673) (lf 1302673)) (lf 855784546461073558) (lf 827469) (lf 125356405981236)) (node (lf 47832447000599) (lf 44535120437257) (lf 3178765) (lf 119860458373196)) (node (lf 10805829787) (lf 14295916739) (lf 12483354682) (lf 1144046260438564940))) (node (node (node (lf 872488965) (lf 972865490374623252) (lf 872488965) (lf 872488965)) (lf 1433647) (lf 15772459235) (lf 8412679153700431380508)) (node (lf 2214731785) (lf 1414162721943142426) (lf 140203773452463) (lf 1144037462734798900)) (node (lf 1677910025) (lf 8634004080183119200394) (lf 3547567) (lf 14362280022)) (node (lf 88521357631641) (lf 14497259668) (lf 15436144742) (lf 1053962167626055770))) (node (node (node (lf 79790579942186610048679940) (lf 972870988335497242) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 97318390276241) (lf 131407277777095) (lf 128654135607336)) (node (lf 14161191059) (lf 140200551833759) (lf 2023635) (lf 12214796342)) (node (lf 972865490711134356) (lf 7449731147) (lf 3285391) (lf 128658296356966)) (node (lf 1017911383730471075) (lf 123159866687700) (lf 1080989263955099748) (lf 5903624711100845686792))) (node (node (node (lf 80999653353768227677749252) (lf 1044931881713664038) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 12550824099) (lf 131957033582760) (lf 126455380754476)) (node (lf 99516339658901) (lf 46734143692805) (lf 16577650871) (lf 1144037463137452090)) (node (lf 8043618172539944263818) (lf 123709085573325) (lf 1138695) (lf 1080992560946430024)) (node (lf 2751782921) (lf 53332690034775) (lf 10201137176) (lf 6494019600652427411464)))) (node (node (node (node (lf 1335429) (lf 6272586616372495335436) (lf 1335429) (lf 1335429)) (lf 8633913990596238000266) (lf 193520556818464) (lf 116558702215196)) (node (lf 1433739) (lf 1107989974220062870) (lf 62129856929895) (lf 12080578612)) (node (lf 118208171548823) (lf 58829979623499) (lf 3375389) (lf 13691191372)) (node (lf 10671579287) (lf 14430134419) (lf 13691314252) (lf 8634058127770183745620))) (node (node (node (lf 9463472261) (lf 972865490508840982) (lf 9463472261) (lf 9463472261)) (lf 11879702695) (lf 15504007363) (lf 1144039660147474460)) (node (lf 14026940557) (lf 102816351084699) (lf 1974385) (lf 8634112153373526245428)) (node (lf 88520954929301) (lf 44535388921925) (lf 3391829) (lf 131956025983066)) (node (lf 123705863938193) (lf 122610110881991) (lf 16107266160) (lf 1053967665184194660))) (node (node (node (lf 684626317392527492) (lf 972886381498515482) (lf 684626317392527492) (lf 684626317392527492)) (lf 797232803100295312) (lf 9076870068535266394310) (lf 8634103139577201721384)) (node (lf 1220629) (lf 1144019321196232862) (lf 1728691) (lf 1144039661892304950)) (node (lf 50031738724379) (lf 13893198023) (lf 3539315) (lf 131957099724906)) (node (lf 100616656707747) (lf 123159866687640) (lf 6198808653873847435288) (lf 7305586267904576503816))) (node (node (node (lf 112711552868493) (lf 972874287944171562) (lf 112711552868493) (lf 112711552868493)) (lf 3557187605) (lf 130857656139978) (lf 17047060524)) (node (lf 117110136316053) (lf 118211393151171) (lf 17114718399) (lf 8855491099955487916090)) (node (lf 18143888236557) (lf 132505178579089) (lf 10470088732) (lf 8412679180088710447180)) (node (lf 128104984289417) (lf 140202833862871) (lf 123155503644696) (lf 7305766411889671651336)))) (node (node (node (node (lf 1597575) (lf 7453250294686092181516) (lf 1597575) (lf 1597575)) (lf 26941055131661) (lf 15101272273) (lf 131951865233436)) (node (lf 1695879) (lf 8120623145) (lf 132507192090799) (lf 8634031088580233429044)) (node (lf 6715326495144419672198) (lf 120410282221763) (lf 3195173) (lf 126458065109076)) (node (lf 14966579351) (lf 186922681647172) (lf 14362402902) (lf 1144037464882282580))) (node (node (node (lf 73735) (lf 891795194289618966) (lf 73735) (lf 73735)) (lf 12819226795) (lf 1876069) (lf 100066832859176)) (node (lf 11879587985) (lf 102816283967642) (lf 132507191877809) (lf 1144042960293019700)) (node (lf 119307817394327) (lf 114912724082829) (lf 3391835) (lf 131956428636256)) (node (lf 1008894837821505680) (lf 9076798002144061571222) (lf 2080907) (lf 139653681184874))) (node (node (node (lf 221195) (lf 972881983854592032) (lf 221195) (lf 221195)) (lf 3959857203) (lf 9076870068535266164902) (lf 1144046258022645800)) (node (lf 46732801187861) (lf 14161600707) (lf 8121147479) (lf 125356808634426)) (node (lf 102814874558611) (lf 16040714439) (lf 3424633) (lf 17047617648)) (node (lf 127005875314855) (lf 1558295504352788506) (lf 702645112806801432) (lf 720650711733633032))) (node (node (node (lf 112711552966797) (lf 7674737351848366751806) (lf 112711552966797) (lf 112711552966797)) (lf 12148162708) (lf 1071985919098699946) (lf 8855464070661142249516)) (node (lf 117110136283269) (lf 963883583311200390) (lf 2089201) (lf 14227767368)) (node (lf 1279038238836817932) (lf 1080987069898670224) (lf 11543085063) (lf 8412724216084984234060)) (node (lf 1044931881915957384) (lf 122610245099679) (lf 131951596797976) (lf 936823494653018120)))) (node (node (node (node (lf 1335443) (lf 118756651597836) (lf 1335443) (lf 1335443)) (lf 11812577450) (lf 1859683) (lf 8043735265026314502172)) (node (lf 7600842271574581133446) (lf 8120606745) (lf 131407411994799) (lf 8634058110177997701172)) (node (lf 7896026205551422750854) (lf 129206509461699) (lf 3391803) (lf 125358687682646)) (node (lf 53328528793629) (lf 14497259730) (lf 15033491552) (lf 1144042962440503380))) (node (node (node (lf 1237127) (lf 7674755344256643710998) (lf 1237127) (lf 1237127)) (lf 16040583343) (lf 1900773) (lf 117659019165736)) (node (lf 1812127763) (lf 105015911309471) (lf 1085498367650955440) (lf 112162400469046)) (node (lf 119307280490633) (lf 13758972044) (lf 3440993) (lf 128658162139236)) (node (lf 2886000675) (lf 123709622509781) (lf 1053965467167572064) (lf 630578719186059272))) (node (node (node (lf 1400971) (lf 118759067353124) (lf 1400971) (lf 1400971)) (lf 12148170899) (lf 132506789404841) (lf 112161729380396)) (node (lf 99516339626131) (lf 1017928978064261315) (lf 17114783959) (lf 8634031091878768312378)) (node (lf 120409073901723) (lf 53331750395977) (lf 3187075) (lf 1026938369496236104)) (node (lf 8486285992611741450374) (lf 122060489179290) (lf 8043591147639215128600) (lf 765686706262540296))) (node (node (node (lf 7527046286980775231620) (lf 127557308121156) (lf 7527046286980775231620) (lf 7527046286980775231620)) (lf 4228309015) (lf 876589) (lf 116560312827956)) (node (lf 7822230218758660702340) (lf 8486466157489704943750) (lf 3227907) (lf 983112)) (node (lf 87971467575436) (lf 6107603027) (lf 12080734260) (lf 1026932873280389196)) (node (lf 96218878664867) (lf 140202699579551) (lf 8043735262827291246616) (lf 1044943974328483848))))) (node (node (node (node (node (lf 1106053) (lf 675616914483101708) (lf 1106053) (lf 1106053)) (lf 129205167038635) (lf 9371954918370892693662) (lf 98966515908636)) (node (node (lf 1433745) (lf 127557845958726) (lf 1433745) (lf 1433745)) (lf 1107989974220161190) (lf 827437) (lf 126455917625396)) (node (lf 84022336846697872777953286) (lf 1477224663142154308) (lf 3244301) (lf 125358016593996)) (node (lf 10805829783) (lf 14295916691) (lf 12483387450) (lf 8412679184486756958292))) (node (node (node (lf 1409392645) (lf 972891878654083092) (lf 1409392645) (lf 1409392645)) (lf 3154468903) (lf 15369789635) (lf 8412724189696705167388)) (node (lf 9731940489) (lf 105015911276715) (lf 8855513644349823500462) (lf 8634103146174271488052)) (node (lf 2214797333) (lf 8634058123378647646346) (lf 3408201) (lf 17047404630)) (node (lf 123705863954589) (lf 12618104422856248672278) (lf 15704580202) (lf 1053965466160939104))) (node (node (node (lf 92918464454789) (lf 972881983451938842) (lf 92918464454789) (lf 92918464454789)) (lf 132503030833321) (lf 131407277777063) (lf 131952670539816)) (node (lf 10403111059) (lf 860289795624386718) (lf 2023603) (lf 17047142454)) (node (lf 972865490711134344) (lf 14027448523) (lf 3482023) (lf 131956831289446)) (node (lf 88255274414891845003001860) (lf 1008925627905638552) (lf 1080992562489983082) (lf 972858892499451912))) (node (node (node (lf 81000834017446539126980612) (lf 972881984257245222) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 12550824083) (lf 131957033566376) (lf 128654404042796)) (node (lf 117108525703317) (lf 55531042086981) (lf 1144050110474928310) (lf 8634103149472806371386)) (node (lf 8043618171440365453450) (lf 132505178595533) (lf 10201653272) (lf 128650914381896)) (node (lf 3288670217) (lf 53332690001999) (lf 112160387203096) (lf 972874285662470152)))) (node (node (node (node (lf 1597573) (lf 7453178237092054122508) (lf 1597573) (lf 1597573)) (lf 8633913991695749628042) (lf 193520556703776) (lf 117658213859356)) (node (lf 1695883) (lf 9076653868811560468630) (lf 61030076833839) (lf 17047126068)) (node (lf 118209782161559) (lf 113813212455107) (lf 3391773) (lf 17047322700)) (node (lf 12819095707) (lf 14698569923) (lf 13691347020) (lf 8412724220483030745172))) (node (node (node (lf 10000343173) (lf 972868789043773462) (lf 10000343173) (lf 10000343173)) (lf 12819243183) (lf 15504007331) (lf 1144042958682406940)) (node (lf 10805715081) (lf 104466155454634) (lf 16175194345) (lf 8855473082258443518004)) (node (lf 84122774184073) (lf 44535388921869) (lf 3490133) (lf 17047437402)) (node (lf 123705863905425) (lf 122610110881943) (lf 1106040) (lf 139653278531684))) (node (node (node (lf 756683911430455428) (lf 972888580521803802) (lf 756683911430455428) (lf 756683911430455428)) (lf 1080961229026328720) (lf 9076870068535266394278) (lf 8855464068462118993960)) (node (lf 29139004497941) (lf 1144019320927797406) (lf 135255098540210) (lf 1144040761403949110)) (node (lf 50031738740763) (lf 14966972619) (lf 3252619) (lf 15704457322)) (node (lf 127004935774371) (lf 123159866671256) (lf 6715317487938654404632) (lf 7674521149379438624776))) (node (node (node (lf 95118293049477) (lf 127554757885994) (lf 95118293049477) (lf 95118293049477)) (lf 3557072917) (lf 130857656139946) (lf 8412634126500250615852)) (node (lf 99516339626117) (lf 127007486173379) (lf 17114587327) (lf 1053944575440011322)) (node (lf 18143888187405) (lf 1080987069898670284) (lf 10470121500) (lf 963882478497087564)) (node (lf 96768366002312) (lf 123710025162911) (lf 125354526933016) (lf 7674701293364533772296)))) (node (node (node (node (lf 1204363) (lf 972870987395973132) (lf 1204363) (lf 1204363)) (lf 24741897609229) (lf 123709622460577) (lf 10469965852)) (node (lf 1433759) (lf 8120623129) (lf 132507192058031) (lf 8855392017465150701620)) (node (lf 7895918115861830975622) (lf 129206375243971) (lf 3211559) (lf 128657088397396)) (node (lf 14966841503) (lf 186922681647124) (lf 14362435670) (lf 1026937271326900308))) (node (node (node (lf 188423) (lf 909809593067536406) (lf 188423) (lf 188423)) (lf 16040452267) (lf 15571132642) (lf 11274879016)) (node (lf 14027071633) (lf 1564735) (lf 16175145169) (lf 1080962874669400116)) (node (lf 119307280507017) (lf 13960323274) (lf 3490139) (lf 15033368672)) (node (lf 1008894837821472912) (lf 9076770979996205891734) (lf 1026932874555457612) (lf 630578717038575624))) (node (node (node (lf 614411) (lf 118757993775136) (lf 614411) (lf 614411)) (lf 12282405043) (lf 9076870067985174806694) (lf 98967589650476)) (node (lf 86321931657363) (lf 15235342531) (lf 8121147447) (lf 128655343566906)) (node (lf 120407060603027) (lf 16040845519) (lf 3449251) (lf 2080888)) (node (lf 100617059360931) (lf 120410684874907) (lf 92369177608216) (lf 7305631303900850290696))) (node (node (node (lf 6346382602072256233604) (lf 118760543928388) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 1482900) (lf 925803) (lf 100067638165556)) (node (lf 6641530511650192507012) (lf 1035941177349128326) (lf 2089185) (lf 15301640264)) (node (lf 88521223348365) (lf 1080987069898653840) (lf 11543830572) (lf 1008918474770874444)) (node (lf 127555161366664) (lf 140202699612367) (lf 10201530392) (lf 118756383162376)))) (node (node (node (node (lf 1597587) (lf 127557845483532) (lf 1597587) (lf 1597587)) (lf 96768634470540) (lf 6913040483) (lf 8412670146501176623132)) (node (lf 1140957193) (lf 8120508441) (lf 140203773485263) (lf 8855419039062914973748)) (node (lf 1253401) (lf 129207314800843) (lf 3440955) (lf 126458199326806)) (node (lf 53328528777241) (lf 118761551708308) (lf 15033524320) (lf 1080980466855444564))) (node (node (node (lf 1368199) (lf 127557845565462) (lf 1368199) (lf 1368199)) (lf 97318524526761) (lf 13208400242012121219142) (lf 123156577386536)) (node (lf 10134659219) (lf 140200551866551) (lf 974931) (lf 125356540198966)) (node (lf 119307817394313) (lf 13960323212) (lf 3490145) (lf 131956697071716)) (node (lf 11476983971) (lf 119311441764505) (lf 1080987064931844192) (lf 7453115184498247565320))) (node (node (node (lf 1663115) (lf 118760543928356) (lf 1663115) (lf 1663115)) (lf 12550856883) (lf 132506789388457) (lf 117659287601196)) (node (lf 117108525670547) (lf 46734412161093) (lf 17114783927) (lf 1144030866067587130)) (node (lf 120409073868947) (lf 62127843418185) (lf 3219847) (lf 123153356161096)) (node (lf 8486322024707295297670) (lf 120410617757850) (lf 810731503863889944) (lf 792708304429416456))) (node (node (node (lf 81605370723245044590002182) (lf 15571025988) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 3691307031) (lf 925797) (lf 117659824472116)) (node (lf 7822230220957683957892) (lf 44535120453701) (lf 3514795) (lf 2080840)) (node (lf 86321998758028) (lf 6107619411) (lf 12214919222) (lf 1144040762880344140)) (node (lf 102816082665643) (lf 9371954918371161194702) (lf 954846691940007960) (lf 7674755336560062316552))))) (node (node (node (node (node (lf 1138821) (lf 7453160222693544607756) (lf 1138821) (lf 1138821)) (lf 6862972516324592599178) (lf 53332689952801) (lf 8043591149838238384156)) (node (node (lf 1695889) (lf 127557846040656) (lf 1695889) (lf 1695889)) (lf 1107989974220161174) (lf 630829) (lf 128654940913716)) (node (lf 100615582834835) (lf 1477220814650114056) (lf 3162383) (lf 128656551526476)) (node (lf 12819112095) (lf 14698602707) (lf 1053944576715079738) (lf 8634040113371674230868))) (node (node (node (lf 2483134469) (lf 999917874464931860) (lf 2483134469) (lf 2483134469)) (lf 4228243499) (lf 15369789603) (lf 8634085118581622439964)) (node (lf 10805715085) (lf 105015911276699) (lf 9372026984762365821102) (lf 8855464075059188760628)) (node (lf 1677893641) (lf 8634058124478159274122) (lf 3457353) (lf 125358956118106)) (node (lf 88521223381137) (lf 122610110882003) (lf 15704612970) (lf 1080987063925211232))) (node (node (node (lf 92919001325701) (lf 118757591121946) (lf 92919001325701) (lf 92919001325701)) (lf 132503030833297) (lf 128108608413863) (lf 11275272232)) (node (lf 12013756563) (lf 1144019321196298414) (lf 1859795) (lf 918834387595395126)) (node (lf 972865490711117960) (lf 14027448519) (lf 3391859) (lf 15436021862)) (node (lf 1368103) (lf 1008925627905638552) (lf 1080992562758418538) (lf 5903633718300100444168))) (node (node (node (lf 95118293082253) (lf 127554489450534) (lf 95118293082253) (lf 95118293082253)) (lf 6863008549520194945170) (lf 131407411765419) (lf 131952938975276)) (node (lf 99516071190661) (lf 1630279) (lf 25233924214) (lf 8634112156672061128762)) (node (lf 8043618172539877081226) (lf 132506252353741) (lf 10201686040) (lf 131949449314376)) (node (lf 128104984289447) (lf 123710025195735) (lf 116558433779736) (lf 1044931879700398088)))) (node (node (node (node (lf 1204359) (lf 972862191302819852) (lf 1204359) (lf 1204359)) (lf 1417261) (lf 15101321433) (lf 125354795368476)) (node (lf 1302663) (lf 3691421737) (lf 132507192090855) (lf 1080962874132201524)) (node (lf 118209782145171) (lf 120410416455883) (lf 3490077) (lf 119860995244116)) (node (lf 14966579355) (lf 14698569875) (lf 14228185172) (lf 8634085149367948017748))) (node (node (node (lf 10000375941) (lf 1044926383081701398) (lf 10000375941) (lf 10000375941)) (lf 16040468655) (lf 15772442819) (lf 94569274638376)) (node (lf 11879456905) (lf 104466155454618) (lf 132507192074449) (lf 8855491096656953032756)) (node (lf 119307280507029) (lf 42336231399437) (lf 3359063) (lf 125359358771296)) (node (lf 725166411895472272) (lf 9076798002144061571270) (lf 1138808) (lf 1080990362460094566))) (node (node (node (lf 1138699) (lf 127557845598234) (lf 1138699) (lf 1138699)) (lf 1080961229026295952) (lf 8781695141208057757862) (lf 8855491090059883266088)) (node (lf 46731190542357) (lf 1597507) (lf 2023543) (lf 1144046258962169910)) (node (lf 102815008792731) (lf 16040714443) (lf 3375481) (lf 17047568490)) (node (lf 100617059377319) (lf 1558297154224275530) (lf 85772107743256) (lf 972859992011096072))) (node (node (node (lf 112710479093893) (lf 891817184522174526) (lf 112710479093893) (lf 112710479093893)) (lf 1482930) (lf 130857655943338) (lf 8855355984270085161004)) (node (lf 117108525670533) (lf 127008023044291) (lf 140203773386943) (lf 1144042960695672890)) (node (lf 1279039888305635348) (lf 1008921229322190992) (lf 11275395112) (lf 8412697194487219961932)) (node (lf 127555161366694) (lf 122610245099727) (lf 126454038577176) (lf 972881982243979272)))) (node (node (node (node (lf 1335435) (lf 972874285930905612) (lf 1335435) (lf 1335435)) (lf 26941055082509) (lf 15101272225) (lf 17046929436)) (node (lf 1695903) (lf 3557105689) (lf 140203773485287) (lf 954862085102796852)) (node (lf 7896026202252887867526) (lf 129207314784459) (lf 3260711) (lf 131955623329876)) (node (lf 8191210140627843104918) (lf 186922681532436) (lf 14630838362) (lf 1144039663905570900))) (node (node (node (lf 319495) (lf 936831191234412566) (lf 319495) (lf 319495)) (lf 12819226791) (lf 15571132642) (lf 112161460944936)) (node (lf 14027202705) (lf 34638576148527) (lf 16175145137) (lf 1144046258827952180)) (node (lf 88520954912905) (lf 114362968260748) (lf 3375457) (lf 17047486560)) (node (lf 1008894837687255184) (lf 9076798002144061472918) (lf 1053954472319729740) (lf 6272523563778688778248))) (node (node (node (lf 1155211) (lf 127557845647392) (lf 1155211) (lf 1155211)) (lf 12550840499) (lf 132506789404901) (lf 100067101294636)) (node (lf 99516071190675) (lf 14161633475) (lf 7986798679) (lf 131953878499386)) (node (lf 120409073885339) (lf 1712209) (lf 3473785) (lf 112158239719496)) (node (lf 127005875298467) (lf 122060489244874) (lf 94568200896536) (lf 7674566185375712411656))) (node (node (node (lf 7526974222789667537028) (lf 127556636950596) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 1499191) (lf 876645) (lf 12080185396)) (node (lf 7822122132367603810436) (lf 1035945575395639430) (lf 1974497) (lf 15704342600)) (node (lf 720662262378037388) (lf 1728595) (lf 11543863340) (lf 8634103159368411021388)) (node (lf 1400875) (lf 140202699612319) (lf 17046896664) (lf 127552476184584)))) (node (node (node (node (lf 1597603) (lf 5903633724897170210836) (lf 1597603) (lf 1597603)) (lf 11611226252) (lf 7181492323) (lf 8855392004271011168284)) (node (lf 2214731789) (lf 1414164371814629418) (lf 140203773485231) (lf 8412724202890844700724)) (node (lf 1677910037) (lf 129207314768067) (lf 3506491) (lf 128657222615126)) (node (lf 53328528777233) (lf 118761551708308) (lf 15301927012) (lf 8412724221582542372950))) (node (node (node (lf 1630343) (lf 972865490777276442) (lf 1630343) (lf 1630343)) (lf 132503030849709) (lf 13208400242012121219110) (lf 125355600674856)) (node (lf 10403094675) (lf 140200551866527) (lf 1666396739890462770) (lf 128655075131446)) (node (lf 720660063086346376) (lf 5302214727) (lf 3514795) (lf 15301804132)) (node (lf 12013887651) (lf 123709622509721) (lf 139653010219104) (lf 7674476113383164837896))) (node (node (node (lf 1155085) (lf 15571025956) (lf 1155085) (lf 1155085)) (lf 12282388643) (lf 131957033582820) (lf 123156845821996)) (node (lf 117110136283283) (lf 55530505183301) (lf 16577781975) (lf 8412724206189379584058)) (node (lf 6862900449933387776138) (lf 62128917192781) (lf 3416479) (lf 125352379449416)) (node (lf 1384489) (lf 999919527894007962) (lf 100065759117336) (lf 972868788104249352))) (node (node (node (lf 1187979) (lf 972891882009526342) (lf 1187979) (lf 1187979)) (lf 105015642841255) (lf 925773) (lf 119858847760436)) (node (lf 7822230220957885309060) (lf 40136939708425) (lf 3178761) (lf 116561923440716)) (node (lf 87971467526284) (lf 14430150867) (lf 12214951990) (lf 8855491109851092566092)) (node (lf 129204361732267) (lf 8265145767599913156766) (lf 1053925883742339096) (lf 972891877848776712))))) (node (node (node (node (node (lf 1204357) (lf 7674521151578461880332) (lf 1204357) (lf 1204357)) (lf 8633859947400709554314) (lf 193520556818512) (lf 810733702887145500)) (node (node (lf 1302667) (lf 1044957173300052048) (lf 1302667) (lf 1302667)) (lf 1107986125593821334) (lf 1957999) (lf 131953475846196)) (node (lf 100615985504407) (lf 1663051) (lf 3277079) (lf 131955086458956)) (node (lf 14966595743) (lf 14430134467) (lf 1105992) (lf 8855401042256591503444))) (node (node (node (lf 4630618117) (lf 6272586621870053474326) (lf 4630618117) (lf 4630618117)) (lf 11879702699) (lf 15772475619) (lf 1144037461124186140)) (node (lf 11879456909) (lf 105015911211163) (lf 9372026984762097385646) (lf 1026919679140855860)) (node (lf 2214797321) (lf 1679437) (lf 3375445) (lf 128657491050586)) (node (lf 123705863938201) (lf 119311441748167) (lf 16107233392) (lf 8855491123045232099428))) (node (node (node (lf 92919001391241) (lf 127553684144154) (lf 92919001391241) (lf 92919001391241)) (lf 132503030800529) (lf 131407143297191) (lf 17047027752)) (node (lf 7748434236364146507923) (lf 1144019321196298398) (lf 1859763) (lf 8486466144289054965814)) (node (lf 1269787) (lf 16040730831) (lf 3506547) (lf 17047535718)) (node (lf 88858040197222780681601030) (lf 119311374647448) (lf 17046790264) (lf 675614715459846152))) (node (node (node (lf 112710479126669) (lf 127557845696550) (lf 112710479126669) (lf 112710479126669)) (lf 3557187621) (lf 129207851638955) (lf 11543707692)) (node (lf 117108257235077) (lf 56630687899719) (lf 17114783983) (lf 1144040761672384570)) (node (lf 1286173) (lf 123709085556881) (lf 819740903416971292) (lf 954875279242330188)) (node (lf 128104447402121) (lf 140202833862875) (lf 117657945423896) (lf 855758700554993672)))) (node (node (node (node (lf 1335431) (lf 118756651335692) (lf 1335431) (lf 1335431)) (lf 26941055131685) (lf 123710025179297) (lf 128653330300956)) (node (lf 1433735) (lf 8120623157) (lf 132507192090831) (lf 8043735278220454035508)) (node (lf 118209782210711) (lf 129206509478091) (lf 3244321) (lf 125358553464916)) (node (lf 12819095703) (lf 8043744303020015894674) (lf 14228217940) (lf 8855446078252865290324))) (node (node (node (lf 81373256810629) (lf 972881983183503382) (lf 81373256810629) (lf 81373256810629)) (lf 11745452199) (lf 15772442787) (lf 98967321215016)) (node (lf 14026940553) (lf 104466155389082) (lf 16175194321) (lf 1053941276905127988)) (node (lf 88520954929289) (lf 44535388872717) (lf 3359067) (lf 128657893703776)) (node (lf 1008894837821505688) (lf 8191327264458147414166) (lf 2080903) (lf 1080992561483350122))) (node (node (node (lf 106507) (lf 1071975468905644058) (lf 106507) (lf 106507)) (lf 1466419) (lf 9076843046387410583718) (lf 1144042959487713320)) (node (lf 46732801155093) (lf 13624729795) (lf 8121147495) (lf 112162668904506)) (node (lf 120407194837147) (lf 14966972615) (lf 3408249) (lf 16107110512)) (node (lf 127005338443943) (lf 1558297154224275482) (lf 8043483061248158040088) (lf 972862191034384392))) (node (node (node (lf 112711552835717) (lf 936853181466968126) (lf 112711552835717) (lf 112711552835717)) (lf 12148162708) (lf 129207784521898) (lf 918828890037256236)) (node (lf 117110136348821) (lf 127008023109831) (lf 1148553160883421374) (lf 13690830920)) (node (lf 1279039888305635340) (lf 1080978823360118928) (lf 11275427880) (lf 981896877006602316)) (node (lf 127554691580040) (lf 140202699612375) (lf 128653061865496) (lf 909801896486141960)))) (node (node (node (node (lf 1597579) (lf 972881982512414732) (lf 1597579) (lf 1597579)) (lf 97318390292621) (lf 15101206689) (lf 918820093944234012)) (node (lf 1695919) (lf 8120606761) (lf 131407411994831) (lf 1144030865664933940)) (node (lf 7896026205551489900678) (lf 120410416439491) (lf 3359035) (lf 17047388244)) (node (lf 1318945) (lf 119311307530389) (lf 14630871130) (lf 1053958869091172436))) (node (node (node (lf 1122439) (lf 7674737329858134196246) (lf 1122439) (lf 1122439)) (lf 16040452263) (lf 1876194) (lf 116559507521576)) (node (lf 7674638256168252833928) (lf 34638576148511) (lf 16174948529) (lf 12214403126)) (node (lf 119307817394325) (lf 114362968260748) (lf 3408225) (lf 126459138850916)) (node (lf 2617548835) (lf 9076798001593970114710) (lf 1080976070084001868) (lf 6493884492663606050824))) (node (node (node (lf 1269899) (lf 118758664650788) (lf 1269899) (lf 1269899)) (lf 12148170915) (lf 128108608659625) (lf 11543314476)) (node (lf 117108257235091) (lf 15235375299) (lf 17114783975) (lf 918836586618650682)) (node (lf 120407194820755) (lf 62128917192783) (lf 3506553) (lf 116556286296136)) (node (lf 6715398561535624495238) (lf 122060489244826) (lf 98966247473176) (lf 972865489569316872))) (node (node (node (lf 7527046280383705464964) (lf 118761215098948) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 4228309031) (lf 876621) (lf 112162266251316)) (node (lf 7822230220957885309074) (lf 1035945575865442438) (lf 17047617760) (lf 16107044936)) (node (lf 87971467575444) (lf 5839167571) (lf 12080701492) (lf 8855464088253328293964)) (node (lf 58827831877675) (lf 140202699579599) (lf 918817894920978456) (lf 972886380290555912)))) (node (node (node (node (lf 7158066364012550996100) (lf 972862191839690772) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 11812577420) (lf 15504023779) (lf 954848890963263516)) (node (lf 5435957261) (lf 1414164371814629402) (lf 140203773452495) (lf 8634085131775761973300)) (node (lf 2214797335) (lf 8043708269824413548682) (lf 3522875) (lf 131955757547606)) (node (lf 10625473221738958618640) (lf 14295908500) (lf 15301959780) (lf 1053959968602800214))) (node (node (node (lf 1122313) (lf 972868789312208922) (lf 1122313) (lf 1122313)) (lf 132503030849705) (lf 13208400238163494748198) (lf 126455112319016)) (node (lf 12013707411) (lf 140200551833775) (lf 2023651) (lf 131953610063926)) (node (lf 7969714099905612644488) (lf 6375989323) (lf 3457383) (lf 17047519332)) (node (lf 15235113123) (lf 123709622493337) (lf 1053967666190827620) (lf 5534689829625983565832))) (node (node (node (lf 42334217805837) (lf 972874287675736102) (lf 42334217805837) (lf 42334217805837)) (lf 12282388627) (lf 128108541542568) (lf 125355869110316)) (node (lf 86321931657349) (lf 55531042054213) (lf 16577781943) (lf 8634085135074296856634)) (node (lf 8043492070650799079562) (lf 62128917192777) (lf 3383707) (lf 139653278367816)) (node (lf 3288670247) (lf 1826911) (lf 819738703118647320) (lf 1044926382142177288))) (node (node (node (lf 1187975) (lf 1044949476047454278) (lf 1187975) (lf 1187975)) (lf 135801968320663) (lf 925741) (lf 123157382692916)) (node (lf 1237015) (lf 44535120453641) (lf 3227913) (lf 117661435084876)) (node (lf 2080595991) (lf 14698586323) (lf 139650191679542) (lf 1080976068808933452)) (node (lf 102815948431523) (lf 9371954918371161194654) (lf 92369446043676) (lf 1044949471886704648))))))
set_option maxRecDepth 524288 in
private def p14527 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xcb441a414b87be0f62055c05b00aa0ce204dc3930a56067a03dc0e904e5013602d805506ca0cda020c379072500c602d805706fe0f6a010c0210b59008e02d805908e611f423d85b50aa616ca010c08700260444010812d04e624ba010c087002604640508597010e0084496858301120b0c011814b010e01f40d882b4804715ac00980870222046c02c8057029205ac42088430156089415b808900b60154026801500ae207c425880d0f9e0a4413b80230062026c020883f09fa076c1a0807b109e0cf42238848856b159c0a4816b80aa015c40f883d02d62032010c08701120b0c010419d86e20cda010c0210b3613cc2d8414b89e615fa010c013010e04440958515019204644968583125e03a42be80a10042165a050c05b00ae140a010c11b00b60154026805701420ad415b856b0292163c2b085b1107a1f3c425880d06f213c4148819d004201041c985a909fa14a403d833f0a6e0d5c20340a180aa24cc0a58851102e1fb414880a09267015c421493180aa015c0d38178925f15f41478578925b015402b892b0a2a05ea495c05500ae05e2494c4fb0725249e02a805702f5249611781bb03b106f60de81bf099510261e683e10a6214dc204440f881e100a19fc053067e01ea491c0e504e524860c582a702b92186058818501311f961a882f68fbf1f7c3f281e110c11f7e0ef81e30fbd247e1c288e6915f0ee41be88ae923b111c0ed491b80b208c404c49198852245e26f84ca922b0624061811892270ea4488c34f05ed241e1a48906921f01c40be482b84f220aa486c3770725242e1c283d681fb02f40ae40f781fa001c07b490986fe0e62483c2cf05e52416038821e9207131c21b490184aa0ac247fc37f073d23f6038815502f523ee08588f989c20eda47bc25311e123d6270828491e70df41cd4315862a0f6a478c4e102160a12477c42108d123b618a83d491d714dc20348e989c2042c1dd83b091cf05541eb48e584620b22471c0ed073d23862128423003d237e1c980c902fa0cec0cb8355081514161bf83d4835308f428241a38352068c04c48dd81a205c246dc2a10a2e142246cc20308d5235e10182aa91ab094415048d381de09ca468c37907a1233e26c84ee8683014c1a0807a80c7109c2344027804e018a466c02900e90fb61f6838507a9232e0c480c302b923261c283e507a922fe21788be85a30b4c16884ca897b12f414e48c7868a0bca462c37d0731230e129826c83230644088455d884210ca2adc18703611566165825b0561152607a80fd017e09b22a3c4a7094a150e213846e8a7b02b42a0448f891e0262290c0bb0231028601081690141141e1a984ed0a0d147e128829c897b147c25e45078472129a0dcc0bb0221040e13d81b90a0e040a144c0a300950a0614084c30511018e0278062879f00dc1e74041806201020e3c035038d018602780608a171574285407b8ab201ea28fc5210a3d14ee29e853a8a6714f4299452b8a7a14aa286c53d0a1914fe2a1853e8a4b150c29245118ab6144225ec5490979067e2a384bc81430284018819e837300d40dc4103817200cc0814895815e225203cc05500f101de02a807683af00ec0eb432180b60c82191c05b0645076e01d81da83b300ec0ec420b80b2082a102c0590409081e02c820691230164448420980b20822179c03d05e5044601c8110822f00e408b41198072046203ac05500e901ce02a8072822b00e408a41138072044a0afc05702bd057602b815c82c7015c0b142f5807a0bd217bc03d05ed0bc601e82f0825f0b3c097488980762222460c029014615020cfc19f008114560c180390252145245fc42d003d22f60d384f68aa7108423742f9807a0be22a5c4010806140e1c283da809700dc02544f9820a031a1e7c4590095012601b83bd0091000600084f90a05018e1e780628447103c1d941b9844606e22a2c059044e0262282c24501310c9602d83248a0300ec114809889f3152c27c407b8a0a01ea27fc55d0a8a12f21e7c50100f5067e27f819e86f70dec1f083ce8a33157428c44fb89f614aa298c55d0a6115462a985508a53157429448bb839a0a0a2afc1d1050505ce05281728a1f0d1c04c44ff8a1e152c27f45178abe145a209c0b3082606ca280c5050ab2140245cc05b02ff0d0c04c417380aa05cc45c410382fe040a2a0c0370091058602b81608a2b02ec08845078a0e150428a4235846a0a1a0b2c05702c906e60dc81c682cb030c0b248b9805a01ca163c05702c90b161638093058922de1af837289f713ec2ab48b582160a1a459c4cf09c914e629c851691630384129826e915f03bc1cd48ad84aa09ba455c37d077622a6071839a914f14cc29e851c914b149c297c55f0a5d14e62af854c8a5b157c296437389ca101c2a885530a710dae1b5808506e5228e1bb8390863f0b3c18f48a180b60d241678324913f02ec079489d84aa09b244dc08b0122007a097c03d06920bc2055c0ab030604bc0d64899897e13141d84897815600dc09d8048836b04dc1e541af836a02040d743ff812606c21dac0b104950c7e02d8349063d0ebe1da84c1075d0fee1ff809507f522561a2837091271324136489183760812447c4c909820744143488d86ce0cea445c3810706007a444c1bb045e076a1e6c3e106f60f323b9c35b06be1dca181c2e70605) (q (ReplayFast.packedGroup 6 0x234438f814709d2233c15d87c089d313a429b87c1851e1afa3c8c7350c811e2e05983708e6b11cc3a7472b8c821b8623986868d43135c224845309de115c15d81d68c831c4c3078685060e1d2c068872706f20e4c293852f11a2051c32082bb0b8519060ff81fb0a6e170a313c34d09491896425869c8b7702d4126440f85720a1208ec003081e0d341858363012a0214048811d042e0cea08ec1ff03f6228402d84b909e213d40d8833b00de007c2dd843708aa116c26284bf05121a2c08e82cb0afe0f040b7c7350e461cac3a386fb05ce0f84440411d84c60ab40b780c3076e04722bfc389021a23e21abc57f03f602641ab81830f820ab22bfc369067510161488640823b04f41e4811d0bca173420285e8896712cc19d4545896610ca207c003064a0b5c31343d389e216e409fc4f10e99000e186800300e2103c312814f0d4201c410f830d00e2103c312814f07a6054c007813f044e151410580b1015a002448780f909ee15fc0de46a1801e01c410f888d0a8918960bd817907ae0e3410f800f044e02c410585450012068407c457f89b6136448a83c10285003e007808f0415111e1b8859a881f04fc038830d00b605540bc83d709920ab420785a308e6169a207c40f043d04fe038830d0622016c2238625088e01c40bd817907ae030427a857f001204fc06f820b012606ca2bfc6db01f206842bf4625829e16f42bfc00f0352087a223c07103f6055447e891f02f20f5c0608447098213242bf82ad09e20d5c0c2803b0c491a5e173843a8007000c1eb84c50d421a5c21b85b88d2f0f5c26284f10d2d1b7e16f88a28d43000c1eb86a10e991b7617884528db7082c047801e8d43131427884370d3b1d2423d8738897b1b4c38e87390e82094426a841b09791a5e21b884a8c4f13c421b85ba8c4b0a1c16540038006188e27a85cb89e617263a684730ea1056e14782810d79055e0ad806902ad1676279868a8aff01a409f44b7830202620abc5cb067504fe122821e8007055c001830d054e0cec1b884b7043d000e19d830d00b616742e5800302de01fc01c803706e212cc42084330f8a0f0409f857f0ac5167619d830d0b3a17241b845ff852e17fa304c74b052e19022cec30d00b60da42ce45cb82b6172605a821e8b7b082c113821e8b771d342dcc4750e7d101606884048a871cf4286c28f0d7514260dd822f0415119e00480070416024c0ae42a781060204105801902b905be05e80fa82af0f4c0a3830d062207d402d805d066201bc034828b02ae14340ad816f086e131c25f8467046613bc35086270f222374284851711aa1b820b7c543054e05bc2dc84750c4516e646e850908ea145c46a86dc8a871a7423a869e8a1b16e423985bb09e216f2153c78b08ea1e320b7c62510861b7a0adc1fb02b202620abc05b051601741e9814703ea055c0ad88cb054e10e421b84c7097e119c049823301fa13bc34b8713036205bc1b2c4730e2905be22d804b027a1b6c12882a10a3a1434304816f03361792153c71308ea1c3a145c2311242062c006809882b7016c0ad81ff0b1a007a0abc3d3109210e421b84c7097e107c0ab82a71196119c0498231046608bc07e84ef051606c427b845b00960d941e0813d023a101406885d10b920a442e544059042208c2028824854f10e421b841f037e12fc02d815b054e056407d801f0362150c25184ef09ed150e01c803708b604f42a14157837e12fc26383d300b615dc00f815b02ae119c48d823309de1a2a424c05d10921a92425c47308ea1cea424c14703ea016c2ce884908ea1b44421860c9093183c369884381a2094446d81708b3b07ec0ac80990b3a11d42d146ad8e96170e14786bc8b831ebc23d87a88b7f16fc23984750b8116fe2df847b0b851a9634584f10d471ab435184730d491ab623d84750d5921060c081b0907f0eec46247d386aa1f4a3dec7bd1105103e1158860830f061c20744478306111a41ec23712390a260148288903f08bc448481d88b20bca401c1551005205e12d82828f87131c22747a789920a1a251c34d04661194251477d87de242a3bac7c30efa11f423d87748efb1f0c3d384810ef91f0e239847708ea1dda08ec1250f9a04743e147d385fe1f4a406c67505321782403c0a31199200e1bf83d68ff7063407e45138856007a233c1bd0996119c1054511885a0c4c23441c7840608620e1c1b7038e070c28885128fdb0de41c847d5832e102a3e9c875060221fa3e7c7d10faa0bec3e947cb85f61f2a3e2c03d0072131425f83b689f713ec27247c189860eda3dec2fd10f50cb63fd832d0f7914b60aa852c8acf136c2b347bf8a9e14a41ca45b5898a12fc1d945b388c61184228c41f086d113622884bf089916a61be839e8b3701c419d457f811a01fc08d81b3007200dc092857f0246163e08f87be8aff00e409280370afb1f1408e87c0824b049c09281211039159e01d80390576096c1454561920609b22a1c5630ada0a542bb4537841614b612d82ac88e3109c2384503892e109c22444fd870e0b5c26544478252044a1ecc03b03b2005404c43a3821613841b2c38507aa241c1db4357830a246a1a0c30f066d0cfe19d84110731086e038821a867b016c02c8542856f032413942b580aa016410e42258a5a0e8a0cfc05b00ae0f620b5c16b100e0ca4401416b8656) (ReplayFast.packedGroup 6 0xe7c096828104ca132c27184b308990a2e04180850b91046627885b90231056e02d81bf05ae1b6a08cc0f30252003c28e84f111ca14bc28486b10516130426487b1050604640ad428b801e04a427886b102de03cc1e4852f0a3a1f1428481371142016c153844d05520c9436d8085037e0f3c22984df02321d2c145813c8553228416b8453073e137c145874a854f0f243e28307055206f426687b109ca153c29882a70e5d0aa6284820b044e12e41cf845f027207aa079c00f025214bc0b783bb026e03cc2d441f989ba114a0b7c00f025214742978509026e004402d88c502de0e6426084c9111607e427982c9050604641c9416f855205bc27b42a982de231400781290f8a142445081f507320dd426084c509de114c159884b097a1a120b7c8c5001e04a43e28509114213c41cc84c1098a114c27a816e851714840ad4129801e01fc008813703fe01c40ab805b11160e7c071833f02520f220fdc2990bd104a6007807f002204dc0ff80710b360d0c192805b11160cfc0948371016605e415484fd09b213da0abc05b059504a603881ff00b6004409b888b03f622842cd834306d202640a6835702f101fe311800f00fe07fc02d8011026e222c1cc815702520e7a0abc05b002204dc445839f073222841dd815701760edc25f843682530f2406b812880ff0c2c145830b03fe016c0078011026e222c03f884a861704fc34e42cb91160e6209bc00b00de02f61928343067501fe00781fb00fe13c4204813f073202f400881370036098c19282ad012a0b2c1e480d709f104de23a868103fe07ec02d801f07920c2c1cf8137025a04e422381950572150a223c099035201a41b480b6817b0eec05e81568813002c037832506c60cea0abc0f3073d02f6450801b04c615fc19282ad012a0b2a03fc1ff001e004402d807f1116003c03f81ff0022016c0ab80bc851713cc2dc40bd817a0a2c42540bd8516003c05e84f30e9902f603f82a903fe004402d84f7073e02f400f82d70996136c3568684854f1c9c1e6871c8517003c03f801107a607fc02d8157873e02f4094c6b5003d01fe003800b02be0254192400f80b60dfc188830d07ae01fc00780f900e2054c0a788e302ae1b6a07cc37f07ae04a41bf83d700fe232c02d830d054e0a2c23380f90a120c4436d81bf086e0e4e345840908ea0e4c3a9440982b61ec21c9c2810a1903e61bf83d700fe0c3402d80f9029e13cc27883930416020c223439380e2003c0abc1f9043e026405a859a81f30dfc1eb807f028e0c4423384f101f204a605e839e81f307d402d86db037e06f421b84db09ae1a9408e862901f1047639a85c081f31b4c3a088d50a7222ca03fc30d00b6055c03f85ae812316ac147857a80ff01fc01d803709e213cc2df83710676085c21c81eb0b65000e00188a1023a01c404885370a3a14bc163817b02f2065c07c81a7026e04a41d783930a6a0c1c38684730f0e10243c74535860e1e343c484090f090e4e038851d0a5e0b1c0bd817901f2069c2a8839309ed03e607c821f0012089c105452f8032006c10580970649147604980950b91146e0c582c88a2f14c447543938f8a142403888a109e60e4c28b884b0f2a146c1bc84730e861474398451787261f14279850900e2228434e87950e4e0de4397851d0e810e4e39a87c509e607d418387a10dd61e8c3d785170a6a1d8c1af87d50725145e2978517079a147c3cf82b3119d15462ce84f70d461a243e2850900e222843ca867d06f219fc28e86828a670a5c32344bb89e21d4a048c11d000614dc04843d185321792048c09107a214cc2dc44a3853217d21e8c55101220f4425184bb0a6618a623a850c8aa31cd4048439386f201c448781790192051c1c988a511a10246389874d0e4e0de43a58071094612ec279872f09ce139426986bc8023004404845378006047421983d28a67166c1a1872a894707ec038805b069a128c19284d70022006c00582d505ae166c29982a9099514ce0bd817901f202cc293c1a101310f4635283d1086614dc358409181220c92219c0710b3612cc1a1843287a31a940ff81fb07a2149c27886e089770aec25d452789e601c445086990d221abc34f83790b360d0c19282d70d421aa428ec8b309cf153c2ab85290a76237a1e8c4f109e601c41a684e709460c9420f82d50996166c1548371016605e208ec003023a1f0431483d10a3607d4183852708e61b540a488d50a3a14cc46887148a3711cc39443d1800604743e086290c820f44315862907a207d418386ed0292235428e853311a21e621e8c3d10c1d12ee26d84ee87a31f1428488a103ea0c1c36c814911aa146c28e85510a6623441e887970976139236cc6e90db21bac1bc80d1072614ac2ab88b308f61b94371879589ae107c229464180061c9a314c64109e2209423a87950c8213c441284750e4a18a418381f508ea208c368482589e21e6439381f50c1e0c1c36988238292234445388d48f8b0d3411985c88f83000c08e86410d491e4626b84528c83190404b872b864a1ad616b84368c83082c0df843688670c9416b84328b93082c00e832486cb0ef41d6411d823a000c1b285c88a6f11cc35a44e9850a0624061815e86cb19041b2864109d2149e239861089d31904239872b0f2213cc0ff81fb01a20c1c398872906f20e4c293852f079a))) (q (ReplayFast.packedGroup 6 0x7b2059c18100ae02cc0bf43078b5616bc2bb85910cae166401d803909a20a3c2bd85670502190414385810566132432e85a709ca153c28c853104a2147c0a381f508e6168c235846f09da0c1c1e683d70b29197627885ae8cb7109c46c46578cae16aa1bdc37b0ac5195e2bb828f0af6136c2d7437b853215da14fc14906f50946128829e8c8b0bf443c4641807600e431dc4c7097e0a1a101c92909c904b646c8203025918e603883388c6f090c0f9463584b209ba1cdc3bf073518ce18683d48c5f020c04284a48c57024c04a84a48c5301c4259462380ae016c1ed46098f7a2002300c907118e0cca2ffc51b0509152e08683b302a20ec20cfc05700b6021c2a5819e8bd3041414345e588b610d22f0c4df03a204da051c0a300ed175644b817c8ae702040d285728ba707240e045c983260b221f6c3d507b60fb40c6809882b3137c22740a582b202921c1c37f07060b1a052c88b014a007a249c48d0926082a0a7c181058d0286050814f003d170e12d8406852b087410f823d0415088611082948b8319d414b863284cb099433b459d82fa05e406c859c8b7f0e041cf45b9891a11aa2d4c48508f21c122cec057003d0ac602b8059056115ce163817887e3064c156428d851a21a440a821310b10a36146820f042a204a146c80f0422215a0d9c0e10365092603e80890491054e0a9828c871b089c10241138312044a1a8c6b705261782190c189018604420c7c2870506063c08942218442175c14d862e82a30d3c179414f871a054c0a7835107b5053e1ea83d70642054c44d41318132036e1f8814f07ad02961d780db02a2031c0bb8131014915c626f84fb099515b633d82970c71081e10386788abf020c04082c88ab311bc24882048aa3036400f454d84ae096400f44fb84ba1532047c03b011e13ea2a6c25f003d1026204867e8a1b143434543af9116007c06d839a848f042c12383af070e0bca2a2c071066d14e608582808a6f0384139453589920a0a299c5f50ea60a64345452f8332139214ac6890c8a0a542f94527821e23e2060c0bf0182132a290c085012a06ca28ec1a50a4d145e0c282c88a2714cc345422185320882204c4090e6512ee1ac84ba8a1b14cc3a944fb807202341648280851b0e341eb426384c60a3225dc2db10ed0aa6210843684c7098c15444b586e20cea251c4dd0895122641a87c705fe20c21d6c3b303220eb21abc35709c910ce26986cc801f003c219415582aa0f6a233c5c30d091136171844c857b122434b414d857a0534156444d85be1d521b0c36706c20262223c50d0d0110f62148512886712d42eb4225844a1532165c2cb0d15101e27088b480db01b40be43e387620ecc1a7840086ab11cc23c866486a30d2c190432789a213ec451432585b6228a191c5550a7e10f2181c41f122d0b5e22b8434851b0a3434442ab901a1be2146c2630d820a343224263852e0a3c3184221852e174a103c2970c6d06a61a58402833b015402d807d011606720ccc4d3099e1b2a0b8c37b07c2145a052c0a5055a06140bb416d88ce0e7a0b3c07d010e06cc495415984c2098c00f40a582ee05ec05281b2817b02f419c415785760a1209fc4df0abd04de227844b06a20bc2094c467073103e612d82bb055903ce3a4847f0cc5027608883b680ff0a642f74003827e13c4001407389be10ac2654011805a029c03940038ea613c434584f10005003e14782990bb9000e008800f06460b5403f80030c2a0e7c07184a2801f11d4278800300fe0044007844d025210cc10d8243088d003e306809d001e0f3c2ff407f88ea004428e8167000603e403f8157053214342f580f30706035c1cf412d898e0aaa07cc4f102ce1cfc04ec2d70d6a0cec1928097010a02541038073000e04da008c0110975009e22d8438802304b4001851d03520dfc1cf80c910060f5c186832702b2051c02d84790a42004430086570ae215cc27a86610cba22cc2a785550aae142c292853b02e205b4147805d033602740cc8655067617541d1835506d2196c203809907c60c0c11080268023000c1bf880307ae0c340ac805b01f20f3c00882970ad91486186800306fe0f5c0ac805b0aee194c00780108a3b11dc27ec4f10e15138e14c85ea899b137426544bd89e21cfa157c475055d12d61498672888f0a5c31e4207888e081a16bc343064a0b5c2a244b38486087a001c4f10005111e2128436851701c410e415f83a2111a001c74d0516000c22640f384b60ac4079815e855f11e432f413782be04dc157443b8aaa14fc21d4467898a10da22fc4df050d115604981ac848f138408583b0847f091c11f8098889b11e4334444789be205a209c47708ea1c0a204c2970c750f4e3048684879f090c10c4393815201d21abc4d10e450b2e14786c2855319cc148862e854f07cc403821e851711dc3854265852e18d20d4c41f08aa10d20b7c4750e99056e12d891880070f4c0018157843212d421c413782be1562096c4f10b7103ce12d82b9055500460d48218801f000c0078137025214bc0ad84370006003c094851d0a5e0b1c09b80f300e205ec0bc80e30022104c2cd40118022055c00e83250686166a079c00301e6189208cc4d9099503ce27a8129001e147427888e502de0a2c09b852f02b61f1428488a101e606c41e4811906860cc4192801d05aa) (q (ReplayFast.packedGroup 6 0xe2e006838a846b003411a4131801a04c211fc00d047d0d3e006834e887b003421e4193801a064a247c00d091d13ee00688b8845b003411644ed801a1aba274c00d0b05113600688e08143003405043ed801a14721f3c00d07d9029600680a487bf00342ce43af801a0eba1bdc00d0a990d8600683608697003427d41a3801a068a04cc00d0131007e006801e8657003444540c381860a1218ac25b057623c2186c47508f61d82183c12f08a502ce0068071121e166c31c80b302f50b8e27882e280cf019c2b942e38de60af623d86f6852b0f5418f855e84a3034410142458eae11343ae423d81ca0f2a0fcc4cb02eb003445f414f892a196a058c2e30de102460a7817c811f0034075855080070034038821d120a08f4122890f02f612dc1b18545061e0d2c186808f052a22b4001408f803207fc0a7403d8162089c126403b86561ee201cc41d057900de03b8174801b00342bb803b007200dc2d5809106f60a0426082b303f200f42c884d109ca153c28c85290b5e159c2c08251028e0f9c2ca81490ad2069c274813d0b1a0324020403d807200ec260803d0b8623ec1f4808e83f300342bb80910c8200e401d84c1050216ac1bd85870cba169c01e8599060e170c47d808f07be13b445b81f9099e1682046c11f0fa10036461857b04da09cc26480c90b56227432e85a7011a003426982930ac614dc03d815d0b1a080c1bc847308fa16542d183150b110c8e20d83228c8b081423544cd899a1ffc322887e846711a423782330375178e11885e2899b1f4c26687f88d6b13c428644b780ae12da358c0810371014e43d888305f62212027c04f00a6202a34ac08707e20b22330c4df0cc10e761c5839c818f0584063466184a60a1222ac6bb0e7a0a4431e416b82d61154402832f107117c614886be8357025c05a40b7808e06ac05b45b58be20a64343442f911207aa152c42f040211aa092c18b054a049201ac5b5113100ce01980351059030601b802b0181181e1c283b0818b0494062808d0622153205ac0b506e1180e26184c7089502f603880bc8ba7080421785d289f3097c27c45fb840210bc0e045f988c215722edc0c502c2062c478457d85e6149a1f5c3eb0af9176600d800b01f516d60a885b48ba31b0c1488646846b022427d84e1046a160a1ddc089059103361dd85f901a21762065c5d10c0e033406586948ba317ec2e880d10bb5173630185cd0532184a26cc47b08e61ce21f7c38507de1df426c88cb0761195e33087088c171cf4271c4e30d01178e26184c90d590bde26384c3099206f428482f70895031606281628717035c073801e86230c441c54585899e1612258c0b50961165e26e859683af13b40eb45b98256182a1b9c42706e516b626e865683130df42dc4165831205921f6c38507d9085610a85ac80e7097403944c189821e9a0d4c5e3035221ca115c4bf098e08aa0c6c0e90319089611284e489d30efc45440f989b603e412d82bb09d10d4e1a984a48d1f04bc19942f585ea220a0d4c1a910f9186634386bf051e1d3a258c347096115c623a84830cc50c6e38b80d10c2904c61f6831b0261157e24a806287470fbc1d1432b8fe20cac3f7445582d620ca21dc009003203d21d9c08308a90e4e173843b11650d3e470843685a300b41c94075805a01d2115c2d105e9064e26e81d1116a14e408585c30992131c1d883b30abe0d3c0c982ed013215c4115804503d5181600e8205041208cc288440f820e096c207448f8922123a138c4c704e1165e21482ed08910eee067861901961a3a067c0cd019e18120d4c5e306021fda093c1270b2d06361dd88f282ab096c4738155031a06a2357c88b073d0a0e26384bf050508b605a822c8a1f119417b422d845a143a258c4b106e11ab60de820a8d53025404083708d4b041c142467789e614ca111c223076d0196032817c8bc7178c3f982ff10ed178e17d82fd0ff916962f1867705321c222cbc7d7024220a22c2c41b087d160e27d88f48afb043c27083b08aeb042c1e0456b805a03ea092c0c502b9048e09281230af9133617f82fb0fe911c61be84cc80bf017c2ba430981c2249a02fc56b0b4a165c2c5858303ee016c02a805900ae017c4088809061205242c242158aca0a642bc419f8116067a109c05b00b211c2108c4c3098e1122107c21504221ecc10787b68423084410987da8d43130c3e142b184b60ac234fc05b00b211ba1f8c05900ae240210ac7b50fb208543f043d589ae109c1f8438b80360e2c0cbc3db032e0f5234ec3110671154e02c805b0aa50d0e229812f08d10cc6187846881530cc4054834306dd1a660ed81ea8c3f11ec23e87688c0f187c06786068947118c2514697884e11aa348c241043d0306060801e82bf0aec0af468987b61fec1ea43f1892a11220c6c18d07e10dce26b84950895028e26883e106e500a601480a28cfb0df447445b987720e620ebc35303ad163e21385b8891b12340314535898214d217bc233041508be1a282f683af08e42524127823e049c3e641bb837a08120cbc18d02b9048e0918197024a163a089c1bb045e075a061c0c30225182e015889e85f30d2416782f88bcf179c0cd860a85af107c16b4673918207aa1f3c3e707ad02ee05d81148cc31ae414786768caf10a4176844e8a3f132426183b0879b130c136417f9112) (ReplayFast.packedGroup 6 0x9be125869883230c840c8890a847f07dc08883cb07c507de0498095040a092c23581f303d6110c2534079855209b413980bf113a095c2b481f702c603c426384c3099213dc119831906260df405d83fb04de08fc03c808309220c94235881f03d501e603c8205079211ba1bec26d0992131c261889d04660c7c13980bf035e140c1be808108e217d21bec11108020df2238c26d04ae131c44e8273017e0c941b6808d099a044425580930c8911be14686590902197a233c45d08ce14721f3c5fd08ee17da0fbc31d0af5067e263831706f5065e188819f003d040618e8196807707dc01d81010ed50c5e189846e81b7036c18b83e686030c0423f847d08f619aa180c3010ce212143bb43018902120c33642ff8a8200ac139408d82420232157c1f3088a07aa028c2ed00a105461e585490016054417984d307610146157805108e10bf628a863502210bee17f82fb05fa0c0443842ff90de1f9c17f886c89a702540dc44898666241c266446d88ea11cc3254467822e07ca226c87b110a0c04400435d8eca1d541ae875a85f71fa417d87ea823f215408f883a884704bc3f288ee862f0c5c04c4413866a1b1401d85de83ef05ac30b86d70cde1dbc0fb8149104d0d662448359082502363e7808d023e104e3e587c8868f016c18981fe84f70dc404583470a2207fa0f1c46b08da016c0ba41e1899a140a0efc1e303be07843f141e38fba078c42f4277882609ec13b882e882720ac43144058fca0b621c2c54904e50d161a280b4824304841ac8488811b0234244435986020bf441b43258a8203c4139430b86d606a217bc4c705b10abe26384290b390a461ac877e851f13841de810b0acd098e12d83110695089e482828b044e1ab20c6c4cf09a21c6a007c18d001e1af20b6c16d086e035c073844c801f003c131828f01aa06341574263831a0a4423c84730c32098c32a429188ea111a147c65b031b0bdc147818d0cc611fc148428f801e0a3c06a82f7831a0c2a148c749004e1012147c18d08cd06961bb84e6831b06941aa81a5031a0a44013862c84e313cc39f41a5801e06940c680d584e2039406a418d9096003c17b8385034a14dc0c684d3001e189427284750a9e167c2948273113a0324072804103fe0c4439241a5851e11cc30c4065834a0192147c325051e11e43294325864a098e13182d7084502c616e80b0870b104c2b0838487ef1bf43f68700870b11dc32b427184e210da192c4750b210bde269832505ee1584272854f0a5209cc06484750a410bde192807b001d035606a82f6864b134c14784e50aaa14fc23a859107ee098c16b802707090a6e19287028397192423d864c801f072c2ee81cb001e0a6c31844398b6610e21d6c3cb075900f6482803d051516f62de821c8c5b11e4316465d85ce10fa007c1cb0d7a072c00782af88f21952007c00f0ac20abc0e586bf08f61aea157c1cb001e0abc211865b88ea1aea2ccc6bb09021ae20e5c5990395190e23b86588b3316642b0800e8c8311dc383459988ea1662312c4f10e2d178e1af877086530fe4194442388b605fa114c243083d045e11481da806f045c48a80bb0102060c01b441f8432087c4448672870b19ec34180390d0d0a4e21b80ab084605b2028c4c9052500d620f8034809f014402742a38546178a098c38502610bde15a834e8073135401c42af855e0bdc16b86248867134c219847b0d9118860e7823b03d50bde22c82f68c3701a434845ab89ba131c2d5837a8c0f09cc13682570c0e152403785f1843e17c410e4607851624142f8c23b041517be44983988bdb08ec0f645eb80161522157c2d7055d17a639f84830cd11676215859c8b5f022434a45ab85da114a1a9c2ed0b450a4e12b8569073d072e14985ee8383072c0e0409d8c560d4c04e45218e322434387400d82f6148400645a78be2190a0ffc37b04d907060ff81c08b43034448644b38c36243431044a5868e1292137c2c5035e06520c5c06b0965049626785a081fb04940c580fd04dd054e06d838502a602722d1c4c904b20eb22b8c26d04e603ac1bd42af8ae20abc39c45a189a2134c363417f848605fc1e7459d8ad209ba2ccc2930bd51656121821f118207ca17bc89d079e0bdc1364591851e1a02225c43d08951636120804703e5162616086a483b324940ec458787da05f21b4c38906d1152e195839a884b04ac2604423884610942b441d983b208a410c43d187a219e21cdc38b07350ae608382b905010da6270854a806b108c01a436386d20d8c04c4583810a02540d842998bda0a6434145818486071a1bec37d076d036e1c280da8af70dfc344410f821e06522bbc107050115a607885688ae70e641cec38107160e82156c42b098a10a41ce40c384b6030c156456981ba007a296c25f0bd1128615d852c893f128424f80988acf0f943034563863a11a2281c2e30df505de171875e82cb069c0bb816502810d2624b84990131018e24b85030692018a0dec1bd04110d461a886f889df12542774551847614f6120809889df144417883d487ff020c1ff43f78a7a1be2197c4d7092a13ba196c085012a06b2194c3f7013100ee0b5812100760cb4194832f0f750246048817a8a9b038c1cf453d8d6e0a3c33a451d83de14f40f640a784320874053824c896f072400f400d801a12da1cec00d0739)))) (q (q (ReplayFast.packedGroup 6 0xafc45d407789e6044408040538d9e1204368404989e20042021c04308fe120c39d40438cca11ec32f403b8be600ec309403785be1c5a010c6a909f5007622e808c8023007427a823f04da004429b80110042131c34f85710016095c01482a908b900a6046851d03b60bfa010c26d002214dc00880210ae20cf411f402184e6002c00b825900420454014801d002203bc01b82eb078e14740e781a3008500de16b802904221a8411b8037094a18bc17f81e0806f00a410886a1046e0044077801704b2008400e8497034600da021c11f0be900de2ae81150a060f1c2fa80d9024d00a6139801108ae03bc0214021913a09b426e801d0022132404180370022007426e805304ae00a42b8802100fa0bfc0f7883d00ed00a6008801d09ba132402982590b2e0bb41a985ad046e0274024855d00510126005801703220c4c20885448053002c1a982ed0992137420881e1081a012412580290d620eda041c62311920f942b882cf06ca054a03bc213001e171a029c01d08ae004445782730087032405f403781c20ef40b2402184ae13242b8800500aa008411183de803b227400881210022014c01b8043003a08fa014c0290ba90076216801d08d209b40bf82cf0421010e008804300a50076005801b003a144408b81e3063a0814041809300ee0542021c45b0a06116439f88d30e2e0b7c15b804280a700dc0298511047d014e0088053006e02bc1698469047d058e26482f6824710a4091405380a608fa0a8c2c7012206cc0bc4053855200dc008815111a60dac22e850300a614dc1e54151885a048e09183cd0891048e1b588d308ae140c1e684530a6e079c1e581a8806f004401b81218ae204461848166806f004401b80af003a0b4c088823f091a054429b8228822308fc15480110a6e044401b801d107a002c28e4111806e110422e40af80b60b3c2b84037806e02bc27b84af066504062b8842d0c0a0c5a057c011006e016c2b88313047d00de0088537006e09b412b84f7079e124c1144037802204041628037015e044208bc42d02a104461a8860901b30c9402940af895a116c28181a905fe09cc13680830102021406c84c9098606ec08880ae806f0044080803706d60d440d482ff04da01f426484c705b215c2080c01111a60f2a01bc0110a6e00dc008805b0ae2007428783cf0ac2234c1e5824b0616140a01bc26d0022016c2b8800b098604042d18037003a04841a682c50df602be08b836b06da12b405786088243119410441178352014c46081e903ce09dc14686548203004446983c50986004402d857111a60b5400d83ac802322742b0801080871d4c38b81990f7e1392008c01100f609cc064804309ea02fe05f850281eb087c40382d1055e0bea021c2730192004403d8923008613dc281873f0ea61c5c00782df068e0e54246852b0aae14ba05fc73f0ea61c5c16f83950a56155c21984e4817702ec05f87928087010c27b8243079e0a9c10f845901bb201c217408d83e6045c0f7404384da131c0468042817f0b6c16f877881770b7416f8766811b17942f4404384da131c26184c9002209cc0728753001e010c154830080f31dcc1ae4043868e08ca01dc19b0e65004600882ff00860e1400882ff118202b410f826d00f213d400884c9118201e4090833f0601004644e8011010e01f40d680210076049c2b2403b80220ad4008807d0112005401d82d7004e09ba01dc011002e022c0028013010e01f40d6812301ea01e41dc82f10042016c02a850301ba023419c836e802301e401d8011017e09cc12a85610a9200b405d85f5024e040420b833a817715842818549005a0c8405d86150e7e1c5c16f8845103205a442940bf84e602fc090c2a9047d02fe03c8121082e02fa090c503007617ac008844d035202fc19680bb103a05cc1d983b5024102fe008803b00f213d405f401180760044139856104aa01e42a4802d08220cec080c73f08f612043c0401180f2105400840bb83060bf2008c2730ac2140c01d80790176040403c8411011a0cec1998011055e241a080c43b04da06e426384f5010207dc11f40bb80f213d4180403b84da13241cc803b04e603c4136825700f213d42b0850308ce105411f862104e60ee405d826d04ae15a412c84c9058a04040b18411081a02340ca82af05d614f201dc5ef04e601e420a803a8243140c0f981eb08ba207c22285f50cd20484107403b80f213d401d40dd89ea01e201dc0f101ba0d3c03c8503077202ec1cb80f101ba09b412b837b08ce0df401d857b059e1044046403b84da130c0de81630822003c3d880bb011a0b3c1578011066e104c01d83e686fb03c40c8830080f316c403c41238042048a1a9c4c306a501e603c823f801e1d4a05fc23f087609b405d81b90986168c0408093017e0abc1374325815e0bfa0edc08303b501e603c824b09ee095611484590c6d092e17f88c1015a087a0c8c25506f618140cf408d811a17d20a8c55908d1048e09185f48203006c08040bf812602041254079835e09cc136889d017e1324261825700f2152401581910796054405d823e82a3152401583ad02a20abc1c6858e832301e41398549005606bc0c880bb078608fe09385f4832301e41398549005622741368257098e130c26480bf0322020408881af064906460d7823f03220c962fa83cb024d) (q (ReplayFast.packedGroup 6 0xefc078809700b2016c043808901160ac42a382c905e20a0c2294097877e03c40e884df055a04fc04b814304b603ac1ce84ca82870b2428b81070285025e04b82390db9050e0e8845f02860596022834a827f074409f853504ba0e6a0b0c0fd02a105561bf831100e60e2c1cf415188ea11ec3a440e18862117427a80e081cf04e41cf40e1831a13942aa853f021e10c422e824302a216c407081c503ce07340e480e708ea055437a40e7805e071c0b0402f80de039c017416186560e640b284bf04fe059c00f838b09f204f42c18187030223b40b041678a220c4c20241658656058c12f810501ae17fc27c41638656007c0fc851106261f940b140e18b62090c0f58047008a05bc0e380e104ba17ea070c32b073204e409985bf050218ec00f80e10a3613e20aac71d0e82106c32e4153858215da0a8c43109e211720a7c7310e2a069438f414588f61a1c09ac6110e3e168438a412d8902169200cc01904ba07240c7412b80e20a2c48281fd0b760cea093c1390276243a092c37f07e618ca091c45d0911037e315822d0c4e1512036c0df00d90486007812c823f12043bd411d811a003408e847b0c310476278808c822f003c19840a78e2e029c4868722822b1a6c34982df0fd9044e37786fd05be0fda087c077021e1c0c23e810f00ee12f439d41118392101a087c48108f613f438341098dfa1bfc06d86ee820307ec33f40fd89b612540e8803c81c3024c11880e081b70b7c1934017802e036a075c42b01d503d600d836881e30e041cc40ed924e161a075c261038103a6132870881cb13441c940dd8942055203fc07f0d09035647d8329019f0afc0e68538810302040ec40cd8c7e0a5c34140c589e2144a061c579052e15ba060c0270a1902fe01185b68177136c15d80c28173242447f838b079102be2d486430cc501de15480af09e201da057c0af08fa11cc38240af8c821d22054c3950fda033c06685ce814f0c6c345409f89e214ca01ac035086d01de03b80270a250276239864e8123001c0768090811f05142ba813c806b042c1de8034811b01dc1654081924a074c053407b917a05f203bc8c3001a00042e8407589a20892030c46d0395014e213849509450036461800c80a3004c00b838e80830b8c30488c7089a0b8a01ec4270685009601e890e801f127424d8098801b13c400680410002003c028811d084e125401284a280a31144006400f801a0104000800f084e125401284370945009624a81130d2d0036006874f004a003600085a7001e0004006847b08a9010627880410e9e00962b080248083010400784d70002109c24a846b02260d0a020c4f10082003c2b0811c808313c4020800d00a10106000800d08aa11ec2d34011890211ec383400d8bf20006461800d002213c416b800100a100a6239874a804b11ec39e401d86c20cda006c89d00021d4c014801d004a003402085370c0d010600084f10081003600e802509e601dc08885370c360032014c8d3003b00a4278801c8093136c2c4401d8002012400e80d500a1007600e826d04ae09cc461856100a5014639e847b0e9d013e04c83290582043a024c00100831d3c23f86668067146c28b8178805b0d6c2f1402b81760912012c0250053230c008402589e200742b084f300020b8c22e836b01761d3c3b98878803b09cc136807b01e21584129825708ba00a2000c09d1186004400782b500021254278826d003a186c279851106f601bc2af830f0969007604e826d0992230c00780110002157c26b814f056a00741b983d500c60a5405782a7048214041fa832f01fa0f5a00ec09d04e609b4461800f002200042af842709ae12540a782b5003a07943c88343063e02bc02884f307de08f42d5401d813a230c007800105ae0ad400884f10a0609b412c8273092a1a5c0fe82a50abe109c26b814f043e02a4016837b017e0454167845303ce06a400e807501020b0c279832f01ea0ff41d5835904f2166200ec8c3001e0044000855f059e13c424a84f30245000604e88c3001e0ad4008820d0202007430d84f300822274136827304ae00ac29b80e503fe0d1c0cf80c5059a22240248217009e11740468135025604e413d803310ba2154433884d103620ec44281b7004a027c0b4806101720002024c0410202117406e402b813a09b412b84c7098609cc00e88c3001e0ad4024808f011a00ac060819f0626085c19c408f8082047a024c09d1186107a020c8c3009100360388905051608ec100800d011e0c4c31c400d801a05f200ec09d1186007429b82290081037604e88c303da222410c404191860074136827301d614dc12b811f0051007604e80dd0486037404e826d04ae131c13981011186003c15a80110082048407281ff022a15441fc81090a3e04e400e4053870a00ac00e4041813a230c007827301ba090403a821d03ea0324136824f0992227408082b5022e048407280e903fe010418e868880830494272854f0a3214a429880530542049c394804102921872093c47d08f6187c3b884b3053e1db2090c09d11860374120826d04ae047c17f808c823f040422e4117918613cc00840dd813a230c10f80dd0431045618c849b08d1040646180ee813b230c04e80ef8552003a070c48f08d5036628d85c907ad02fe0f1805902ea158c00f409d91860124021408389b6) (ReplayFast.packedGroup 6 0xb24141400f8016058427b400b801613d4005800f051e0ef4004818909e6009401b8747116621742a7852908f6024a012c00b09e61bea007c00b09ea003a00ec1cd047607c2007c18d00160024007856d0b8213942a78529019a0b9c00e86df040d00761df80f105e9003e08780ab021e003c00e83570a9e14a415e871708f61b7c38f401d89e6002a00bc36700d2090405b400f805e002400583bf01e2152c0e481ef073210941d0400b802e1ad40058025002e00cc095828b001e02041518406802f002c0338629004a002c4558067056a062c121800909e20074272854f0a52163424081ed022607240478131002e0282033c0250016004427b810b09c20e8c067802104b6055a010c0710042021403380d301d900862cd80210c710196218810905c50106203816503dd002e02086b50015003e478853904ba0762005c041004a043c21880c30b82002423a83d30a1a042c27080810a72101c29684c102a60afc12e800f001601bc10f824d0b7602b404282f30999003e41f810b003e03ec18985110a0e003c47d806900ca225419a4041856a00942708009021e010412184f100d6170c20781c5039a0d8c04a84b880d70024012810f008213c4121810b011e07cc0f68219008a0714284806b012b121c3a384cf064622ca047c1cd0bd901ae152851109d2007c1c4804e8083010427b404f8592172404a857c8083043c2188009004a20fc1d180f90bb61634020806b019e023c0858065008a04ec027809911f615fc1c384b7098102661748600811f244c1d280d480d716341d180f90bb606d409c85d903de07340e48329009e025430088fb0afe13142b581170b79010608580f5008205041ff85830652091a020c5d901f601140204065827a160c3c5812305c5009615a80650d6a0194019806b00e2023c071802480d7063403284e50a9e14a404c806b02890266218806080d701942868065006601ac2e04091803e0cac05c406b89b610c4048806b00d20a2412681ab024501ae035833a8123020410f82190a5a01bc100816280d70ce418780b480cb01ac0488243120a019400483c1016221ea048c06b00ca0634272801100e211ec0a7406b80d6019427880a706ad01ae032818d09ca153c294814480cb026403284f701c6062c1218009028607b2032c09901c6136c2788065002216fc05e837f01ba089a032c09901c623fc04c80e300ca024403580a984ba174a048c25b029a0aec090406b89da01ac0484099821e02641218009005e07cc0f681c90656039c1cc409989ee002426d80a904ba072414381ef0b7204cc1d04049824a098c0418049013102a608780a9005f011401740a9821e136c19580a901f202e40b181508173097c08280d70092031a054c12504c6020c024809900d21a7405c40099186002204fc0db040d002600480c5001210c4231408f8ada102410384d1034a1392030c061052e1a8a019c48101d1002601984f5086211740008009006619dc01fc1d109c20ef408585390b86223c1d883eb07d20eec0c9403380120004087803f00660aac1e883cb05be023c22c8243053203d445984750a9e01fc2948905043e08642c080a900de08042788196811f000409f4033807e043c004809f08b2090c27880df006607140f3861b120a1c5c16f87471166153c2aa85290a7e0e441ca858506ea0324172808f0ab623ea019c0df0012027c22c84f1048600fc2e18539080e0acc127821903ea1c5c16f80330a46149428c8555053a22cc37340df813e13c437d409f8012043c218845d033a011c27b4093822a09ac1ca8714808f07440858539111e054c15f861b01aa0bbc04c403f8012000441f809f0002002441f813e8067042c29c84c103d608c4472803f0b92149c1728304803b133c08f40098002007433b801d001200cc218862900e2117427b84df02be03f400c85bc80670074000812c803b038400486290862038400480ab00f6069c279890f01a601b4049807108ba137c0e8843d0066011c482862101be0c1c00e407b80f618a427b409383d22412019c0930572041c019828080f713c426d80ab00e211740e8815f01fa054c14589050c3617c424f81bf08a60d1419d400380e2038c0b3800300f5059e071890f034201c40bd806509b613c422e81d1007a057c1c1822681c3038422c80108163042405886ee82130b7c16e86fc80cb038c03240e181c2120408440e1801210c422e818b056a090c07180e10287072427640e181c607ac2a683a10266130201ec33d069200f2004c0010012038422c813f88f616d2070c001001210c404f845c80130004070816709be11640e88009021e02ac27980d9008e03ae1ab854f0a5211d4075830c808f00f424c8497008d03661ab854f0a52024c15c81070502130406c847b026a0454346404786c202642a88069016d00260b38459021e0674004816f01c2059c22c8001021e067400483c103a2137c01e8499092e011c0f585510572041c09f82810bb2050a023c1d109be14b40008047008a0d2407d813e8013059c0e8815309be14b40af800101c2043c07e816903d609040d8808f01f615ac00485bc82d311640238045087a127c3c888950d1d059e00080e108621174278818d09ca029e2a78529014d04fe0838141030a0a02075c71d0dbe1c4a070c0e109be11640e8816109ee))) (q (ReplayFast.packedGroup 6 0x3c000800300fa0fc400b88b10012001c2cf82b50aa613cc2d7808b0112021c02d805707b214d41ed8005009a017a002c08b0002021c03e808907b20014025824908c21f7c0054011801e000c00480170b3e0ad42a98010800f003c006800f04a6001c00480030b3e0c0c1f8801711620ad42a98013000a005400c8051032e02ba00cc00f00060ad42a98017002322c41f880310021001e001808b010e100c00785af002e22c4000808900fa016c02b800907b214d414183dd0d3e000415a824901160224043807d07b2001402580190782001a00cc59f056a0fc4008c29300bd003e00784f100060024060859e801f000c00785530156004200bc8c3042a000a008c023017e11dc2e2400f800600242cf400b800200aa003c1df0c8d000e461800709e2000c2864007800e000c21c400780060024027873c8007000c0138009097a000e0018007001600d433b80068017005c003c03f0006004400780770552001c038801b004a0062003c003001e0044154801b003a001c18a8750800f004401f8003001e01dc16b82a9003620fc00e87431166153c2858715004a17c4003805d00161a1c30886d50e52052446e401d8022000c00782d70552006c41f84f7001611cc34287410e4e1c4c30784cf06f20942003c2a905ae001c2f8806f069d006e2da847300fd003e00780090e7611f4381400f8006006c01f801d001e13da00ec003003620fc0088009007e1c3c306873f0016011c392873706f2133c10180d10d01006e008800909c500662f8831509ed0046008874f055200a2007c315019e011c1d180208007003c0138002801f002425e8003801e172c1548002801f003c38f800f00060aa4239871c801f003c1e08003003201dc1b5801b0efe1e6c3d284bb0ec9006e03b801a80330064268801d001e0f0401f800305ae07740048275003e0aa421b8419098e08ac38a86f709ca0b842a785550a5214fc48680c90ea2020c05981350d561a1407282e70916216c0e1843e803f0c9c38a4019803a003c1e0800305ae1e6c35987ad0eca0ddc26a82e705521ebc20e84370456006442d401d801e007426884e50a9e14a41e0800305ae0aa400f871106ee243421b841908e613fc1348684803f134427285550a7e153c29482d7003e243421b822b005a11cc37a402d85ce00e442d826b0d09007e37880390e250076007800300370b5c1548745078210dc20c822b0df21354173804908e6216c1bb8685003309ac133809a801f000c0b6801880070024138801b000600241b5800f0782007426884e502ee153c294829b0e1d00763ce87830eb212ec3b4401b8012000c1b586f30e761cb4016873f003603f43ba401b8e321bcc22e873705ce21fc17c89110a0a221c1f087248007000c00bc00904e1000e004873b001200fc00c80170de61cb438c835f00f6000c1e0801b09be074401b401b80121c64379803d05ce1cda001c0090e5a00fc03880e3000600bc48785bf02f60d2c0a3808302e20fb40928724802f0024379872d0e321cec1af80170782006c39f80fd09b1006e22e8737110a0b9c1178882802f002439686f30e3200641af801b002e007439e401b80121cfc379872d06be00fc00c871908ba006c019801f003b028c392401b89b600bc054801d0036058a019c4730f51006633b8041003201dc16b803306d60f2415587210e9e1d1423982e70e96108c43e4019807e010401d807109ee136c05d8019055217c201dc04105ae0f242e682ab025200ec080818d0b6a13941e8835f0a9e155c294853b0816179c0cd85a10bad0106004860a807f00fc27a8045001209c401fc03f09e20104154800900861cec278803f8a1a00fc27b845b0cd210d421084790e99013e31e82970d0100ee1e581af019603dc01d8820809311cc3cb404585520102021c4a9008212a415480428023002439e4007800e006c0868389002213a2020c35501e500fe004873e80570274328400f86d60f040154009801e002201ec07100f600f444140378a5a00da01ec12f067100de0f681ef008a10f4225844f09621a3a004c47b00121d3a015c02b10ee00ce03c87a505221d92007c4f1001d007e017858d0091007600e84db0696174c00f80910656041447684eb0509007612d82bb11ad003e00487528007038c48781a100e216fc455800309ee090c0c5821b001e02941d78127003a03b410583630681002e27083a30efa07440af852d02a60572004c0090906002c2788668804b0974088401786fe055447f815b00e60e2a005c43100850026461800b0442002423d85950b69004611a804e801f07240f6400b801e0314007800900160044286847507a610c400b842700a60f541d383a9065e09f408c40178b8220fc10382df10f5004600786b5001e15b4061800b001200442e0809f09be0efc07882ad026e07542b940118016003c00484f70022137c218806100c613ba007c00b00120744007824303d9003e00581d103ba046c004800f021600fc2d685390b86101c30186a104720bbc020805700b2015402d807d010e0cf41b882c903ae19f419a858b00ca05ac432886b0206211a007c00b09be07442968009001e005c0d38931002201b421e8159025e18e200bc00f0016074426f810f002e009427980d9007a03aa012c1d100120efc0b080f1012e178404380890562) (q (ReplayFast.packedGroup 2 0x43a540038f56003400540018012000c0068005000203ba003c00d09e2001a005c0050d4e00042a1400980020232003c0010c310016000844680070474000c003002e003c00088f7001a16ba000c003001e001c27985af0012167c2e3859304a6016c02b80110002198418180ff06ea01440a580748003) (ReplayFast.packedGroup 0 0x9000e11ec000847305520012000c001000500260008752800b)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14527 : (runProg 6 (evenMask 217) (s14527,get4 s14527 0) p14527).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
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
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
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
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3922 := (m.poolC true [31] [2, 4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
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
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h28 h32 h44 h52 h54 h63 h64 h82 h94 h96 h98 h100 h124 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u46 := (R u62 (R u54 Z3191 54) 62)
  have u30 := (R u62 (R u54 Z3192 54) 62)
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have good : Claims4 f s14527 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z6879 u44 44) u52 52),(R u1 Z18 1),(R u1 Z18 1)⟩,Z1056,Z2451,(R (R Z4924 u32 32) u96 96)⟩,⟨⟨(R u71 Z320 71),(R Z7827 u44 44),(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1388 u92 92),(R u62 (R u54 Z2789 54) 62),(R (R Z5346 u32 32) u96 96)⟩,⟨Z503,Z1831,Z3372,(R (R Z5600 u32 32) u96 96)⟩,⟨(R u71 Z733 71),(R u121 Z2117 121),(R (R Z4370 u32 32) u96 96),(R Z5751 u63 63)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z7078 u44 44),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1129,(R u121 Z2538 121),Z5023⟩,⟨(R u7 Z339 7),(R (R Z1472 u30 30) u61 61),Z2869,(R Z5402 u63 63)⟩,⟨(R u28 Z554 28),Z1920,Z3620,(R (R (R Z5623 u32 32) u96 96) u124 124)⟩,⟨Z785,(R (R (R Z2188 u98 98) u110 110) u122 122),(R (R Z4450 u32 32) u96 96),(R Z5833 u124 124)⟩⟩,⟨⟨⟨Z162,(R Z7339 u44 44),Z162,Z162⟩,Z1220,Z2645,(R (R Z5123 u32 32) u96 96)⟩,⟨(R u65 Z422 65),Z1598,(R u121 Z2956 121),(R (R (R Z5441 u32 32) u96 96) u124 124)⟩,⟨(R Z595 u92 92),(R u7 Z1993 7),Z3823,(R (R Z5643 u32 32) u96 96)⟩,⟨(R Z859 u82 82),(R (R Z2289 u100 100) u124 124),Z4682,Z6733⟩⟩,⟨⟨⟨Z268,(R Z7586 u52 52),Z268,Z268⟩,(R u121 Z1279 121),(R (R Z2717 u100 100) u124 124),(R (R Z5242 u32 32) u96 96)⟩,⟨Z478,Z1727,(R u121 Z3060 121),(R Z5571 u63 63)⟩,⟨Z649,Z2058,(R (R Z3922 u32 32) u96 96),(R Z5702 u100 100)⟩,⟨(R u28 Z978 28),Z2402,(R (R (R Z4826 u32 32) u96 96) u100 100),Z6818⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z6920,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1074,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R Z4981 u32 32) u96 96)⟩,⟨(R u71 Z325 71),(R Z1392 u92 92),Z2826,(R (R (R Z5350 u32 32) u96 96) u124 124)⟩,⟨Z526,Z1879,Z3451,(R (R (R Z5606 u32 32) u96 96) u124 124)⟩,⟨(R u71 Z742 71),(R u121 Z2125 121),(R (R Z4426 u32 32) u96 96),Z5764⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z7198 u44 44),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u71 Z1161 71),(R u121 Z2547 121),(R Z5046 u63 63)⟩,⟨(R u71 Z364 71),Z1490,Z2878,Z5408⟩,⟨Z573,Z1925,Z3708,(R (R Z5629 u32 32) u96 96)⟩,⟨Z799,Z2220,(R (R Z4460 u32 32) u96 96),(R Z5858 u124 124)⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z7379 u44 44),(R Z189 u100 100),(R Z189 u100 100)⟩,(R Z1229 u96 96),Z2660,Z5179⟩,⟨Z440,(R Z1603 u96 96),(R u121 Z2963 121),(R Z5498 u63 63)⟩,⟨Z609,(R u71 Z2016 71),Z3841,(R (R Z5647 u32 32) u96 96)⟩,⟨Z945,(R (R Z2293 u100 100) u124 124),Z4733,Z6757⟩⟩,⟨⟨⟨Z289,(R Z7639 u44 44),Z289,Z289⟩,(R u28 Z1291 28),(R (R Z2766 u118 118) u125 125),(R (R (R Z5246 u32 32) u63 63) u96 96)⟩,⟨Z482,Z1802,(R u128 Z3246 128),Z5581⟩,⟨Z654,Z2072,(R (R Z4070 u32 32) u96 96),Z5719⟩,⟨Z1015,Z2433,(R (R Z4831 u32 32) u96 96),Z6849⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z6976,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1079,(R u128 Z2497 128),(R (R Z4988 u32 32) u96 96)⟩,⟨(R u71 Z329 71),(R u28 Z1403 28),Z2855,Z5378⟩,⟨Z540,Z1902,Z3489,(R (R Z5612 u32 32) u96 96)⟩,⟨(R u71 Z749 71),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R Z4434 u32 32) u96 96),(R Z5773 u63 63)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z7265 u98 98),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u71 Z1169 71),Z2560,(R (R Z5089 u32 32) u96 96)⟩,⟨(R u71 Z368 71),(R (R Z1498 u94 94) u125 125),Z2914,(R Z5414 u63 63)⟩,⟨Z579,Z1954,Z3735,(R (R Z5635 u32 32) u96 96)⟩,⟨(R Z808 u96 96),Z2238,(R (R (R Z4468 u32 32) u63 63) u96 96),(R (R Z5871 u63 63) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z7457 u44 44),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R u57 Z1242 57),Z2664,(R Z5191 u63 63)⟩,⟨Z459,(R u65 Z1700 65),(R u57 Z3021 57),(R (R Z5515 u32 32) u96 96)⟩,⟨Z631,(R u71 Z2022 71),Z3860,(R (R (R Z5651 u32 32) u63 63) u96 96)⟩,⟨Z952,(R (R Z2320 u46 46) u61 61),(R Z4749 u124 124),(R Z6785 u98 98)⟩⟩,⟨⟨⟨Z293,Z7777,Z293,Z293⟩,(R (R (R Z1339 u82 82) u94 94) u122 122),(R Z2771 u125 125),Z5300⟩,⟨Z486,(R Z1813 u100 100),(R u128 (R u126 Z3292 126) 128),(R (R (R Z5588 u32 32) u96 96) u100 100)⟩,⟨(R (R Z677 u30 30) u46 46),(R Z2081 u100 100),(R (R Z4201 u32 32) u96 96),Z5732⟩,⟨(R Z1021 u92 92),Z2440,(R (R Z4835 u32 32) u96 96),(R Z6858 u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z7012 u44 44) u98 98),(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R (R Z1124 u82 82) u94 94) u118 118),Z2507,Z5013⟩,⟨(R u71 Z333 71),(R u28 Z1410 28),Z2864,Z5393⟩,⟨Z545,Z1909,Z3591,(R (R Z5619 u32 32) u96 96)⟩,⟨Z762,(R (R (R Z2183 u98 98) u110 110) u122 122),(R (R Z4442 u32 32) u96 96),(R Z5785 u63 63)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z7278,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u71 Z1175 71),(R (R (R (R Z2612 u82 82) u98 98) u118 118) u122 122),(R (R Z5118 u32 32) u96 96)⟩,⟨(R u1 Z398 1),Z1591,(R Z2927 u118 118),(R (R Z5432 u32 32) u96 96)⟩,⟨Z587,(R (R (R Z1975 u98 98) u110 110) u118 118),Z3760,(R (R Z5639 u32 32) u96 96)⟩,⟨(R u1 Z823 1),Z2269,Z4658,(R Z6723 u98 98)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z7518 u44 44) u82 82),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,(R u121 Z1271 121),Z2699,(R (R Z5236 u32 32) u96 96)⟩,⟨Z472,(R Z1706 u98 98),(R u121 Z3056 121),Z5547⟩,⟨Z641,Z2041,Z3866,(R Z5674 u100 100)⟩,⟨Z966,(R (R Z2345 u110 110) u125 125),Z4791,(R Z6794 u82 82)⟩⟩,⟨⟨⟨Z298,(R (R Z7810 u52 52) u98 98),Z298,Z298⟩,(R u28 Z1347 28),(R u62 (R u54 Z2781 54) 62),(R (R Z5342 u32 32) u96 96)⟩,⟨Z490,Z1817,Z3321,(R (R (R (R Z5596 u32 32) u96 96) u100 100) u124 124)⟩,⟨(R (R Z702 u94 94) u110 110),(R u57 Z2089 57),(R (R Z4264 u32 32) u96 96),(R Z5741 u124 124)⟩,⟨Z1050,Z2446,Z4860,(R Z6867 u52 52)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z6909 u98 98),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1058,Z2452,(R (R Z4939 u32 32) u96 96)⟩,⟨⟨(R u71 Z321 71),(R (R Z7828 u44 44) u52 52),(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1389 u92 92),(R u62 (R u54 Z2790 54) 62),(R (R Z5347 u32 32) u96 96)⟩,⟨Z514,(R (R Z1839 u44 44) u52 52),Z3375,(R (R Z5602 u32 32) u96 96)⟩,⟨(R u71 Z736 71),(R u121 Z2119 121),(R (R Z4372 u32 32) u96 96),Z5755⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z7163 u44 44),(R u1 Z40 1),(R u1 Z40 1)⟩,(R u7 Z1141 7),(R u121 Z2541 121),Z5036⟩,⟨(R u71 Z361 71),Z1484,Z2874,Z5404⟩,⟨(R u28 Z558 28),Z1922,Z3653,(R (R (R Z5624 u32 32) u63 63) u96 96)⟩,⟨Z788,(R Z2212 u44 44),(R (R Z4454 u32 32) u96 96),(R Z5848 u124 124)⟩⟩,⟨⟨⟨Z179,(R Z7366 u44 44),Z179,Z179⟩,Z1221,Z2646,(R (R Z5124 u32 32) u96 96)⟩,⟨(R u65 Z424 65),(R Z1600 u96 96),(R u121 Z2957 121),(R (R (R Z5442 u32 32) u63 63) u96 96)⟩,⟨(R Z597 u92 92),(R u71 Z2007 71),Z3830,(R (R Z5644 u32 32) u96 96)⟩,⟨Z888,(R Z2290 u100 100),Z4710,(R Z6744 u44 44)⟩⟩,⟨⟨⟨Z270,(R Z7601 u44 44),Z270,Z270⟩,(R u121 Z1280 121),(R (R Z2718 u100 100) u124 124),(R (R Z5243 u32 32) u96 96)⟩,⟨Z479,Z1729,(R Z3069 u124 124),Z5573⟩,⟨Z650,Z2059,(R (R Z3998 u32 32) u96 96),(R (R Z5703 u100 100) u124 124)⟩,⟨(R u28 Z987 28),Z2406,(R (R Z4827 u32 32) u96 96),(R Z6835 u44 44)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z6926,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1075,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R Z4982 u32 32) u96 96)⟩,⟨(R u71 Z326 71),Z1393,Z2838,(R (R (R Z5351 u32 32) u63 63) u96 96)⟩,⟨Z529,Z1898,Z3452,(R (R (R Z5607 u32 32) u63 63) u96 96)⟩,⟨(R u71 Z745 71),(R u121 Z2126 121),(R (R Z4428 u32 32) u96 96),Z5768⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z7223 u44 44),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u71 Z1163 71),(R u121 Z2548 121),(R Z5053 u63 63)⟩,⟨(R u71 Z365 71),(R (R Z1495 u94 94) u125 125),(R u128 Z2909 128),Z5409⟩,⟨Z574,Z1928,Z3713,(R (R (R Z5631 u32 32) u63 63) u96 96)⟩,⟨Z802,Z2222,(R (R (R Z4462 u32 32) u96 96) u124 124),(R (R Z5862 u63 63) u124 124)⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z7384 u44 44),(R Z190 u100 100),(R Z190 u100 100)⟩,(R Z1232 u96 96),Z2661,Z5180⟩,⟨Z452,(R Z1604 u96 96),(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z5502 u63 63)⟩,⟨Z615,(R u71 Z2018 71),Z3854,(R (R (R Z5648 u32 32) u96 96) u124 124)⟩,⟨Z947,(R (R Z2294 u100 100) u124 124),Z4736,Z6759⟩⟩,⟨⟨⟨Z290,(R (R Z7665 u52 52) u98 98),Z290,Z290⟩,(R u28 Z1302 28),(R (R Z2767 u118 118) u125 125),Z5262⟩,⟨Z483,Z1803,(R u128 Z3247 128),(R Z5582 u124 124)⟩,⟨Z663,(R Z2077 u100 100),(R (R Z4072 u32 32) u96 96),(R Z5723 u124 124)⟩,⟨(R (R Z1017 u82 82) u92 92),Z2434,(R (R Z4832 u32 32) u96 96),Z6851⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z6978 u44 44),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1082,Z2498,(R (R (R Z4989 u32 32) u96 96) u124 124)⟩,⟨(R u71 Z330 71),(R u28 Z1404 28),Z2858,Z5379⟩,⟨Z541,Z1903,Z3500,(R (R Z5613 u32 32) u96 96)⟩,⟨(R u71 Z751 71),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R Z4436 u32 32) u96 96),(R Z5777 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z7266 u98 98),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u71 Z1171 71),(R (R (R Z2607 u98 98) u118 118) u122 122),(R (R (R Z5115 u32 32) u96 96) u100 100)⟩,⟨(R u71 Z369 71),Z1553,(R u128 Z2921 128),(R Z5415 u124 124)⟩,⟨Z581,(R (R (R Z1971 u98 98) u110 110) u118 118),Z3739,(R (R (R Z5636 u32 32) u96 96) u124 124)⟩,⟨(R Z809 u96 96),Z2239,Z4532,(R Z6717 u82 82)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z7464 u44 44) u98 98),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R u121 Z1265 121),Z2665,(R (R Z5195 u32 32) u96 96)⟩,⟨Z467,(R u65 Z1701 65),(R u57 Z3022 57),(R (R Z5517 u32 32) u96 96)⟩,⟨Z632,(R u71 Z2023 71),Z3861,(R (R (R (R Z5652 u32 32) u63 63) u96 96) u124 124)⟩,⟨Z954,Z2339,(R (R Z4755 u32 32) u96 96),Z6786⟩⟩,⟨⟨⟨Z294,(R (R Z7799 u44 44) u98 98),Z294,Z294⟩,(R (R (R (R Z1340 u82 82) u92 92) u94 94) u122 122),(R u62 (R u54 Z2774 54) 62),(R (R Z5314 u32 32) u96 96)⟩,⟨Z487,(R Z1814 u100 100),(R u128 (R u126 Z3293 126) 128),(R (R (R Z5592 u32 32) u96 96) u100 100)⟩,⟨Z689,(R Z2082 u100 100),(R (R Z4202 u32 32) u96 96),(R Z5736 u124 124)⟩,⟨(R (R Z1022 u82 82) u92 92),Z2441,(R (R (R Z4836 u32 32) u96 96) u124 124),(R (R Z6859 u44 44) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z7032 u44 44) u52 52),(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z1126 u94 94) u118 118),(R u57 Z2509 57),Z5015⟩,⟨(R u7 Z335 7),(R u28 Z1414 28),Z2865,Z5394⟩,⟨Z546,Z1911,Z3593,(R (R Z5620 u32 32) u96 96)⟩,⟨Z771,(R (R Z2185 u110 110) u122 122),(R (R Z4444 u32 32) u96 96),(R Z5786 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z7288 u44 44) u52 52),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1209,(R Z2634 u52 52),(R (R Z5120 u32 32) u96 96)⟩,⟨(R u65 Z415 65),Z1592,(R u57 Z2940 57),(R (R Z5437 u32 32) u96 96)⟩,⟨Z590,(R (R (R Z1976 u98 98) u110 110) u118 118),Z3762,(R (R Z5640 u32 32) u96 96)⟩,⟨(R u65 Z849 65),Z2272,Z4662,Z6725⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z7548 u44 44) u82 82),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,(R u121 Z1274 121),Z2705,(R (R Z5238 u32 32) u96 96)⟩,⟨Z473,Z1723,(R u121 Z3057 121),(R Z5550 u63 63)⟩,⟨Z644,Z2042,Z3868,(R (R Z5691 u100 100) u124 124)⟩,⟨Z969,(R (R Z2346 u110 110) u125 125),(R Z4797 u124 124),(R Z6795 u82 82)⟩⟩,⟨⟨⟨(R u7 Z317 7),(R (R (R Z7813 u44 44) u52 52) u98 98),(R u7 Z317 7),(R u7 Z317 7)⟩,(R u28 Z1349 28),(R u62 (R u54 Z2783 54) 62),(R (R Z5343 u32 32) u96 96)⟩,⟨Z491,Z1819,Z3337,(R (R (R (R Z5597 u32 32) u63 63) u96 96) u100 100)⟩,⟨(R (R Z703 u94 94) u110 110),(R u57 Z2095 57),(R (R Z4318 u32 32) u96 96),(R Z5746 u63 63)⟩,⟨Z1051,Z2448,(R Z4866 u124 124),Z6869⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z6911,(R u65 Z20 65),(R u65 Z20 65)⟩,Z1070,Z2463,Z4944⟩,⟨⟨(R u71 Z322 71),(R (R Z7844 u44 44) u52 52),(R u71 Z322 71),(R u71 Z322 71)⟩,(R Z1390 u92 92),(R u62 (R u54 Z2792 54) 62),(R (R Z5348 u32 32) u96 96)⟩,⟨Z522,(R (R Z1842 u44 44) u52 52),Z3382,(R (R Z5604 u32 32) u96 96)⟩,⟨(R u71 Z739 71),(R u121 Z2121 121),Z4408,Z5757⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z7167 u44 44),(R u1 Z41 1),(R u1 Z41 1)⟩,(R u7 Z1143 7),(R u121 Z2542 121),Z5038⟩,⟨(R u71 Z362 71),Z1485,Z2875,Z5405⟩,⟨(R u28 Z560 28),Z1923,Z3656,(R (R Z5626 u32 32) u96 96)⟩,⟨Z795,Z2216,(R (R Z4456 u32 32) u96 96),(R Z5850 u124 124)⟩⟩,⟨⟨⟨Z181,(R (R Z7373 u44 44) u98 98),Z181,Z181⟩,Z1224,Z2649,(R (R (R Z5125 u32 32) u96 96) u124 124)⟩,⟨(R u65 Z430 65),(R Z1601 u96 96),(R u121 Z2961 121),(R Z5462 u124 124)⟩,⟨(R Z598 u92 92),(R u71 Z2010 71),Z3835,(R (R (R Z5645 u32 32) u96 96) u124 124)⟩,⟨Z917,(R Z2291 u124 124),Z4712,Z6749⟩⟩,⟨⟨⟨Z287,(R (R Z7610 u52 52) u98 98),Z287,Z287⟩,Z1282,Z2761,(R (R Z5244 u32 32) u96 96)⟩,⟨Z480,Z1765,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),Z5577⟩,⟨Z651,Z2070,(R (R Z4000 u32 32) u96 96),(R (R Z5705 u100 100) u124 124)⟩,⟨Z1003,Z2428,(R (R Z4828 u32 32) u96 96),(R Z6837 u52 52)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z6928 u44 44),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1076,(R u128 Z2486 128),(R (R Z4985 u32 32) u96 96)⟩,⟨(R u71 Z327 71),(R u28 Z1396 28),Z2852,(R Z5360 u100 100)⟩,⟨Z535,Z1899,Z3456,(R (R Z5609 u32 32) u96 96)⟩,⟨(R u71 Z746 71),(R u121 Z2128 121),(R (R Z4430 u32 32) u96 96),Z5770⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z7225 u52 52),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u71 Z1165 71),(R u121 Z2550 121),(R (R Z5060 u32 32) u96 96)⟩,⟨(R u71 Z366 71),(R (R Z1496 u94 94) u125 125),Z2910,Z5412⟩,⟨Z576,Z1931,Z3716,(R (R Z5632 u32 32) u96 96)⟩,⟨(R Z805 u96 96),Z2236,(R (R (R Z4464 u32 32) u96 96) u124 124),(R Z5866 u124 124)⟩⟩,⟨⟨⟨Z194,(R (R Z7393 u44 44) u52 52),Z194,Z194⟩,(R Z1233 u96 96),Z2662,Z5187⟩,⟨Z453,Z1659,Z3018,(R Z5507 u63 63)⟩,⟨Z628,(R u71 Z2019 71),Z3858,(R (R (R Z5649 u32 32) u63 63) u96 96)⟩,⟨Z948,(R (R Z2316 u46 46) u61 61),(R (R Z4738 u32 32) u96 96),(R Z6760 u44 44)⟩⟩,⟨⟨⟨Z291,(R Z7769 u98 98),Z291,Z291⟩,(R (R (R (R Z1336 u82 82) u92 92) u94 94) u122 122),(R (R Z2769 u118 118) u125 125),Z5265⟩,⟨Z484,Z1805,Z3257,(R Z5583 u63 63)⟩,⟨(R (R Z675 u30 30) u46 46),(R Z2078 u100 100),(R (R Z4138 u32 32) u96 96),Z5726⟩,⟨(R (R Z1018 u82 82) u92 92),Z2438,(R (R Z4833 u32 32) u96 96),(R Z6852 u44 44)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z6988 u44 44),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1088,(R u128 Z2499 128),(R (R (R Z4990 u32 32) u63 63) u96 96)⟩,⟨(R u71 Z331 71),(R u28 Z1408 28),Z2862,(R Z5380 u124 124)⟩,⟨Z543,Z1905,Z3503,(R (R Z5614 u32 32) u96 96)⟩,⟨Z754,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R Z4438 u32 32) u96 96),(R Z5778 u63 63)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z7267 u98 98),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u71 Z1172 71),(R (R (R Z2608 u82 82) u118 118) u122 122),(R (R Z5116 u32 32) u96 96)⟩,⟨(R u71 Z370 71),Z1564,(R u128 Z2922 128),(R Z5416 u63 63)⟩,⟨Z583,(R (R Z1973 u98 98) u118 118),Z3758,(R (R (R Z5637 u32 32) u63 63) u96 96)⟩,⟨(R Z810 u96 96),Z2240,Z4540,Z6719⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z7484 u44 44) u52 52),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,(R u121 Z1268 121),Z2693,(R (R Z5209 u32 32) u96 96)⟩,⟨Z469,(R u65 Z1703 65),(R u57 Z3032 57),(R (R Z5518 u32 32) u96 96)⟩,⟨Z635,Z2030,Z3862,(R (R Z5661 u100 100) u124 124)⟩,⟨Z958,(R (R Z2342 u110 110) u125 125),(R (R Z4771 u32 32) u96 96),Z6788⟩⟩,⟨⟨⟨Z295,(R (R Z7801 u52 52) u98 98),Z295,Z295⟩,Z1341,(R u62 (R u54 Z2777 54) 62),(R (R (R Z5340 u32 32) u96 96) u100 100)⟩,⟨Z488,(R Z1815 u100 100),(R u128 (R u126 Z3304 126) 128),(R (R (R Z5594 u32 32) u96 96) u100 100)⟩,⟨(R Z699 u94 94),Z2083,(R (R Z4204 u32 32) u96 96),Z5739⟩,⟨Z1023,Z2443,(R (R (R Z4837 u32 32) u63 63) u96 96),(R (R Z6861 u52 52) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z7038,(R u65 Z33 65),(R u65 Z33 65)⟩,(R (R (R Z1127 u82 82) u94 94) u118 118),(R u57 Z2518 57),Z5018⟩,⟨(R u7 Z336 7),(R (R Z1469 u30 30) u61 61),Z2866,Z5397⟩,⟨(R u28 Z549 28),Z1914,Z3595,(R (R Z5621 u32 32) u96 96)⟩,⟨Z773,(R (R Z2186 u98 98) u122 122),(R (R Z4446 u32 32) u96 96),Z5796⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z7303 u44 44),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1212,(R Z2635 u52 52),(R (R Z5121 u32 32) u96 96)⟩,⟨(R u65 Z418 65),Z1595,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z5439 u32 32) u96 96)⟩,⟨(R Z593 u92 92),(R u7 Z1990 7),Z3763,(R (R (R Z5641 u32 32) u96 96) u124 124)⟩,⟨(R u65 Z854 65),Z2275,(R Z4670 u63 63),Z6726⟩⟩,⟨⟨⟨Z247,(R (R (R Z7562 u44 44) u52 52) u82 82),Z247,Z247⟩,(R u121 Z1276 121),(R (R Z2713 u100 100) u124 124),(R (R Z5240 u32 32) u96 96)⟩,⟨Z476,Z1724,(R u121 Z3058 121),Z5566⟩,⟨Z646,Z2044,Z3875,(R (R Z5696 u100 100) u124 124)⟩,⟨Z970,(R Z2347 u125 125),(R (R Z4800 u32 32) u96 96),(R Z6814 u44 44)⟩⟩,⟨⟨⟨(R u71 Z318 71),(R Z7823 u44 44),(R u71 Z318 71),(R u71 Z318 71)⟩,Z1378,(R u62 (R u54 Z2786 54) 62),(R (R Z5344 u32 32) u96 96)⟩,⟨Z492,Z1822,Z3351,(R (R Z5598 u32 32) u96 96)⟩,⟨(R (R Z704 u94 94) u110 110),(R u121 Z2112 121),(R (R Z4320 u32 32) u96 96),Z5747⟩,⟨Z1053,Z2449,(R Z4899 u124 124),(R Z6874 u44 44)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z6912,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1072,(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z4950 u124 124)⟩,⟨⟨(R u71 Z324 71),(R Z7846 u52 52),(R u71 Z324 71),(R u71 Z324 71)⟩,(R Z1391 u92 92),Z2825,(R (R Z5349 u32 32) u96 96)⟩,⟨Z525,Z1871,Z3427,(R (R Z5605 u32 32) u96 96)⟩,⟨(R u71 Z740 71),(R u121 Z2123 121),(R (R (R Z4422 u32 32) u96 96) u100 100),Z5758⟩⟩,⟨⟨⟨(R u1 Z42 1),Z7176,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u71 Z1158 71),(R u121 Z2544 121),(R Z5041 u63 63)⟩,⟨(R u71 Z363 71),Z1487,Z2876,(R Z5406 u124 124)⟩,⟨(R u28 Z563 28),Z1924,Z3707,(R (R Z5628 u32 32) u96 96)⟩,⟨Z797,Z2217,(R (R Z4458 u32 32) u96 96),Z5857⟩⟩,⟨⟨⟨Z184,(R (R Z7375 u52 52) u98 98),Z184,Z184⟩,Z1227,Z2658,(R (R (R Z5126 u32 32) u63 63) u96 96)⟩,⟨Z436,(R Z1602 u96 96),(R u121 Z2962 121),Z5476⟩,⟨Z599,(R u71 Z2013 71),Z3840,(R (R (R Z5646 u32 32) u63 63) u96 96)⟩,⟨Z938,(R (R Z2292 u100 100) u124 124),(R (R Z4732 u63 63) u124 124),(R Z6756 u98 98)⟩⟩,⟨⟨⟨Z288,(R (R Z7628 u44 44) u52 52),Z288,Z288⟩,(R u28 Z1290 28),Z2764,(R (R (R Z5245 u32 32) u96 96) u124 124)⟩,⟨Z481,Z1773,(R u128 Z3242 128),(R Z5580 u63 63)⟩,⟨Z652,Z2071,Z4064,(R Z5715 u124 124)⟩,⟨Z1006,Z2430,(R (R Z4829 u32 32) u96 96),(R Z6848 u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z6955 u44 44) u82 82),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1077,Z2487,(R (R Z4987 u32 32) u96 96)⟩,⟨(R u71 Z328 71),(R u28 Z1398 28),Z2854,Z5374⟩,⟨Z538,Z1900,Z3471,(R (R Z5611 u32 32) u96 96)⟩,⟨(R u71 Z748 71),Z2131,(R (R Z4432 u32 32) u96 96),Z5771⟩⟩,⟨⟨⟨(R (R Z87 u82 82) u98 98),(R Z7261 u44 44),(R (R Z87 u82 82) u98 98),(R (R Z87 u82 82) u98 98)⟩,(R u71 Z1167 71),(R u121 Z2551 121),(R (R Z5075 u32 32) u96 96)⟩,⟨(R u71 Z367 71),(R (R Z1497 u94 94) u125 125),(R u128 Z2912 128),(R Z5413 u124 124)⟩,⟨Z577,Z1937,Z3733,(R (R Z5634 u32 32) u96 96)⟩,⟨(R Z807 u96 96),Z2237,(R (R (R Z4466 u32 32) u63 63) u96 96),(R Z5869 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z7394 u44 44),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,Z1235,Z2663,(R Z5189 u63 63)⟩,⟨Z456,(R u65 Z1698 65),(R u57 Z3020 57),(R (R Z5510 u32 32) u96 96)⟩,⟨Z629,(R u71 Z2021 71),Z3859,(R (R (R Z5650 u32 32) u96 96) u124 124)⟩,⟨Z950,(R (R Z2318 u46 46) u61 61),Z4743,(R Z6775 u44 44)⟩⟩,⟨⟨⟨Z292,(R Z7771 u98 98),Z292,Z292⟩,(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R Z2770 u118 118) u125 125),(R Z5266 u124 124)⟩,⟨Z485,Z1808,(R Z3263 u125 125),(R (R (R Z5587 u32 32) u96 96) u100 100)⟩,⟨(R (R Z676 u30 30) u46 46),(R Z2079 u100 100),(R (R Z4140 u32 32) u96 96),(R Z5730 u124 124)⟩,⟨(R (R Z1020 u82 82) u92 92),Z2439,(R (R Z4834 u32 32) u96 96),(R Z6857 u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z7005 u44 44),(R u65 Z30 65),(R u65 Z30 65)⟩,Z1105,(R u128 Z2500 128),(R Z5010 u124 124)⟩,⟨(R u71 Z332 71),(R u28 Z1409 28),Z2863,(R Z5381 u63 63)⟩,⟨Z544,Z1908,Z3589,(R (R (R Z5616 u32 32) u63 63) u96 96)⟩,⟨Z758,Z2166,(R (R Z4440 u32 32) u96 96),(R Z5784 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z7273,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u71 Z1174 71),(R (R (R (R Z2611 u82 82) u98 98) u118 118) u122 122),(R (R Z5117 u32 32) u96 96)⟩,⟨Z386,Z1565,(R u128 Z2924 128),(R (R (R Z5431 u32 32) u96 96) u100 100)⟩,⟨Z585,(R (R Z1974 u110 110) u118 118),Z3759,(R (R Z5638 u32 32) u96 96)⟩,⟨(R u1 Z814 1),Z2241,Z4544,Z6720⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z7508 u44 44) u82 82),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,(R u121 Z1270 121),Z2696,(R (R (R Z5235 u32 32) u96 96) u100 100)⟩,⟨Z470,(R u65 Z1704 65),(R u121 Z3055 121),(R Z5540 u124 124)⟩,⟨Z638,Z2038,Z3863,(R (R Z5670 u100 100) u124 124)⟩,⟨Z964,(R (R Z2344 u110 110) u125 125),(R (R Z4786 u32 32) u96 96),(R Z6789 u44 44)⟩⟩,⟨⟨⟨Z296,(R (R Z7808 u44 44) u98 98),Z296,Z296⟩,(R u28 Z1346 28),(R u62 (R u54 Z2780 54) 62),(R (R Z5341 u32 32) u96 96)⟩,⟨Z489,(R Z1816 u100 100),(R u128 (R (R Z3315 u96 96) u124 124) 128),(R (R (R Z5595 u32 32) u96 96) u100 100)⟩,⟨(R (R Z701 u94 94) u110 110),(R u57 Z2086 57),(R (R Z4262 u32 32) u96 96),Z5740⟩,⟨Z1032,Z2444,(R Z4857 u124 124),(R Z6865 u44 44)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z7064 u44 44),(R u65 Z34 65),(R u65 Z34 65)⟩,(R (R (R Z1128 u82 82) u94 94) u118 118),(R u121 Z2535 121),(R Z5019 u124 124)⟩,⟨(R u7 Z338 7),(R (R Z1470 u30 30) u61 61),Z2868,Z5399⟩,⟨(R u28 Z552 28),Z1919,Z3596,(R (R Z5622 u32 32) u96 96)⟩,⟨(R Z779 u32 32),(R (R (R Z2187 u98 98) u110 110) u122 122),(R (R Z4448 u32 32) u96 96),(R Z5812 u124 124)⟩⟩,⟨⟨⟨Z141,(R Z7328 u44 44),Z141,Z141⟩,Z1215,(R Z2637 u52 52),(R (R Z5122 u32 32) u96 96)⟩,⟨(R u65 Z421 65),Z1597,(R u121 Z2955 121),(R (R Z5440 u32 32) u96 96)⟩,⟨Z594,(R u7 Z1992 7),Z3789,(R (R (R Z5642 u32 32) u63 63) u96 96)⟩,⟨(R u65 Z856 65),Z2281,Z4678,Z6731⟩⟩,⟨⟨⟨Z267,(R Z7584 u44 44),Z267,Z267⟩,(R u121 Z1277 121),(R (R Z2716 u100 100) u124 124),(R (R Z5241 u32 32) u96 96)⟩,⟨Z477,Z1726,(R u121 Z3059 121),Z5568⟩,⟨Z647,Z2047,Z3881,(R (R Z5697 u63 63) u100 100)⟩,⟨(R u28 Z975 28),Z2401,(R Z4811 u124 124),(R Z6816 u52 52)⟩⟩,⟨⟨⟨(R u71 Z319 71),(R Z7825 u52 52),(R u71 Z319 71),(R u71 Z319 71)⟩,Z1387,(R u62 (R u54 Z2787 54) 62),(R (R Z5345 u32 32) u96 96)⟩,⟨Z493,Z1825,Z3353,(R (R Z5599 u32 32) u96 96)⟩,⟨(R u7 Z716 7),(R u121 Z2115 121),(R Z4368 u63 63),(R Z5750 u124 124)⟩,⟨Z1054,Z2450,(R (R Z4908 u32 32) u96 96),(R Z6876 u52 52)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14527 ok14527)
