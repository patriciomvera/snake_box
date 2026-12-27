import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s34590 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408231) (lf 101166478917674) (lf 57349)) (node (lf 11476967587) (lf 1026915279751708712) (lf 11476967587) (lf 11476967587)) (node (lf 55531042021381) (lf 6443155540) (lf 55531042021381) (lf 55531042021381)) (node (lf 136904835915977) (lf 7969669061156398088212) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 9740205138888510980100) (lf 9060401192) (lf 1044942872669454404) (lf 9740205138888510980100)) (node (lf 129204361732267) (lf 1116987273641361452) (lf 129204361732267) (lf 129204361732267)) (node (lf 972888033719779464) (lf 5682227753418909384712) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 958517) (lf 828750302432985110) (lf 958517) (lf 958517))) (node (node (lf 10805715085) (lf 9060401236) (lf 10805715085) (lf 10805715085)) (node (lf 11879686289) (lf 136347495596084) (lf 11879686289) (lf 11879686289)) (node (lf 65427317907479) (lf 738665111048454152) (lf 65427317907479) (lf 65427317907479)) (node (lf 3178773) (lf 8560054946807259938842) (lf 3178773) (lf 3178773))) (node (node (lf 972878684649324680) (lf 136347495333916) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 104466155454634) (lf 8486367067296275890234) (lf 104466155454634) (lf 104466155454634)) (node (lf 59930430971941) (lf 5903624713299868942348) (lf 59930430971941) (lf 59930430971941)) (node (lf 3309887) (lf 8781415881189735350308) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1335429) (lf 3391859) (lf 8560181059691454447664) (lf 1335429)) (node (lf 88255274378863047984037892) (lf 100062001020968) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 56630687899719) (lf 1117018059967332436) (lf 56630687899719) (lf 56630687899719)) (node (lf 130857656139946) (lf 7969714097152671875092) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 1155085) (lf 94567328809004) (lf 1044957166320730192) (lf 1155085)) (node (lf 59926672416805) (lf 1026915279752036396) (lf 59926672416805) (lf 59926672416805)) (node (lf 1613965) (lf 828743704423596040) (lf 1613965) (lf 1613965)) (node (lf 1693419988130267224) (lf 7010510428015306260502) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 12013723795) (lf 737291) (lf 12013723795) (lf 12013723795)) (node (lf 29140480991253) (lf 1035953265466703924) (lf 29140480991253) (lf 29140480991253)) (node (lf 12691900407449987498056) (lf 7231889363602151653384) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3440925) (lf 6272640670563140157472) (lf 3440925) (lf 3440925))) (node (node (lf 18143888236565) (lf 1053944574500093980) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115691405471) (lf 900825484228100160) (lf 106115691405471) (lf 106115691405471)) (node (lf 1892455) (lf 7305586270103599759372) (lf 1892455) (lf 1892455)) (node (lf 3227975) (lf 8191237164420267802660) (lf 3227975) (lf 3227975)))) (node (node (node (lf 2483101701) (lf 3416479) (lf 108863999836230) (lf 2483101701)) (node (lf 88859811084653856798556166) (lf 13422362664) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535120453701) (lf 125351037239386) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040943791) (lf 7969741118750436147220) (lf 16040943791) (lf 16040943791))) (node (node (lf 385031) (lf 900819990092513334) (lf 385031) (lf 385031)) (node (lf 4228259887) (lf 100061195714612) (lf 4228259887) (lf 4228259887)) (node (lf 14966972615) (lf 7010438362724686807048) (lf 14966972615) (lf 14966972615)) (node (lf 3187075) (lf 7305793441184017317910) (lf 3187075) (lf 3187075))) (node (node (lf 47832447049751) (lf 15704580202) (lf 47832447049751) (lf 47832447049751)) (node (lf 105015777091735) (lf 864791189650931766) (lf 105015777091735) (lf 105015777091735)) (node (lf 1827022) (lf 1044936277747367944) (lf 1827022) (lf 1827022)) (node (lf 3326247) (lf 1071957877122252832) (lf 3326247) (lf 3326247))) (node (node (lf 4228112407) (lf 13422362652) (lf 4228112407) (lf 4228112407)) (node (lf 175926222913568) (lf 1116998268757917760) (lf 175926222913568) (lf 175926222913568)) (node (lf 135805324288167) (lf 7305631306099873546252) (lf 135805324288167) (lf 135805324288167)) (node (lf 3293521) (lf 828759099599880230) (lf 3293521) (lf 3293521)))) (node (node (node (lf 13221666949) (lf 100064886702108) (lf 7969876249829001691198) (lf 13221666949)) (node (lf 57727112241161) (lf 125351037239336) (lf 57727112241161) (lf 57727112241161)) (node (lf 57730333810761) (lf 15704342624) (lf 57730333810761) (lf 57730333810761)) (node (lf 1007699) (lf 8191246162823429537812) (lf 1007699) (lf 1007699))) (node (node (lf 1433759) (lf 12483387450) (lf 1433759) (lf 1433759)) (node (lf 16040452263) (lf 1026926274868150324) (lf 16040452263) (lf 16040452263)) (node (lf 6107619411) (lf 6051252706886319079432) (lf 6107619411) (lf 6107619411)) (node (lf 3227913) (lf 720660608143589402) (lf 3227913) (lf 3227913))) (node (node (lf 12416376969) (lf 94561490010140) (lf 12416376969) (lf 12416376969)) (node (lf 9076653869361651826838) (lf 100062001283126) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 7181492323) (lf 7969885227341442498568) (lf 7181492323) (lf 7181492323)) (node (lf 3277107) (lf 8191327234213792120864) (lf 3277107) (lf 3277107))) (node (node (lf 53330676293661) (lf 737308) (lf 53330676293661) (lf 53330676293661)) (node (lf 13356277955) (lf 1035937872303784008) (lf 13356277955) (lf 13356277955)) (node (lf 66527500755045) (lf 792710505600253964) (lf 66527500755045) (lf 66527500755045)) (node (lf 3490139) (lf 8560145025396877279270) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 548869) (lf 3309929) (lf 891813893100847152) (lf 548869)) (node (lf 12013854883) (lf 109955995041832) (lf 12013854883) (lf 12013854883)) (node (lf 125907571876035) (lf 136347495612500) (lf 125907571876035) (lf 125907571876035)) (node (lf 16712016073) (lf 828747003763834900) (lf 16712016073) (lf 16712016073))) (node (node (lf 13490004101) (lf 125353654517800) (lf 8191264204709729747014) (lf 13490004101)) (node (lf 102816082649251) (lf 8412535047308448284716) (lf 102816082649251) (lf 102816082649251)) (node (lf 1663051) (lf 7010393326728413020168) (lf 1663051) (lf 1663051)) (node (lf 8121147447) (lf 8191075027137100775446) (lf 8121147447) (lf 8121147447))) (node (node (lf 11879587985) (lf 688139) (lf 11879587985) (lf 11879587985)) (node (lf 3691421747) (lf 125351037157428) (lf 3691421747) (lf 3691421747)) (node (lf 103367511405016791359471638) (lf 6272640657369000624136) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3227927) (lf 999900282681540634) (lf 3227927) (lf 3227927))) (node (node (lf 50029725442067) (lf 900819985864507420) (lf 50029725442067) (lf 50029725442067)) (node (lf 855786745484361882) (lf 1035930175722389562) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 107598678076773038304280612) (lf 6493920523659648335884) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3408193) (lf 7969786163542802956324) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1335431) (lf 3252619) (lf 104465953325118) (lf 1335431)) (node (lf 94569074278532) (lf 1116992771199516712) (lf 94569074278532) (lf 94569074278532)) (node (lf 98531217821732469624815622) (lf 1117021358502264916) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7315742821) (lf 6125057704176870785044) (lf 7315742821) (lf 7315742821))) (node (node (lf 9887652990688889487364) (lf 100059182432267) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 97318390292645) (lf 1026915279752052780) (lf 97318390292645) (lf 97318390292645)) (node (lf 5436465223) (lf 666607517010395144) (lf 5436465223) (lf 5436465223)) (node (lf 136904835801273) (lf 8191102048734865047574) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 7748434236364146507923) (lf 136348502524000) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1387172460461588500) (lf 15435874356) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 52232909840411) (lf 828759097586614280) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211553) (lf 7969741125347505913888) (lf 3211553) (lf 3211553))) (node (node (lf 1279039888305635348) (lf 105558753935388) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 105015911309471) (lf 9150485886046581620800) (lf 105015911309471) (lf 105015911309471)) (node (lf 57731273252903) (lf 6051225687487578062860) (lf 57731273252903) (lf 57731273252903)) (node (lf 3457353) (lf 972867685371740196) (lf 3457353) (lf 3457353)))) (node (node (node (lf 4630618117) (lf 3539325) (lf 1071965575314260038) (lf 4630618117)) (node (lf 127005875298467) (lf 126450682986536) (lf 127005875298467) (lf 127005875298467)) (node (lf 48933703852103) (lf 15301640282) (lf 48933703852103) (lf 48933703852103)) (node (lf 1076488969238724782) (lf 7969786154746709934100) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 81605370723245044590002182) (lf 100064618610742) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7449468971) (lf 1035927976698888244) (lf 7449468971) (lf 7449468971)) (node (lf 53331750412361) (lf 675614716265152520) (lf 53331750412361) (lf 53331750412361)) (node (lf 3260675) (lf 8191246163922941165590) (lf 3260675) (lf 3260675))) (node (node (lf 10256777044239291965446) (lf 94560953106460) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 135802102669463) (lf 9150449851752004452406) (lf 135802102669463) (lf 135802102669463)) (node (lf 14966964382) (lf 7453340364479616499720) (lf 14966964382) (lf 14966964382)) (node (lf 3162411) (lf 8191210140623480274976) (lf 3162411) (lf 3162411))) (node (node (lf 10805829783) (lf 128649974677532) (lf 10805829783) (lf 10805829783)) (node (lf 106115288670369) (lf 12885639232) (lf 106115288670369) (lf 106115288670369)) (node (lf 127008828350631) (lf 828752500785184780) (lf 127008828350631) (lf 127008828350631)) (node (lf 3424597) (lf 855785095410728998) (lf 3424597) (lf 3424597)))) (node (node (node (lf 73735) (lf 128652189450268) (lf 8560181067388035842110) (lf 73735)) (node (lf 57727649128457) (lf 15301640232) (lf 57727649128457) (lf 57727649128457)) (node (lf 99135754527523827993837576) (lf 136354743648356) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 679987) (lf 999880487445594132) (lf 679987) (lf 679987))) (node (node (lf 1187857) (lf 105559559241735) (lf 1187857) (lf 1187857)) (node (lf 35737416622121) (lf 12885426228) (lf 35737416622121) (lf 35737416622121)) (node (lf 48933972254741) (lf 7231844327605877866504) (lf 48933972254741) (lf 48933972254741)) (node (lf 3178765) (lf 6493992588950267789338) (lf 3178765) (lf 3178765))) (node (node (lf 12416458901) (lf 94563771711516) (lf 12416458901) (lf 12416458901)) (node (lf 16711622839) (lf 1116992771199811638) (lf 16711622839) (lf 16711622839)) (node (lf 15504023779) (lf 909801896888844296) (lf 15504023779) (lf 15504023779)) (node (lf 3473717) (lf 828753601907441700) (lf 3473717) (lf 3473717))) (node (node (lf 10625756967207516225552) (lf 136347495694364) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 13624729795) (lf 1117002666804428872) (lf 13624729795) (lf 13624729795)) (node (lf 66527500754985) (lf 7969876222341210996748) (lf 66527500754985) (lf 66527500754985)) (node (lf 3408225) (lf 8560172046994641551398) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 548875) (lf 3342701) (lf 1044936280431722544) (lf 548875)) (node (lf 1351717) (lf 6442876968) (lf 1351717) (lf 1351717)) (node (lf 125907571875973) (lf 737364) (lf 125907571875973) (lf 125907571875973)) (node (lf 61030076604459) (lf 6051252713483388846100) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 106507) (lf 136348502523944) (lf 8191327255104513048646) (lf 106507)) (node (lf 8633913991695816810634) (lf 9150422824656682041388) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 99740291233317385788735498) (lf 7969624018563054534664) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16712130791) (lf 6493992586751244533782) (lf 16712130791) (lf 16712130791))) (node (node (lf 1812111379) (lf 136348502523990) (lf 1812111379) (lf 1812111379)) (node (lf 3959873587) (lf 125351037190196) (lf 3959873587) (lf 3959873587)) (node (lf 66526426882133) (lf 7231871349203642138632) (lf 66526426882133) (lf 66526426882133)) (node (lf 3162395) (lf 8191327230915257237530) (lf 3162395) (lf 3162395))) (node (node (lf 85232590831888008332066826) (lf 100062001020956) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 35738356211759) (lf 1116994970223034426) (lf 35738356211759) (lf 35738356211759)) (node (lf 128108474425509) (lf 7305577262904345001996) (lf 128108474425509) (lf 128108474425509)) (node (lf 3547567) (lf 101166076264484) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597579) (lf 3449251) (lf 891820490707484740) (lf 1597579)) (node (lf 125355869642884) (lf 1116994970222805032) (lf 125355869642884) (lf 125355869642884)) (node (lf 127007486189767) (lf 737366) (lf 127007486189767) (lf 127007486189767)) (node (lf 1957999) (lf 738671708118220820) (lf 1957999) (lf 1957999))) (node (node (lf 774698310208405636) (lf 126452897726516) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 96768634470564) (lf 1053936877919010860) (lf 96768634470564) (lf 96768634470564)) (node (lf 6375989323) (lf 8781316786604770230280) (lf 6375989323) (lf 6375989323)) (node (lf 1121531562716496056) (lf 7969786155846221561878) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 46732801122323) (lf 1117018061242564708) (lf 46732801122323) (lf 46732801122323)) (node (lf 30239992635415) (lf 7084387493895012302902) (lf 30239992635415) (lf 30239992635415)) (node (lf 1826911) (lf 7969786148149640167432) (lf 1826911) (lf 1826911)) (node (lf 3359011) (lf 7305703374689027883040) (lf 3359011) (lf 3359011))) (node (node (lf 1302559) (lf 1035933474257109020) (lf 1302559) (lf 1302559)) (node (lf 864796144299262110) (lf 1026926274868314176) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 108203214755541699262988326) (lf 828747003226963980) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3244363) (lf 6494019617145101828134) (lf 3244363) (lf 3244363)))) (node (node (node (lf 9463472261) (lf 100064618266635) (lf 127555697705040) (lf 9463472261)) (node (lf 1035927981061849222) (lf 6040502312) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 48933166964745) (lf 16643981402) (lf 48933166964745) (lf 48933166964745)) (node (lf 1949872) (lf 972878684514615316) (lf 1949872) (lf 1949872))) (node (node (lf 1433745) (lf 12214919222) (lf 1433745) (lf 1433745)) (node (lf 11879702699) (lf 1035930175722176564) (lf 11879702699) (lf 11879702699)) (node (lf 1513262256791076880) (lf 5903651732698609958920) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 3350935) (lf 8191327228716233981974) (lf 3350935) (lf 3350935))) (node (node (lf 100615985488019) (lf 5637472284) (lf 100615985488019) (lf 100615985488019)) (node (lf 105015642742935) (lf 9150485880549023481910) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332689952801) (lf 8560145008904202862600) (lf 53332689952801) (lf 53332689952801)) (node (lf 3309867) (lf 8191237162221244547104) (lf 3309867) (lf 3309867))) (node (node (lf 12819095707) (lf 125351037157404) (lf 12819095707) (lf 12819095707)) (node (lf 869299194036617376) (lf 12885688384) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 135805189808295) (lf 828753600296828940) (lf 135805189808295) (lf 135805189808295)) (node (lf 3359063) (lf 101166210482214) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1122439) (lf 229387) (lf 8191327250706466537534) (lf 1122439)) (node (lf 10920940892388331913224) (lf 819749693805723692) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 128107668906183) (lf 891787501265010696) (lf 128107668906183) (lf 128107668906183)) (node (lf 2023603) (lf 5903651740395191353366) (lf 2023603) (lf 2023603))) (node (node (lf 5435957261) (lf 109960223162440) (lf 5435957261) (lf 5435957261)) (node (lf 11215841098488869093392) (lf 1035937872303685684) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 12544308434414017740820) (lf 7969714090555602108424) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3293453) (lf 6272640667264605274138) (lf 3293453) (lf 3293453))) (node (node (lf 14564139157) (lf 11543085084) (lf 14564139157) (lf 14564139157)) (node (lf 34638576050203) (lf 1116992771199860790) (lf 34638576050203) (lf 34638576050203)) (node (lf 15772475619) (lf 1044909887320621064) (lf 15772475619) (lf 15772475619)) (node (lf 3408183) (lf 8191102056431446442020) (lf 3408183) (lf 3408183))) (node (node (lf 1335331) (lf 1117018059967332380) (lf 1335331) (lf 1335331)) (node (lf 15235375299) (lf 13422510152) (lf 15235375299) (lf 15235375299)) (node (lf 57731139051561) (lf 972854491232206860) (lf 57731139051561) (lf 57731139051561)) (node (lf 3539297) (lf 972868784883367974) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309935) (lf 7969876242132420296752) (lf 77978150488493595035746308)) (node (lf 29139809902597) (lf 426024) (lf 29139809902597) (lf 29139809902597)) (node (lf 43435608825923) (lf 136347495694420) (lf 43435608825923) (lf 43435608825923)) (node (lf 131407411962059) (lf 7010483405318030360596) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1155211) (lf 1138728) (lf 8191327257303536304202) (lf 1155211)) (node (lf 26941055131661) (lf 900814489917128748) (lf 26941055131661) (lf 26941055131661)) (node (lf 1053955576127045770) (lf 5903624711100845686792) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 2039929) (lf 8560027923010472411158) (lf 2039929) (lf 2039929))) (node (node (lf 10403094675) (lf 9060483162) (lf 10403094675) (lf 10403094675)) (node (lf 12282388643) (lf 125351037239348) (lf 12282388643) (lf 12282388643)) (node (lf 53332287332425) (lf 8191102041038283653128) (lf 53332287332425) (lf 53332287332425)) (node (lf 3293467) (lf 7231862355198526914592) (lf 3293467) (lf 3293467))) (node (node (lf 86871821664394) (lf 12214255644) (lf 86871821664394) (lf 86871821664394)) (node (lf 11732417495893667069982) (lf 125356808634426) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 127558718603428) (lf 8191020978444014092300) (lf 127558718603428) (lf 127558718603428)) (node (lf 3260741) (lf 1071957877390688292) (lf 3260741) (lf 3260741)))) (node (node (node (lf 7158066364012550996100) (lf 3187075) (lf 999906881764573252) (lf 7158066364012550996100)) (node (lf 56628540153895) (lf 12885426216) (lf 56628540153895) (lf 56628540153895)) (node (lf 1035937878814244998) (lf 786518) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1648378493358686254) (lf 828753600833699860) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 647185) (lf 1105972) (lf 647185) (lf 647185)) (node (lf 96768634421388) (lf 128654404042796) (lf 96768634421388) (lf 96768634421388)) (node (lf 7449862223) (lf 6124994647185017716744) (lf 7449862223) (lf 7449862223)) (node (lf 1007675) (lf 972878684648833046) (lf 1007675) (lf 1007675))) (node (node (lf 10182981046450943836164) (lf 15436144742) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 11437512780695877238806) (lf 837769592691966006) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 53332690001999) (lf 909828288926007304) (lf 53332690001999) (lf 53332690001999)) (node (lf 3211559) (lf 891813892027105312) (lf 3211559) (lf 3211559))) (node (node (lf 6375612447) (lf 109956800512028) (lf 6375612447) (lf 6375612447)) (node (lf 35738356162593) (lf 12885590080) (lf 35738356162593) (lf 35738356162593)) (node (lf 135805726957799) (lf 6125039685380314759180) (lf 135805726957799) (lf 135805726957799)) (node (lf 3178833) (lf 765703201487142950) (lf 3178833) (lf 3178833)))) (node (node (node (lf 10000375941) (lf 126452897726475) (lf 1071975470918910040) (lf 10000375941)) (node (lf 22542605918217) (lf 704552) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535120437257) (lf 15301640288) (lf 44535120437257) (lf 44535120437257)) (node (lf 974947) (lf 7969876226739257507860) (lf 974947) (lf 974947))) (node (node (lf 1695883) (lf 1026922978950807610) (lf 1695883) (lf 1695883)) (node (lf 11745452199) (lf 900825483422728244) (lf 11745452199) (lf 11745452199)) (node (lf 5839167571) (lf 7231817306008113594376) (lf 5839167571) (lf 5839167571)) (node (lf 3547567) (lf 6272613645666841002010) (lf 3547567) (lf 3547567))) (node (node (lf 14563860629) (lf 126450682626076) (lf 14563860629) (lf 14563860629)) (node (lf 7010591510958326464662) (lf 1035927976699134006) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1585320401054597152) (lf 8191237149027105013768) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3211569) (lf 8560181050895361425440) (lf 3211569) (lf 3211569))) (node (node (lf 14966841503) (lf 704540) (lf 14966841503) (lf 14966841503)) (node (lf 5033730115) (lf 128655746220096) (lf 5033730115) (lf 5033730115)) (node (lf 9076843046387410583718) (lf 828755799320117260) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3359067) (lf 1071957877524906022) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1122313) (lf 100064886702120) (lf 8191246189211708604484) (lf 1122313)) (node (lf 90067113590792198824411146) (lf 94563771777068) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 119310502109321) (lf 101166210785318) (lf 119310502109321) (lf 119310502109321)) (node (lf 135255098540210) (lf 828747003898052630) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 3288604689) (lf 1035937874518523976) (lf 3288604689) (lf 3288604689)) (node (lf 11879702701) (lf 6443139124) (lf 11879702701) (lf 11879702701)) (node (lf 48934106488855) (lf 6272631650169745866760) (lf 48934106488855) (lf 48934106488855)) (node (lf 3244303) (lf 7453232287984164061210) (lf 3244303) (lf 3244303))) (node (node (lf 14564139145) (lf 6040223772) (lf 14564139145) (lf 14564139145)) (node (lf 105015911276715) (lf 126456051843126) (lf 105015911276715) (lf 105015911276715)) (node (lf 15772442787) (lf 8781623031379431981064) (lf 15772442787) (lf 15772442787)) (node (lf 3391803) (lf 7010528450110397169700) (lf 3391803) (lf 3391803))) (node (node (lf 3422871587) (lf 1117021358502264860) (lf 3422871587) (lf 3422871587)) (node (lf 55530236715075) (lf 125357748158536) (lf 55530236715075) (lf 55530236715075)) (node (lf 136904835916005) (lf 5682272796012252938260) (lf 136904835916005) (lf 136904835916005)) (node (lf 3457381) (lf 8560289140584953397286) (lf 3457381) (lf 3457381)))))) (node (node (node (node (node (lf 90117) (lf 3457383) (lf 891806190077001770) (lf 90117)) (node (lf 12013838499) (lf 11543085096) (lf 12013838499) (lf 12013838499)) (node (lf 11953868501719538221060) (lf 125351037157460) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 16712016101) (lf 8559964871516177481748) (lf 16712016101) (lf 16712016101))) (node (node (lf 79791760605864921497911300) (lf 9328869416) (lf 8191327254005001420868) (lf 79791760605864921497911300)) (node (lf 102815948431523) (lf 11543150636) (lf 102815948431523) (lf 102815948431523)) (node (lf 1044945627757707400) (lf 5903588682303826657288) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 2023543) (lf 7305631311597431685142) (lf 2023543) (lf 2023543))) (node (node (lf 11879456909) (lf 9060483156) (lf 11879456909) (lf 11879456909)) (node (lf 12953460881) (lf 688180) (lf 12953460881) (lf 12953460881)) (node (lf 65426780905495) (lf 7969732104954111623176) (lf 65426780905495) (lf 65426780905495)) (node (lf 3227925) (lf 882806692369694746) (lf 3227925) (lf 3227925))) (node (node (lf 972878685320429704) (lf 426012) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 104466155454618) (lf 900822185693216826) (lf 104466155454618) (lf 104466155454618)) (node (lf 57731139018789) (lf 6051198665889813790732) (lf 57731139018789) (lf 57731139018789)) (node (lf 3326271) (lf 828759099465662500) (lf 3326271) (lf 3326271)))) (node (node (node (lf 1597573) (lf 3473779) (lf 972874282441506864) (lf 1597573)) (node (lf 88255274414894044026257412) (lf 1026920777309929512) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 56630687948871) (lf 15301640276) (lf 56630687948871) (lf 56630687948871)) (node (lf 130857655943338) (lf 8191075026037589147668) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 24740957921293) (lf 94567328825388) (lf 8560289168072744091736) (lf 24740957921293)) (node (lf 59926672416781) (lf 1053936877918912556) (lf 59926672416781) (lf 59926672416781)) (node (lf 13557596300) (lf 7231790284410349322248) (lf 13557596300) (lf 13557596300)) (node (lf 136905775456473) (lf 7305658333195195957270) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 14161207443) (lf 1138778) (lf 14161207443) (lf 14161207443)) (node (lf 1387172460461703204) (lf 1053967664244621364) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 12691900407449987481672) (lf 7305676339897124077576) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 3490077) (lf 828753601639006240) (lf 3490077) (lf 3490077))) (node (node (lf 18143888236557) (lf 1116994970222805020) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115691372719) (lf 900825484362317888) (lf 106115691372719) (lf 106115691372719)) (node (lf 57731273482311) (lf 675616915288408076) (lf 57731273482311) (lf 57731273482311)) (node (lf 3260743) (lf 891802891542118436) (lf 3260743) (lf 3260743)))) (node (node (node (lf 4630585349) (lf 3441021) (lf 972886383511928902) (lf 4630585349)) (node (lf 88859811120682653817520134) (lf 5772050472) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 48933166964805) (lf 128649974775898) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040911055) (lf 8560036929110215540756) (lf 16040911055) (lf 16040911055))) (node (node (lf 385055) (lf 100064618512438) (lf 385055) (lf 385055)) (node (lf 7449485359) (lf 100061329932340) (lf 7449485359) (lf 7449485359)) (node (lf 16040714439) (lf 7231799291609604079624) (lf 16040714439) (lf 16040714439)) (node (lf 3195139) (lf 882787995705966614) (lf 3195139) (lf 3195139))) (node (node (lf 10256632915856606773254) (lf 16643981319) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 135802505339063) (lf 864791190456238134) (lf 135802505339063) (lf 135802505339063)) (node (lf 14966964382) (lf 1071957875511640072) (lf 14966964382) (lf 14966964382)) (node (lf 3408169) (lf 7305766425083811184672) (lf 3408169) (lf 3408169))) (node (node (lf 6375596055) (lf 5772050460) (lf 6375596055) (lf 6375596055)) (node (lf 106115691389105) (lf 12885606464) (lf 106115691389105) (lf 106115691389105)) (node (lf 128108608413863) (lf 720652911562194956) (lf 128108608413863) (lf 128108608413863)) (node (lf 3342673) (lf 7305703377987562766374) (lf 3342673) (lf 3342673)))) (node (node (node (lf 13221798021) (lf 5637373963) (lf 891817185193279550) (lf 13221798021)) (node (lf 26940786647049) (lf 128649974775848) (lf 26940786647049) (lf 26940786647049)) (node (lf 48933703852041) (lf 16643981408) (lf 48933703852041) (lf 48933703852041)) (node (lf 1007667) (lf 8560181044298291658772) (lf 1007667) (lf 1007667))) (node (node (lf 1695903) (lf 105558753935371) (lf 1695903) (lf 1695903)) (node (lf 16040583343) (lf 1035933474257109044) (lf 16040583343) (lf 16040583343)) (node (lf 5839151171) (lf 6125039683181291503624) (lf 5839151171) (lf 5839151171)) (node (lf 3260681) (lf 8191075029336124031002) (lf 3260681) (lf 3260681))) (node (node (lf 14563860617) (lf 819749693805658140) (lf 14563860617) (lf 14563860617)) (node (lf 9076653868811560468630) (lf 1026920777310191670) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6913024035) (lf 8191246156226359771144) (lf 6913024035) (lf 6913024035)) (node (lf 3375413) (lf 8560289137286418513952) (lf 3375413) (lf 3375413))) (node (node (lf 53330676293649) (lf 125351037239324) (lf 53330676293649) (lf 53330676293649)) (node (lf 13624713411) (lf 1117002666804412488) (lf 13624713411) (lf 13624713411)) (node (lf 57731273498697) (lf 891813890684928012) (lf 57731273498697) (lf 57731273498697)) (node (lf 3539291) (lf 7305793449980110340134) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 548871) (lf 3359083) (lf 101166881570864) (lf 548871)) (node (lf 15235080355) (lf 5637570600) (lf 15235080355) (lf 15235080355)) (node (lf 15369543875) (lf 704596) (lf 15369543875) (lf 15369543875)) (node (lf 1117020816129425608) (lf 7010456383720266088468) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 13490069641) (lf 126452897726504) (lf 972886377069412422) (lf 13490069641)) (node (lf 129205167022243) (lf 100067101294636) (lf 129205167022243) (lf 129205167022243)) (node (lf 12175256455500754599946) (lf 7231754255613330292744) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7986798679) (lf 8560009908611962896406) (lf 7986798679) (lf 7986798679))) (node (node (lf 792721505079361672) (lf 9328869462) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 3959857203) (lf 126450683002932) (lf 3959857203) (lf 3959857203)) (node (lf 1777753) (lf 6494001586253917896712) (lf 1777753) (lf 1777753)) (node (lf 3277079) (lf 8191210137324945391642) (lf 3277079) (lf 3277079))) (node (node (lf 50031738724379) (lf 100061195714588) (lf 50031738724379) (lf 50031738724379)) (node (lf 1564735) (lf 1053944574500307002) (lf 1564735) (lf 1564735)) (node (lf 107598678058756990325784612) (lf 828743704692031500) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3440961) (lf 8560081973902582349860) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1597575) (lf 3375481) (lf 972881985465417790) (lf 1597575)) (node (lf 125355869642914) (lf 12214255656) (lf 125355869642914) (lf 125355869642914)) (node (lf 98531217821735768226848774) (lf 15704342612) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 7315742765) (lf 6493992585651732906004) (lf 7315742765) (lf 7315742765))) (node (node (lf 9887652997286160605194) (lf 109960223064116) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 97318390292621) (lf 1116987273641639980) (lf 97318390292621) (lf 97318390292621)) (node (lf 6376005711) (lf 7969660047360073564168) (lf 6376005711) (lf 6376005711)) (node (lf 136905708339416) (lf 8560036930209727168534) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 1220629) (lf 1106016) (lf 1220629) (lf 1220629)) (node (lf 1499191) (lf 1117021358502264884) (lf 1499191) (lf 1499191)) (node (lf 12765696389844703002698) (lf 7231916385199915925512) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3244321) (lf 8560036935707285307424) (lf 3244321) (lf 3244321))) (node (node (lf 1279039888305635340) (lf 105558888153116) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 7084410014100092207262) (lf 109964048269376) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 61029808136231) (lf 6125012663782550487052) (lf 61029808136231) (lf 61029808136231)) (node (lf 3490121) (lf 1044925280483409956) (lf 3490121) (lf 3490121)))) (node (node (node (lf 2483200005) (lf 3383707) (lf 111063023091786) (lf 2483200005)) (node (lf 127005875364007) (lf 128649974677544) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729796874311) (lf 1117019159478976602) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040927409) (lf 882806691967041556) (lf 16040927409) (lf 16040927409))) (node (node (lf 1187979) (lf 1026920779927552054) (lf 1187979) (lf 1187979)) (node (lf 4228243495) (lf 1116992771199516724) (lf 4228243495) (lf 4228243495)) (node (lf 53331750363153) (lf 7969669054559328321544) (lf 53331750363153) (lf 53331750363153)) (node (lf 3285391) (lf 909809593470238742) (lf 3285391) (lf 3285391))) (node (node (lf 84023517546408279781031942) (lf 3489988636) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 105015642841255) (lf 900819986669961270) (lf 105015642841255) (lf 105015642841255)) (node (lf 14966964382) (lf 855758701360300040) (lf 14966964382) (lf 14966964382)) (node (lf 3195179) (lf 7305793446681575456800) (lf 3195179) (lf 3195179))) (node (node (lf 12819112095) (lf 136347495596060) (lf 12819112095) (lf 12819112095)) (node (lf 106115624272048) (lf 1026926274868412480) (lf 106115624272048) (lf 106115624272048)) (node (lf 135805726941383) (lf 7010501415318493364236) (lf 135805726941383) (lf 135805726941383)) (node (lf 3473749) (lf 882806693175001126) (lf 3473749) (lf 3473749)))) (node (node (node (lf 188423) (lf 136348770959388) (lf 972881979022901310) (lf 188423)) (node (lf 10920940892388331929636) (lf 15435874344) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 119310502125765) (lf 136354877866086) (lf 119310502125765) (lf 119310502125765)) (node (lf 111830139851395718072385586) (lf 1044916484390387732) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1140957193) (lf 1035933476472012864) (lf 1140957193) (lf 1140957193)) (node (lf 35737416605737) (lf 109956800512052) (lf 35737416605737) (lf 35737416605737)) (node (lf 12544308436063486623812) (lf 7305631303900850290696) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3195149) (lf 7010501423015074758682) (lf 3195149) (lf 3195149))) (node (node (lf 14563942549) (lf 1026915279751708700) (lf 14563942549) (lf 14563942549)) (node (lf 16711688377) (lf 12214550582) (lf 16711688377) (lf 16711688377)) (node (lf 15772459235) (lf 8191264170624869285896) (lf 15772459235) (lf 15772459235)) (node (lf 3506485) (lf 7305658340891777351716) (lf 3506485) (lf 3506485))) (node (node (lf 12953329823) (lf 786460) (lf 12953329823) (lf 12953329823)) (node (lf 14161600707) (lf 13422477384) (lf 14161600707) (lf 14161600707)) (node (lf 57731273269289) (lf 891789697402585100) (lf 57731273269289) (lf 57731273269289)) (node (lf 3440993) (lf 891803991053746214) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 286739) (lf 3162479) (lf 7305766433879904206896) (lf 286739)) (node (lf 29140078370853) (lf 126450682724392) (lf 29140078370853) (lf 29140078370853)) (node (lf 15369543813) (lf 125351037239380) (lf 15369543813) (lf 15369543813)) (node (lf 109412288176133265261609034) (lf 6125039689778361270292) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 221195) (lf 136348770959400) (lf 8560262136579375169606) (lf 221195)) (node (lf 8633913991695749628042) (lf 102266124582956) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 13893198019) (lf 8190984947447971807240) (lf 13893198019) (lf 13893198019)) (node (lf 16712130743) (lf 828752501456273430) (lf 16712130743) (lf 16712130743))) (node (node (lf 5570207763) (lf 1106006) (lf 5570207763) (lf 5570207763)) (node (lf 3691405347) (lf 126450683035700) (lf 3691405347) (lf 3691405347)) (node (lf 53332287348809) (lf 7305658325498614562824) (lf 53332287348809) (lf 53332287348809)) (node (lf 3195163) (lf 6125057710773940551712) (lf 3195163) (lf 3195163))) (node (node (lf 85232590957989897477251082) (lf 1035927976698888220) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 35738356211743) (lf 12482953274) (lf 35738356211743) (lf 35738356211743)) (node (lf 125909316706469) (lf 7453151215494289850380) (lf 125909316706469) (lf 125909316706469)) (node (lf 3178821) (lf 972878685588357156) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1335443) (lf 3473785) (lf 909834889216999492) (lf 1335443)) (node (lf 30239321546787) (lf 12482723880) (lf 30239321546787) (lf 30239321546787)) (node (lf 127007486173379) (lf 125351037239382) (lf 127007486173379) (lf 127007486173379)) (node (lf 61030076833839) (lf 7969732111551181389844) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 139275) (lf 126453166161972) (lf 139275) (lf 139275)) (node (lf 792728653582860428) (lf 1116987273641721900) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 7449731147) (lf 5682272789415183171592) (lf 7449731147) (lf 7449731147)) (node (lf 136904768684216) (lf 8191147084731138834454) (lf 136904768684216) (lf 136904768684216))) (node (node (lf 46732801187861) (lf 15301927012) (lf 46732801187861) (lf 46732801187861)) (node (lf 34638307581975) (lf 7379535399074901999670) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332690034775) (lf 8560081958509419560968) (lf 53332690034775) (lf 53332690034775)) (node (lf 3178789) (lf 7969786161343779700768) (lf 3178789) (lf 3178789))) (node (node (lf 2214846491) (lf 1053947873035026460) (lf 2214846491) (lf 2214846491)) (node (lf 864796144030826654) (lf 1035933474257272896) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 131407277777123) (lf 7010456379322219577356) (lf 131407277777123) (lf 131407277777123)) (node (lf 3260747) (lf 828755801064947750) (lf 3260747) (lf 3260747)))) (node (node (node (lf 10000343173) (lf 105562176487435) (lf 130854232637520) (lf 10000343173)) (node (lf 1035927981531652230) (lf 6443155496) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 57729259986953) (lf 1035953265466703968) (lf 57729259986953) (lf 57729259986953)) (node (lf 15973810352) (lf 1044936278552674324) (lf 15973810352) (lf 15973810352))) (node (node (lf 1695889) (lf 102263910219834) (lf 1695889) (lf 1695889)) (node (lf 11879702695) (lf 1053944574500094004) (lf 11879702695) (lf 11879702695)) (node (lf 12396644407632502259728) (lf 6272586614173472079880) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 3416479) (lf 8560262110191096102934) (lf 3416479) (lf 3416479))) (node (node (lf 819742003734659206) (lf 5771690012) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 135802505322663) (lf 109963377180726) (lf 135802505322663) (lf 135802505322663)) (node (lf 53332287299617) (lf 7305793433487435923464) (lf 53332287299617) (lf 53332287299617)) (node (lf 3326251) (lf 891800692518862880) (lf 3326251) (lf 3326251))) (node (node (lf 14966579355) (lf 126450683002908) (lf 14966579355) (lf 14966579355)) (node (lf 106115221553312) (lf 9150611986836148224064) (lf 106115221553312) (lf 106115221553312)) (node (lf 9076870068535266394310) (lf 7010510422517748121612) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3424599) (lf 972878685722574886) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1237127) (lf 1138716) (lf 8560289153779092930622) (lf 1237127)) (node (lf 1400875) (lf 837764092583641132) (lf 1400875) (lf 1400875)) (node (lf 119310502125705) (lf 666609718516678668) (lf 119310502125705) (lf 119310502125705)) (node (lf 1859795) (lf 6051225692985136201750) (lf 1859795) (lf 1859795))) (node (node (lf 2214731785) (lf 109960223178824) (lf 2214731785) (lf 2214731785)) (node (lf 11215908654132681342992) (lf 1117002666804314164) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 12544308436063486509076) (lf 8191075019440519381000) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3326221) (lf 828753601236353050) (lf 3326221) (lf 3326221))) (node (node (lf 12416458889) (lf 100059182432284) (lf 12416458889) (lf 12416458889)) (node (lf 11585104751532957909034) (lf 12214599734) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 15504007363) (lf 1071931485487497224) (lf 15504007363) (lf 15504007363)) (node (lf 3424567) (lf 8560036937906308562980) (lf 3424567) (lf 3424567))) (node (node (lf 2617548835) (lf 15301640220) (lf 2617548835) (lf 2617548835)) (node (lf 8338874188302428700867) (lf 1035937872303882312) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 66527500509225) (lf 1044912086343876620) (lf 66527500509225) (lf 66527500509225)) (node (lf 3375461) (lf 1044926379995037734) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 1106053) (lf 3342703) (lf 891809488611885104) (lf 1106053)) (node (lf 55528894308389) (lf 837769590141796392) (lf 55528894308389) (lf 55528894308389)) (node (lf 47833655337027) (lf 786516) (lf 47833655337027) (lf 47833655337027)) (node (lf 131407411962027) (lf 7231844334202947633172) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1269899) (lf 94567328546860) (lf 999917870841004112) (lf 1269899)) (node (lf 24741897609229) (lf 9150485875051465343020) (lf 24741897609229) (lf 24741897609229)) (node (lf 1663173) (lf 6051198663690790535176) (lf 1663173) (lf 1663173)) (node (lf 13872496543863466164312) (lf 6272640665065582018582) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 12013707411) (lf 128652189450330) (lf 12013707411) (lf 12013707411)) (node (lf 12282388627) (lf 126450683084852) (lf 12282388627) (lf 12282388627)) (node (lf 66526963769429) (lf 8560036922513145774088) (lf 66526963769429) (lf 66526963769429)) (node (lf 3326235) (lf 7305649331493499338784) (lf 3326235) (lf 3326235))) (node (node (lf 102265185853578) (lf 102260219002908) (lf 102265185853578) (lf 102265185853578)) (node (lf 11732412989545260630046) (lf 126456320278586) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1044961022799544484) (lf 8559955859918876213260) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3342661) (lf 7305766427282834440228) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1089541) (lf 3219847) (lf 1044942878038360132) (lf 1089541)) (node (lf 30239724199971) (lf 109957605818408) (lf 30239724199971) (lf 30239724199971)) (node (lf 1035941177416278150) (lf 15301640278) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 13503516619794991923246) (lf 7231871355800711905300) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 253963) (lf 425995) (lf 253963) (lf 253963)) (node (lf 1433647) (lf 136350985551916) (lf 1433647) (lf 1433647)) (node (lf 13893198023) (lf 6272568599774962565128) (lf 13893198023) (lf 13893198023)) (node (lf 1007725) (lf 999900282413105174) (lf 1007725) (lf 1007725))) (node (node (lf 10000416900) (lf 15435874315) (lf 10000416900) (lf 10000416900)) (node (lf 101717107957927) (lf 9150422830154240180278) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332690001951) (lf 101164197216264) (lf 53332690001951) (lf 53332690001951)) (node (lf 3227943) (lf 909828290536620064) (lf 3227943) (lf 3227943))) (node (node (lf 2080595991) (lf 109957605818396) (lf 2080595991) (lf 2080595991)) (node (lf 175926223028272) (lf 105559559422016) (lf 175926223028272) (lf 175926223028272)) (node (lf 131407277777095) (lf 6272613637970259607564) (lf 131407277777095) (lf 131407277777095)) (node (lf 3211601) (lf 8191120071929467584550) (lf 3211601) (lf 3211601)))) (node (node (node (lf 11074117765) (lf 9328459804) (lf 1044957171689521246) (lf 11074117765)) (node (lf 57727112241189) (lf 128649974726696) (lf 57727112241189) (lf 57727112241189)) (node (lf 57730333745221) (lf 1117019159478976608) (lf 57730333745221) (lf 57730333745221)) (node (lf 974931) (lf 7453376399873705295892) (lf 974931) (lf 974931))) (node (node (lf 1302663) (lf 1053944576715079738) (lf 1302663) (lf 1302663)) (node (lf 12819226795) (lf 105558753935412) (lf 12819226795) (lf 12819226795)) (node (lf 6107603027) (lf 7305604282303086018568) (lf 6107603027) (lf 6107603027)) (node (lf 3383707) (lf 828750302701420570) (lf 3383707) (lf 3383707))) (node (node (lf 10805764233) (lf 128649974317084) (lf 10805764233) (lf 10805764233)) (node (lf 9076653869361651925158) (lf 1053942375477051446) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1859683) (lf 8560172030501967134728) (lf 1859683) (lf 1859683)) (node (lf 3244337) (lf 909815091028377632) (lf 3244337) (lf 3244337))) (node (node (lf 8191210140627843104918) (lf 125351037190172) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 5570601027) (lf 136352327729216) (lf 5570601027) (lf 5570601027)) (node (lf 9076870068535266164902) (lf 828759097855049740) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3391835) (lf 7305766428382346068006) (lf 3391835) (lf 3391835)))) (node (node (node (lf 40134925950981) (lf 109960223064104) (lf 8560181070686570725444) (lf 40134925950981)) (node (lf 90068884478223274941366282) (lf 94564442865708) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 128106595131529) (lf 101166210834470) (lf 128106595131529) (lf 128106595131529)) (node (lf 991349) (lf 7010456384819777716246) (lf 991349) (lf 991349))) (node (node (lf 5436088337) (lf 1117002668079775816) (lf 5436088337) (lf 5436088337)) (node (lf 12953460911) (lf 125351037141044) (lf 12953460911) (lf 12953460911)) (node (lf 52232641470487) (lf 6493992579054663139336) (lf 52232641470487) (lf 52232641470487)) (node (lf 3260687) (lf 8191102050933888303130) (lf 3260687) (lf 3260687))) (node (node (lf 828750302433935496) (lf 6442876956) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 105015911276699) (lf 128655075131446) (lf 105015911276699) (lf 105015911276699)) (node (lf 1876069) (lf 8560289124092278980616) (lf 1876069) (lf 1876069)) (node (lf 3506491) (lf 7305676355290286866468) (lf 3506491) (lf 3506491))) (node (node (lf 6644097059) (lf 15704342556) (lf 6644097059) (lf 6644097059)) (node (lf 55531042021443) (lf 126457259802696) (lf 55531042021443) (lf 55531042021443)) (node (lf 128108608659657) (lf 6051207677487115059220) (lf 128108608659657) (lf 128108608659657)) (node (lf 3506533) (lf 828759099868315690) (lf 3506533) (lf 3506533)))))) (node (node (node (node (node (lf 155653) (lf 3539303) (lf 8191327239711350259754) (lf 155653)) (node (lf 15235063971) (lf 102258474123304) (lf 15235063971) (lf 15235063971)) (node (lf 11953940559313576148996) (lf 126450683002964) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15638241481) (lf 6125012668180596998164) (lf 15638241481) (lf 15638241481))) (node (node (lf 9740205152082650513412) (lf 9060483112) (lf 8560262135479863541828) (lf 9740205152082650513412)) (node (lf 129204227498147) (lf 819749695819005996) (lf 129204227498147) (lf 129204227498147)) (node (lf 1044953874296258696) (lf 6272523563778688778248) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 8121147495) (lf 720658409120333846) (lf 8121147495) (lf 8121147495))) (node (node (lf 10805715081) (lf 126452897726548) (lf 10805715081) (lf 10805715081)) (node (lf 864788446912544912) (lf 6040502324) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 103367511432038939215151174) (lf 8191093033839028895752) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3162391) (lf 891813891624452122) (lf 3162391) (lf 3162391))) (node (node (lf 972878685320413320) (lf 837769590141796380) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 104466155389082) (lf 9150485882748046737466) (lf 104466155389082) (lf 104466155389082)) (node (lf 59930162274341) (lf 6124985642184786214924) (lf 59930162274341) (lf 59930162274341)) (node (lf 3350935) (lf 7010555471708161441828) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1138823) (lf 3506547) (lf 8191327243009885143088) (lf 1138823)) (node (lf 125905692565667) (lf 1035927976698888232) (lf 125905692565667) (lf 125905692565667)) (node (lf 98530627489893313900199942) (lf 1117019159478976596) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 129207784521898) (lf 8560009907512451268628) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 80999653353768227677749252) (lf 1116987274916986924) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 59926403915789) (lf 1116987273641623596) (lf 59926403915789) (lf 59926403915789)) (node (lf 1695823) (lf 7305577260705321746440) (lf 1695823) (lf 1695823)) (node (lf 136905775456441) (lf 747680006884605974) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 12013756563) (lf 125353386082400) (lf 12013756563) (lf 12013756563)) (node (lf 1387172460461703188) (lf 1117018059967332404) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 16711885001) (lf 765686708812726280) (lf 16711885001) (lf 16711885001)) (node (lf 3522845) (lf 7305658338692754096160) (lf 3522845) (lf 3522845))) (node (node (lf 15944730714125) (lf 12482723868) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115691372703) (lf 900825485033406528) (lf 106115691372703) (lf 106115691372703)) (node (lf 61029942616135) (lf 7969669056758351577100) (lf 61029942616135) (lf 61029942616135)) (node (lf 3293511) (lf 7969885242734605287460) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1409392645) (lf 3473789) (lf 999907981276201030) (lf 1409392645)) (node (lf 88859811120685952419553286) (lf 6443139112) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 57729259987013) (lf 786522) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040911023) (lf 7305703368091958116372) (lf 16040911023) (lf 16040911023))) (node (node (lf 647199) (lf 100064618528822) (lf 647199) (lf 647199)) (node (lf 3154468903) (lf 100061598367796) (lf 3154468903) (lf 3154468903)) (node (lf 16040845519) (lf 7305586267904576503816) (lf 16040845519) (lf 16040845519)) (node (lf 3227907) (lf 891795194960723990) (lf 3227907) (lf 3227907))) (node (node (lf 10256777031044682629126) (lf 16644104312) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 101717107859607) (lf 8412580088802280210486) (lf 101717107859607) (lf 101717107859607)) (node (lf 1826974) (lf 7231979435594699227144) (lf 1826974) (lf 1826974)) (node (lf 3457321) (lf 855771895499833376) (lf 3457321) (lf 3457321))) (node (node (lf 6375858207) (lf 125351037141020) (lf 6375858207) (lf 6375858207)) (node (lf 106115691389089) (lf 1026926274868363328) (lf 106115691389089) (lf 106115691389089)) (node (lf 131407143526599) (lf 8560009903114404757516) (lf 131407143526599) (lf 131407143526599)) (node (lf 3375445) (lf 7969786164642314584102) (lf 3375445) (lf 3375445)))) (node (node (node (lf 7231862348606289805445) (lf 9060483100) (lf 7969885257028256448574) (lf 7231862348606289805445)) (node (lf 57727649128485) (lf 136347495694376) (lf 57727649128485) (lf 57727649128485)) (node (lf 57729796874249) (lf 126459138850916) (lf 57729796874249) (lf 57729796874249)) (node (lf 811091) (lf 8781541973183208931348) (lf 811091) (lf 811091))) (node (node (lf 1695919) (lf 105562176667712) (lf 1695919) (lf 1695919)) (node (lf 1450033) (lf 1053947873035026484) (lf 1450033) (lf 1450033)) (node (lf 14161559698) (lf 6272613635771236352008) (lf 14161559698) (lf 14161559698)) (node (lf 3293449) (lf 6125057707475405668378) (lf 3293449) (lf 3293449))) (node (node (lf 14564139159) (lf 837764092583575580) (lf 14564139159) (lf 14564139159)) (node (lf 12953526455) (lf 1116992771199778870) (lf 12953526455) (lf 12953526455)) (node (lf 7181459523) (lf 8560181037701221892104) (lf 7181459523) (lf 7181459523)) (node (lf 3391797) (lf 6272640672762163413028) (lf 3391797) (lf 3391797))) (node (node (lf 10625612834976808796176) (lf 126450683084828) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 14161584323) (lf 13422461000) (lf 14161584323) (lf 14161584323)) (node (lf 57731273498665) (lf 101164465651724) (lf 57731273498665) (lf 57731273498665)) (node (lf 3277151) (lf 882796791798988838) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 155659) (lf 3441003) (lf 972878686393663536) (lf 155659)) (node (lf 12013887651) (lf 5771788328) (lf 12013887651) (lf 12013887651)) (node (lf 15369576645) (lf 125351037190228) (lf 15369576645) (lf 15369576645)) (node (lf 1925227) (lf 7305604288900155785236) (lf 1925227) (lf 1925227))) (node (node (lf 900799099506311300) (lf 126453166161960) (lf 999907975236288582) (lf 900799099506311300)) (node (lf 6862972516324592599178) (lf 837764094328520748) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 12175328513094792527882) (lf 7305541231908302716936) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7986798647) (lf 6125057705276382412822) (lf 7986798647) (lf 7986798647))) (node (node (lf 1204243) (lf 9060483158) (lf 1204243) (lf 1204243)) (node (lf 3557187619) (lf 136347495612468) (lf 3557187619) (lf 3557187619)) (node (lf 53332287348821) (lf 828753600028393480) (lf 53332287348821) (lf 53332287348821)) (node (lf 3293463) (lf 7305793443383040573466) (lf 3293463) (lf 3293463))) (node (node (lf 50031738740763) (lf 100061329932316) (lf 50031738740763) (lf 50031738740763)) (node (lf 35738356244535) (lf 1116994970223018042) (lf 35738356244535) (lf 35738356244535)) (node (lf 107598678076773038304034852) (lf 7010429357724455305228) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3506497) (lf 882806693040783396) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1204363) (lf 3408249) (lf 999903583229689918) (lf 1204363)) (node (lf 1026915284114751620) (lf 864793387331960872) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 98531217821735768159698950) (lf 16643981396) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7315693613) (lf 828752501322055700) (lf 7315693613) (lf 7315693613))) (node (node (lf 11611021453) (lf 9060401204) (lf 11611021453) (lf 11611021453)) (node (lf 95119232770189) (lf 11543461932) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449747535) (lf 8191020976244990836744) (lf 7449747535) (lf 7449747535)) (node (lf 136905708339384) (lf 7305703369191469744150) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 29139004465171) (lf 1138784) (lf 29139004465171) (lf 29139004465171)) (node (lf 34638307680295) (lf 15704342580) (lf 34638307680295) (lf 34638307680295)) (node (lf 12765696389844703002650) (lf 7305703361494888349704) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3277089) (lf 7305676353091263610912) (lf 3277089) (lf 3277089))) (node (node (lf 1279038238836817932) (lf 105559156588572) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 864796144299327662) (lf 105558888316992) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 108203214782563847118798918) (lf 6272586616372495335436) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3162443) (lf 8191327236412815376420) (lf 3162443) (lf 3162443)))) (node (node (node (lf 4630683653) (lf 9059926027) (lf 118759604551760) (lf 4630683653)) (node (lf 819750800901554310) (lf 136347495596072) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 44535120453641) (lf 15435874394) (lf 44535120453641) (lf 44535120453641)) (node (lf 1949928) (lf 891813891221798932) (lf 1949928) (lf 1949928))) (node (node (lf 1187975) (lf 1035927978913873974) (lf 1187975) (lf 1187975)) (node (lf 7449468967) (lf 12214255668) (lf 7449468967) (lf 7449468967)) (node (lf 12396644407632502259728) (lf 8191029983444245594120) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 3318163) (lf 972859988790345750) (lf 3318163) (lf 3318163))) (node (node (lf 12282159251) (lf 102258474024988) (lf 12282159251) (lf 12282159251)) (node (lf 105015642841239) (lf 900819987475267638) (lf 105015642841239) (lf 105015642841239)) (node (lf 53332690018385) (lf 7969849198544423469064) (lf 53332690018385) (lf 53332690018385)) (node (lf 3244331) (lf 882793493264105504) (lf 3244331) (lf 3244331))) (node (node (lf 14966595743) (lf 688156) (lf 14966595743) (lf 14966595743)) (node (lf 106115624272032) (lf 1035933474257371200) (lf 106115624272032) (lf 106115624272032)) (node (lf 135805726941351) (lf 738667310071709708) (lf 135805726941351) (lf 135805726941351)) (node (lf 3490133) (lf 891813892429758502) (lf 3490133) (lf 3490133)))) (node (node (node (lf 319495) (lf 229383) (lf 999903577189777470) (lf 319495)) (node (lf 10920940888539839889416) (lf 15704342568) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 128106595147973) (lf 136355146301546) (lf 128106595147973) (lf 128106595147973)) (node (lf 2023651) (lf 8191327227616722354196) (lf 2023651) (lf 2023651))) (node (node (lf 2214731789) (lf 1116998270033264704) (lf 2214731789) (lf 2214731789)) (node (lf 35737416572945) (lf 109956934729780) (lf 35737416572945) (lf 35737416572945)) (node (lf 12544308436063486623764) (lf 7453205256490795139080) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3244301) (lf 7305649328194964455450) (lf 3244301) (lf 3244301))) (node (node (lf 12416360585) (lf 1035922479140667420) (lf 12416360585) (lf 12416360585)) (node (lf 136352328261814) (lf 1026920777310273590) (lf 136352328261814) (lf 136352328261814)) (node (lf 15369789635) (lf 972852292208951304) (lf 15369789635) (lf 15369789635)) (node (lf 3522869) (lf 747687703466000420) (lf 3522869) (lf 3522869))) (node (node (lf 12953329809) (lf 1035953265466703900) (lf 12953329809) (lf 12953329809)) (node (lf 15235342531) (lf 109957605965896) (lf 15235342531) (lf 15235342531)) (node (lf 66527500738633) (lf 7969885229540465754124) (lf 66527500738633) (lf 66527500738633)) (node (lf 3490145) (lf 7969885243834116915238) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 548883) (lf 3244399) (lf 7305793455477668479024) (lf 548883)) (node (lf 24741763391493) (lf 128649974415400) (lf 24741763391493) (lf 24741763391493)) (node (lf 1026930679425286276) (lf 126450683084884) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 109412288176133265261609002) (lf 6272613642368306118676) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 352267) (lf 1105960) (lf 8560289158177139441734) (lf 352267)) (node (lf 1417261) (lf 105564659515436) (lf 1417261) (lf 1417261)) (node (lf 15772278987) (lf 5534689829625983565832) (lf 15772278987) (lf 15772278987)) (node (lf 16577781943) (lf 7305649325995941199894) (lf 16577781943) (lf 16577781943))) (node (node (lf 1812127763) (lf 704523) (lf 1812127763) (lf 1812127763)) (node (lf 92484965266054652776169490) (lf 128649974726708) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 66526963769431) (lf 747672310303211528) (lf 66526963769431) (lf 66526963769431)) (node (lf 3244315) (lf 6272631663363885400096) (lf 3244315) (lf 3244315))) (node (node (lf 85232590957989897410068490) (lf 1053942375476805660) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 96111964126363120197550110) (lf 12482986042) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 128108474179749) (lf 666609716033650700) (lf 128108474179749) (lf 128108474179749)) (node (lf 3195205) (lf 999900283352629284) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1597587) (lf 3506553) (lf 107764488208452) (lf 1597587)) (node (lf 30239724216359) (lf 105558888153128) (lf 30239724216359) (lf 30239724216359)) (node (lf 927851487757353094) (lf 128649974775894) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 13503516619794991923246) (lf 8560027921910960783380) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 253969) (lf 136348770959412) (lf 253969) (lf 253969)) (node (lf 96768634470540) (lf 11543511084) (lf 96768634470540) (lf 96768634470540)) (node (lf 6375989319) (lf 5903633718300100444168) (lf 6375989319) (lf 6375989319)) (node (lf 1007723) (lf 891813891356016662) (lf 1007723) (lf 1007723))) (node (node (lf 46732801122309) (lf 15301959780) (lf 46732801122309) (lf 46732801122309)) (node (lf 11437512784544503578662) (lf 837769591886659638) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 53332690034767) (lf 882806691161735176) (lf 53332690034767) (lf 53332690034767)) (node (lf 3326245) (lf 855785095008075808) (lf 3326245) (lf 3326245))) (node (node (lf 2214846487) (lf 1116998268757737500) (lf 2214846487) (lf 2214846487)) (node (lf 860289795624386718) (lf 1053947873035190336) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 128108608643271) (lf 7305604284502109274124) (lf 128108608643271) (lf 128108608643271)) (node (lf 3293515) (lf 7010528451209908797478) (lf 3293515) (lf 3293515)))) (node (node (node (lf 11074084997) (lf 9060401163) (lf 999917876880851032) (lf 11074084997)) (node (lf 8486322024707295297670) (lf 125351037157416) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48933703852101) (lf 1053967664244621408) (lf 48933703852101) (lf 48933703852101)) (node (lf 1900720) (lf 7305793440084505690132) (lf 1900720) (lf 1900720))) (node (node (lf 1302667) (lf 102263910252602) (lf 1302667) (lf 1302667)) (node (lf 12819243183) (lf 1116994970222805044) (lf 12819243183) (lf 12819243183)) (node (lf 1513262256791027728) (lf 828747002958528520) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 3449251) (lf 8560289131788860375062) (lf 3449251) (lf 3449251))) (node (node (lf 10805764245) (lf 6442778652) (lf 10805764245) (lf 10805764245)) (node (lf 135802505322647) (lf 100061330178102) (lf 135802505322647) (lf 135802505322647)) (node (lf 1585320401457315920) (lf 882780299124572168) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3522861) (lf 7969885240535582031904) (lf 3522861) (lf 3522861))) (node (node (lf 12819095703) (lf 128649974693916) (lf 12819095703) (lf 12819095703)) (node (lf 1597507) (lf 125357211287616) (lf 1597507) (lf 1597507)) (node (lf 9076870068535266394278) (lf 747674509326467084) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3490135) (lf 999900283486847014) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1368199) (lf 9328558120) (lf 891820483728162884) (lf 1368199)) (node (lf 58826892337187) (lf 900814488306352172) (lf 58826892337187) (lf 58826892337187)) (node (lf 128106595147913) (lf 666609718919331852) (lf 128106595147913) (lf 128106595147913)) (node (lf 1859763) (lf 6125012669280108625942) (lf 1859763) (lf 1859763))) (node (node (lf 3288473609) (lf 109960223260744) (lf 3288473609) (lf 3288473609)) (node (lf 11215908654132681310224) (lf 13422362676) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 52232775721031) (lf 8560009900915381501960) (lf 52232775721031) (lf 52232775721031)) (node (lf 3162383) (lf 7010510430214329516058) (lf 3162383) (lf 3162383))) (node (node (lf 14563942537) (lf 5637570588) (lf 14563942537) (lf 14563942537)) (node (lf 11585104751532957909018) (lf 8486529194683838267446) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15504007331) (lf 8191327221019652587528) (lf 15504007331) (lf 15504007331)) (node (lf 3522871) (lf 6494019616045590200356) (lf 3522871) (lf 3522871))) (node (node (lf 2885984291) (lf 1053968763756265500) (lf 2885984291) (lf 2885984291)) (node (lf 1613893) (lf 1117002666804510792) (lf 1613893) (lf 1613893)) (node (lf 13282128667113555558440) (lf 8191327223218675843084) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3391845) (lf 8191327237512327004198) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 1138821) (lf 3482023) (lf 7969885249331675054128) (lf 1138821)) (node (lf 55528894341157) (lf 100061195714600) (lf 55528894341157) (lf 55528894341157)) (node (lf 47834058006599) (lf 1035953265466703956) (lf 47834058006599) (lf 47834058006599)) (node (lf 131407411765419) (lf 7305631310497920057364) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1400971) (lf 819749699509993516) (lf 1044953867785797712) (lf 1400971)) (node (lf 59926403964965) (lf 109962706092076) (lf 59926403964965) (lf 59926403964965)) (node (lf 13624713357) (lf 6124985639985762959368) (lf 13624713357) (lf 13624713357)) (node (lf 1693419988264583272) (lf 6494001593950499291158) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 14161191059) (lf 737287) (lf 14161191059) (lf 14161191059)) (node (lf 12550824099) (lf 128649974775860) (lf 12550824099) (lf 12550824099)) (node (lf 66526426865737) (lf 6494019600652427411464) (lf 66526426865737) (lf 66526426865737)) (node (lf 3375389) (lf 738678305187987488) (lf 3375389) (lf 3375389))) (node (node (lf 102264984453258) (lf 1026922976333217820) (lf 102264984453258) (lf 102264984453258)) (node (lf 106115691405495) (lf 128655343566906) (lf 106115691405495) (lf 106115691405495)) (node (lf 125909249589412) (lf 8781316788803793485836) (lf 125909249589412) (lf 125909249589412)) (node (lf 3162439) (lf 8560145024297365651492) (lf 3162439) (lf 3162439)))) (node (node (node (lf 872488965) (lf 3375485) (lf 1071964475802632260) (lf 872488965)) (node (lf 56628540203047) (lf 1035937872303685672) (lf 56628540203047) (lf 56628540203047)) (node (lf 1035941177349128326) (lf 15435874390) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16040943847) (lf 7305658332095684329492) (lf 16040943847) (lf 16040943847))) (node (node (lf 385035) (lf 1138740) (lf 385035) (lf 385035)) (node (lf 3288719403) (lf 837769590141796404) (lf 3288719403) (lf 3288719403)) (node (lf 14966972619) (lf 6493929528659879837704) (lf 14966972619) (lf 14966972619)) (node (lf 208915397509228) (lf 1044936278686892054) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 1237015) (lf 15436177510) (lf 1237015) (lf 1237015)) (node (lf 101717107957911) (lf 102266795671606) (lf 101717107957911) (lf 101717107957911)) (node (lf 52232909938767) (lf 972878683709308936) (lf 52232909938767) (lf 52232909938767)) (node (lf 3260711) (lf 101165807829024) (lf 3260711) (lf 3260711))) (node (node (lf 4228112411) (lf 1035937872303685660) (lf 4228112411) (lf 4228112411)) (node (lf 175926223028256) (lf 1026926274868330560) (lf 175926223028256) (lf 175926223028256)) (node (lf 131407277777063) (lf 828750301761896460) (lf 131407277777063) (lf 131407277777063)) (node (lf 3244369) (lf 8560054953404329705510) (lf 3244369) (lf 3244369)))) (node (node (node (lf 13221601413) (lf 94567328481308) (lf 7305793463174249873470) (lf 13221601413)) (node (lf 26940786663433) (lf 136347495645224) (lf 26940786663433) (lf 26940786663433)) (node (lf 48933166948361) (lf 15435874400) (lf 48933166948361) (lf 48933166948361)) (node (lf 974899) (lf 891794095449096212) (lf 974899) (lf 974899))) (node (node (lf 1433735) (lf 1116994971498381370) (lf 1433735) (lf 1433735)) (node (lf 16040452267) (lf 105558888153140) (lf 16040452267) (lf 16040452267)) (node (lf 5704933443) (lf 693629114774667272) (lf 5704933443) (lf 5704933443)) (node (lf 3178761) (lf 7010483408616565243930) (lf 3178761) (lf 3178761))) (node (node (lf 12416458903) (lf 136347495235612) (lf 12416458903) (lf 12416458903)) (node (lf 9076653869361651925142) (lf 1116992771199762486) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6913040483) (lf 8781532959386884407304) (lf 6913040483) (lf 6913040483)) (node (lf 3309873) (lf 972865486348484640) (lf 3309873) (lf 3309873))) (node (node (lf 1318945) (lf 126450683035676) (lf 1318945) (lf 1318945)) (node (lf 6644342851) (lf 109956934828104) (lf 6644342851) (lf 6644342851)) (node (lf 9076870067985174806694) (lf 7010555458514021908492) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3440987) (lf 7453340380972290916390) (lf 3440987) (lf 3440987)))) (node (node (node (lf 40134926016521) (lf 109960491499560) (lf 972885277557784644) (lf 40134926016521)) (node (lf 90068884532267569981440010) (lf 1026915279751774252) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 128107668906121) (lf 5460866824533992112136) (lf 128107668906121) (lf 128107668906121)) (node (lf 958565) (lf 693636811356061718) (lf 958565) (lf 958565))) (node (node (lf 5436219409) (lf 13422878792) (lf 5436219409) (lf 5436219409)) (node (lf 106114751766673) (lf 126450682986548) (lf 106114751766673) (lf 106114751766673)) (node (lf 47834326425623) (lf 828752500516749320) (lf 47834326425623) (lf 47834326425623)) (node (lf 3293455) (lf 6494019610548032061466) (lf 3293455) (lf 3293455))) (node (node (lf 972865490509791368) (lf 125351036878876) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 105015911211163) (lf 136351656640566) (lf 105015911211163) (lf 105015911211163)) (node (lf 59930162520133) (lf 5534689831825006821388) (lf 59930162520133) (lf 59930162520133)) (node (lf 3244351) (lf 7453250307880231714852) (lf 3244351) (lf 3244351))) (node (node (lf 87650737709102135901454371) (lf 16643981340) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 55531042054213) (lf 128656283091016) (lf 55531042054213) (lf 55531042054213)) (node (lf 16712016103) (lf 7305586274501646270484) (lf 16712016103) (lf 16712016103)) (node (lf 3539301) (lf 7305703380186586021930) (lf 3539301) (lf 3539301)))))) (node (node (node (node (node (lf 286725) (lf 3228009) (lf 882806693846089776) (lf 286725)) (node (lf 11476983971) (lf 105557411659816) (lf 11476983971) (lf 11476983971)) (node (lf 11953940565910645915652) (lf 128649974693972) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 136904835899593) (lf 6272586620770541846548) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 9740205152083120300038) (lf 125353386082344) (lf 909835981749305414) (lf 9740205152083120300038)) (node (lf 129205167038635) (lf 819749695953223724) (lf 129205167038635) (lf 129205167038635)) (node (lf 1044953874296242312) (lf 828739306377019400) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 8121147479) (lf 7969714098252183502870) (lf 8121147479) (lf 8121147479))) (node (node (lf 11879456905) (lf 1106004) (lf 11879456905) (lf 11879456905)) (node (lf 1466419) (lf 6443155508) (lf 1466419) (lf 1466419)) (node (lf 103367511432038939215151126) (lf 8560027915313891016712) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3211543) (lf 101165405175834) (lf 3211543) (lf 3211543))) (node (node (lf 1269787) (lf 864791188308672540) (lf 1269787) (lf 1269787)) (node (lf 102816283967642) (lf 109963645616186) (lf 102816283967642) (lf 102816283967642)) (node (lf 107598678076773038304280644) (lf 6272559594774731063308) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3375425) (lf 7305703376888051138596) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1204359) (lf 3539315) (lf 891817192172601406) (lf 1204359)) (node (lf 125905692565637) (lf 1053942375476805672) (lf 125905692565637) (lf 125905692565637)) (node (lf 98531217785703672605851654) (lf 15435874388) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1071985919098699946) (lf 8781370836397368541204) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 9887580933094851559428) (lf 100059182432263) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 11068532859376786292772) (lf 11543412780) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 5436465227) (lf 7453151213295266594824) (lf 5436465227) (lf 5436465227)) (node (lf 136905775325369) (lf 7969741119849947774998) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 14161240211) (lf 126452897726560) (lf 14161240211) (lf 14161240211)) (node (lf 11363716796102272647188) (lf 15301640244) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 16644776136) (lf 8191120055436793167880) (lf 16644776136) (lf 16644776136)) (node (lf 3178785) (lf 747685504442744864) (lf 3178785) (lf 3178785))) (node (node (lf 18143888187405) (lf 900825483422728220) (lf 18143888187405) (lf 18143888187405)) (node (lf 105015911309487) (lf 8486403099391829803072) (lf 105015911309487) (lf 105015911309487)) (node (lf 61029942616103) (lf 8559964867118130970636) (lf 61029942616103) (lf 61029942616103)) (node (lf 3342663) (lf 8560181053094384680996) (lf 3342663) (lf 3342663)))) (node (node (node (lf 2483134469) (lf 3506557) (lf 1044943977549987910) (lf 2483134469)) (node (lf 88859811120685952352403462) (lf 125351037141032) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 40136939708425) (lf 1117018059967332442) (lf 40136939708425) (lf 40136939708425)) (node (lf 131407411994831) (lf 792714903646765076) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 647215) (lf 100064886997046) (lf 647215) (lf 647215)) (node (lf 4228243499) (lf 100062001020980) (lf 4228243499) (lf 4228243499)) (node (lf 1071978770998051014) (lf 7453160220494521352200) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 3252619) (lf 7969885235038023893014) (lf 3252619) (lf 3252619))) (node (node (lf 10256777044238822162438) (lf 16644137080) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 135802102669479) (lf 8486367065097252634678) (lf 135802102669479) (lf 135802102669479)) (node (lf 14966964382) (lf 7305766411889671651336) (lf 14966964382) (lf 14966964382)) (node (lf 3522857) (lf 7969849211738563002400) (lf 3522857) (lf 3522857))) (node (node (lf 10805829787) (lf 126450682986524) (lf 10805829787) (lf 10805829787)) (node (lf 106115691323553) (lf 1116998268757950528) (lf 106115691323553) (lf 106115691323553)) (node (lf 131407143526567) (lf 6272631652368769122316) (lf 131407143526567) (lf 131407143526567)) (node (lf 3391829) (lf 8560081975002093977638) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1105927) (lf 125353654517788) (lf 8191246185913173721150) (lf 1105927)) (node (lf 57727112224777) (lf 786472) (lf 57727112224777) (lf 57727112224777)) (node (lf 57730333745161) (lf 128658162139236) (lf 57730333745161) (lf 57730333745161)) (node (lf 811059) (lf 972858889278717972) (lf 811059) (lf 811059))) (node (node (lf 7600842271574581133446) (lf 105562445135936) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 26941189365801) (lf 1116998268757737524) (lf 26941189365801) (lf 26941189365801)) (node (lf 46734814781461) (lf 828750301493461000) (lf 46734814781461) (lf 46734814781461)) (node (lf 3326217) (lf 6272631660065350516762) (lf 3326217) (lf 3326217))) (node (node (lf 10805747849) (lf 94563637493788) (lf 10805747849) (lf 10805747849)) (node (lf 136902151184567) (lf 12214517814) (lf 136902151184567) (lf 136902151184567)) (node (lf 7181459491) (lf 8781541966586139164680) (lf 7181459491) (lf 7181459491)) (node (lf 3424565) (lf 6494001601647080685604) (lf 3424565) (lf 3424565))) (node (node (lf 10625756950164884652048) (lf 128649974775836) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 15235326147) (lf 109957605933128) (lf 15235326147) (lf 15235326147)) (node (lf 66527500755017) (lf 8560145011103226118156) (lf 66527500755017) (lf 66527500755017)) (node (lf 3318163) (lf 7969876236634862157862) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 286731) (lf 3457387) (lf 999900284157935664) (lf 286731)) (node (lf 15235113123) (lf 6040223784) (lf 15235113123) (lf 15235113123)) (node (lf 13490495621) (lf 136347495645268) (lf 13490495621) (lf 13490495621)) (node (lf 61030076801099) (lf 693635711844433940) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 1138699) (lf 128652189450280) (lf 1044943972181082182) (lf 1138699)) (node (lf 8633859947400709554314) (lf 8412553061706957799468) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12175328519692063694858) (lf 630578719991365640) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 7986667575) (lf 6272631657866327261206) (lf 7986667575) (lf 7986667575))) (node (node (lf 1543675923) (lf 126452897726550) (lf 1543675923) (lf 1543675923)) (node (lf 3557187603) (lf 704564) (lf 3557187603) (lf 3557187603)) (node (lf 48934106603593) (lf 7010510420318724866056) (lf 48934106603593) (lf 48934106603593)) (node (lf 3326231) (lf 891797393983979546) (lf 3326231) (lf 3326231))) (node (node (lf 85231410240267290920763402) (lf 100061598367772) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 35738356244527) (lf 12482936890) (lf 35738356244527) (lf 35738356244527)) (node (lf 128108474425541) (lf 7231790286609372577804) (lf 128108474425541) (lf 128108474425541)) (node (lf 3522881) (lf 891813892295540772) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1335435) (lf 3424633) (lf 1044939579503476798) (lf 1335435)) (node (lf 125355399856260) (lf 102260353220648) (lf 125355399856260) (lf 125355399856260)) (node (lf 127007083520195) (lf 136347495645270) (lf 127007083520195) (lf 127007083520195)) (node (lf 1639370194860933164) (lf 7305649324896429572116) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 11610988677) (lf 125353654517812) (lf 11610988677) (lf 11610988677)) (node (lf 97318390243469) (lf 1026915279752134700) (lf 97318390243469) (lf 97318390243469)) (node (lf 5302214727) (lf 8559955857719852957704) (lf 5302214727) (lf 5302214727)) (node (lf 136905708208312) (lf 792716003158392854) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 46731190509587) (lf 1035953267949748324) (lf 46731190509587) (lf 46731190509587)) (node (lf 34638307680279) (lf 16643981364) (lf 34638307680279) (lf 34638307680279)) (node (lf 12765696388194831515674) (lf 792708306576998408) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3293473) (lf 828759099197227040) (lf 3293473) (lf 3293473))) (node (node (lf 1279039888305586188) (lf 1026926274868150300) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 864796144299327646) (lf 105559559405632) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 108203214782563847118798886) (lf 6493947545257412608012) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3195211) (lf 8560289139485441769508) (lf 3195211) (lf 3195211)))) (node (node (node (lf 4630814725) (lf 9060024331) (lf 122058139484240) (lf 4630814725)) (node (lf 1035923583015338118) (lf 688168) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 57730333745223) (lf 15704342618) (lf 57730333745223) (lf 57730333745223)) (node (lf 15973810352) (lf 101165002522644) (lf 15973810352) (lf 15973810352))) (node (node (lf 1302673) (lf 1053942377691824182) (lf 1302673) (lf 1302673)) (node (lf 7449600047) (lf 864793387331960884) (lf 7449600047) (lf 7449600047)) (node (lf 1513254010252492816) (lf 8559964864919107715080) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 3326211) (lf 1044917583902015510) (lf 3326211) (lf 3326211))) (node (node (lf 12282224791) (lf 105557411561500) (lf 12282224791) (lf 12282224791)) (node (lf 100617327796375) (lf 8486403093894271664182) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332690018337) (lf 8191210127429340741640) (lf 53332690018337) (lf 53332690018337)) (node (lf 3260715) (lf 7969876233336327274528) (lf 3260715) (lf 3260715))) (node (node (lf 10671579287) (lf 6443155484) (lf 10671579287) (lf 10671579287)) (node (lf 106115624206496) (lf 1116998268757999680) (lf 106115624206496) (lf 106115624206496)) (node (lf 131407143297191) (lf 6272640659568023879692) (lf 131407143297191) (lf 131407143297191)) (node (lf 3539285) (lf 909828290939273254) (lf 3539285) (lf 3539285)))) (node (node (node (lf 581639) (lf 1105948) (lf 1044939574134571070) (lf 581639)) (node (lf 10920940892388331929608) (lf 16643981352) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 110514274869385) (lf 891787500862357512) (lf 110514274869385) (lf 110514274869385)) (node (lf 2023635) (lf 8560289130689348747284) (lf 2023635) (lf 2023635))) (node (node (lf 3288473613) (lf 12886007872) (lf 3288473613) (lf 3288473613)) (node (lf 91880723694654925561987088) (lf 1026930672914726964) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 102762974708232082422267924) (lf 720650712538939400) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 3260685) (lf 8560027925209495666714) (lf 3260685) (lf 3260685))) (node (node (lf 14563844233) (lf 1053936877918584860) (lf 14563844233) (lf 14563844233)) (node (lf 1531963) (lf 1035927976699232310) (lf 1531963) (lf 1531963)) (node (lf 15369789603) (lf 999873890375827464) (lf 15369789603) (lf 15369789603)) (node (lf 3359031) (lf 7969741127546529169444) (lf 3359031) (lf 3359031))) (node (node (lf 105563922088080) (lf 1053967664244621340) (lf 105563922088080) (lf 105563922088080)) (node (lf 14161633475) (lf 1117002666804461640) (lf 14161633475) (lf 14161633475)) (node (lf 66527500738601) (lf 8560181039900245147660) (lf 66527500738601) (lf 66527500738601)) (node (lf 3514795) (lf 8560181054193896308774) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 548899) (lf 3285391) (lf 882802289357127728) (lf 548899)) (node (lf 55528357437477) (lf 136347495333928) (lf 55528357437477) (lf 55528357437477)) (node (lf 1630279) (lf 128649974775892) (lf 1630279) (lf 1630279)) (node (lf 109412288167125515646877738) (lf 828750302298767380) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 614411) (lf 327691) (lf 999910174259544138) (lf 614411)) (node (lf 26941055131685) (lf 900814489111822380) (lf 26941055131685) (lf 26941055131685)) (node (lf 15772246211) (lf 5682263782215928414216) (lf 15772246211) (lf 15772246211)) (node (lf 136356019617974) (lf 738672807629848598) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 10134659219) (lf 1138774) (lf 10134659219) (lf 10134659219)) (node (lf 12550856883) (lf 737332) (lf 12550856883) (lf 12550856883)) (node (lf 66526426882121) (lf 7969741112153366380552) (lf 66526426882121) (lf 66526426882121)) (node (lf 3277083) (lf 828752502127362080) (lf 3277083) (lf 3277083))) (node (node (lf 837756402512576650) (lf 1116992771199516700) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 11732417495893935505438) (lf 12483035194) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 127558718603460) (lf 7969660049559096819724) (lf 127558718603460) (lf 127558718603460)) (node (lf 3227973) (lf 1044936279626416164) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1597603) (lf 3539321) (lf 972885284000301124) (lf 1597603)) (node (lf 56628003282983) (lf 1116998268757737512) (lf 56628003282983) (lf 56628003282983)) (node (lf 8486430125394151096454) (lf 136347495694422) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1648378493627121710) (lf 6494001592850987663380) (lf 1648378493627121710) (lf 1648378493627121710))) (node (node (lf 385041) (lf 425991) (lf 385041) (lf 385041)) (node (lf 95119165653132) (lf 125355869110316) (lf 95119165653132) (lf 95119165653132)) (node (lf 7449731143) (lf 6051207670890045292552) (lf 7449731143) (lf 7449731143)) (node (lf 1007707) (lf 101165136740374) (lf 1007707) (lf 1007707))) (node (node (lf 10182836931262867980292) (lf 1117019160754192486) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 11437512784544503578646) (lf 837769592289312822) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 53332690034719) (lf 891813890416492552) (lf 53332690034719) (lf 53332690034719)) (node (lf 3162407) (lf 882806692772347936) (lf 3162407) (lf 3162407))) (node (node (lf 4228128799) (lf 12885426204) (lf 4228128799) (lf 4228128799)) (node (lf 1581121) (lf 1116998268757901376) (lf 1581121) (lf 1581121)) (node (lf 128108608643239) (lf 693631313797922828) (lf 128108608643239) (lf 128108608643239)) (node (lf 3342667) (lf 7453250308979743342630) (lf 3342667) (lf 3342667)))) (node (node (node (lf 13221568645) (lf 9060483083) (lf 1044953873154637912) (lf 13221568645)) (node (lf 26940786663461) (lf 136347495612456) (lf 26940786663461) (lf 26940786663461)) (node (lf 57729796874309) (lf 1117018059967332448) (lf 57729796874309) (lf 57729796874309)) (node (lf 1007735) (lf 882786896194338836) (lf 1007735) (lf 1007735))) (node (node (lf 1433739) (lf 102263910301754) (lf 1433739) (lf 1433739)) (node (lf 16040468655) (lf 12482723892) (lf 16040468655) (lf 16040468655)) (node (lf 1728595) (lf 7010456377123196321800) (lf 1728595) (lf 1728595)) (node (lf 3514795) (lf 6125039693076896153626) (lf 3514795) (lf 3514795))) (node (node (lf 10134659209) (lf 125351036780572) (lf 10134659209) (lf 10134659209)) (node (lf 135801968320663) (lf 100062001266742) (lf 135801968320663) (lf 135801968320663)) (node (lf 1585320401457315872) (lf 7969876220142187741192) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3178801) (lf 8191246169420499304480) (lf 3178801) (lf 3178801))) (node (node (lf 14966579351) (lf 136347495612444) (lf 14966579351) (lf 14966579351)) (node (lf 4765294659) (lf 126456722931776) (lf 4765294659) (lf 4765294659)) (node (lf 8781695141208057757862) (lf 7969741114352389636108) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3277145) (lf 1044936279760633894) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1630343) (lf 100059182333963) (lf 7969885260326791331908) (lf 1630343)) (node (lf 58827831877675) (lf 94563637559340) (lf 58827831877675) (lf 58827831877675)) (node (lf 128107668906181) (lf 101166076616740) (lf 128107668906181) (lf 128107668906181)) (node (lf 1728691) (lf 6272586621870053474326) (lf 1728691) (lf 1728691))) (node (node (lf 5435957257) (lf 1026930675263766600) (lf 5435957257) (lf 5435957257)) (node (lf 106114751783085) (lf 5772050484) (lf 106114751783085) (lf 106114751783085)) (node (lf 52232775720983) (lf 6125057697579801018376) (lf 52232775720983) (lf 52232775720983)) (node (lf 3211535) (lf 7305658335394219212826) (lf 3211535) (lf 3211535))) (node (node (lf 14564139169) (lf 5771788316) (lf 14564139169) (lf 14564139169)) (node (lf 11585104749883086422042) (lf 125356540198966) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 15772442819) (lf 8560262102494514708488) (lf 15772442819) (lf 15772442819)) (node (lf 3359035) (lf 828755800930730020) (lf 3359035) (lf 3359035))) (node (node (lf 2886000675) (lf 15435874332) (lf 2886000675) (lf 2886000675)) (node (lf 46734143692867) (lf 13422559304) (lf 46734143692867) (lf 46734143692867)) (node (lf 15638257893) (lf 8560289126291302236172) (lf 15638257893) (lf 15638257893)) (node (lf 3424613) (lf 8560262118987189125158) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 1204357) (lf 3359091) (lf 8191246178216592326704) (lf 1204357)) (node (lf 55528357404677) (lf 100061329932328) (lf 55528357404677) (lf 55528357404677)) (node (lf 56630151028807) (lf 1053967664244621396) (lf 56630151028807) (lf 56630151028807)) (node (lf 130857656139978) (lf 720657309608706068) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 1663115) (lf 837764098019508268) (lf 1071975465952673872) (lf 1663115)) (node (lf 26941055082509) (lf 94564443127852) (lf 26941055082509) (lf 26941055082509)) (node (lf 1663117) (lf 6493920521460625080328) (lf 1663117) (lf 1663117)) (node (lf 1693419988264583256) (lf 828753600967917590) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 10403111059) (lf 1106010) (lf 10403111059) (lf 10403111059)) (node (lf 12550824083) (lf 786484) (lf 12550824083) (lf 12550824083)) (node (lf 66526963769417) (lf 7010528434717234380808) (lf 66526963769417) (lf 66526963769417)) (node (lf 3391773) (lf 8560027928508030550048) (lf 3391773) (lf 3391773))) (node (node (lf 837756402512576650) (lf 1035930175722176540) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 106115691405487) (lf 136351925076026) (lf 106115691405487) (lf 106115691405487)) (node (lf 127558718357668) (lf 5682272791614206427148) (lf 127558718357668) (lf 127558718357668)) (node (lf 3211591) (lf 882795692287361060) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1409359877) (lf 3391869) (lf 909835988728627270) (lf 1409359877)) (node (lf 88858040197222780681601030) (lf 1117002666804314152) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1646665) (lf 16643981398) (lf 1646665) (lf 1646665)) (node (lf 16040943823) (lf 747678907372978196) (lf 16040943823) (lf 16040943823))) (node (node (lf 647179) (lf 837769595577647158) (lf 647179) (lf 647179)) (node (lf 3288719399) (lf 864791188308672564) (lf 3288719399) (lf 3288719399)) (node (lf 16040714443) (lf 828744803935240200) (lf 16040714443) (lf 16040714443)) (node (lf 3162371) (lf 8191210135125922136086) (lf 3162371) (lf 3162371))) (node (node (lf 47830836371475) (lf 1117021359777448042) (lf 47830836371475) (lf 47830836371475)) (node (lf 105015777091751) (lf 7379562420672666271798) (lf 105015777091751) (lf 105015777091751)) (node (lf 12913153249393488019486) (lf 999900281473581064) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3309863) (lf 972878685319921696) (lf 3309863) (lf 3309863))) (node (node (lf 6375596059) (lf 1117002666804314140) (lf 6375596059) (lf 6375596059)) (node (lf 1441187619047604256) (lf 1035933474257289280) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 135805324288199) (lf 7010483400919983849484) (lf 135805324288199) (lf 135805324288199)) (node (lf 3260753) (lf 8781415882289246978086) (lf 3260753) (lf 3260753)))) (node (node (node (lf 11074183301) (lf 9328558108) (lf 882809985938522174) (lf 11074183301)) (node (lf 57727649128487) (lf 737320) (lf 57727649128487) (lf 57727649128487)) (node (lf 57729259970569) (lf 1117021358502264928) (lf 57729259970569) (lf 57729259970569)) (node (lf 1007715) (lf 7969885233938512265236) (lf 1007715) (lf 1007715))) (node (node (lf 1695879) (lf 12483354682) (lf 1695879) (lf 1695879)) (node (lf 12819226791) (lf 105559156588596) (lf 12819226791) (lf 12819226791)) (node (lf 5704933395) (lf 8191047997842755108872) (lf 5704933395) (lf 5704933395)) (node (lf 3211529) (lf 7305631313796454940698) (lf 3211529) (lf 3211529))) (node (node (lf 14563942551) (lf 327708) (lf 14563942551) (lf 14563942551)) (node (lf 9076626847213796245654) (lf 12214501430) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 7181475939) (lf 891787498379329544) (lf 7181475939) (lf 7181475939)) (node (lf 3326257) (lf 1044923081460154400) (lf 3326257) (lf 3326257))) (node (node (lf 53330676293663) (lf 128649974726684) (lf 53330676293663) (lf 53330676293663)) (node (lf 5033746499) (lf 109957605916744) (lf 5033746499) (lf 5033746499)) (node (lf 1908841) (lf 7305703363693911605260) (lf 1908841) (lf 1908841)) (node (lf 3473755) (lf 8191210143922015158310) (lf 3473755) (lf 3473755)))) (node (node (node (lf 9740061023700435124228) (lf 9060384808) (lf 999906875724660804) (lf 9740061023700435124228)) (node (lf 102816082665643) (lf 1035922479140732972) (lf 102816082665643) (lf 102816082665643)) (node (lf 1044953874296258756) (lf 5534653800828964536328) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 958549) (lf 8191048005539336503318) (lf 958549) (lf 958549))) (node (node (lf 9731940489) (lf 13422911560) (lf 9731940489) (lf 9731940489)) (node (lf 12953460909) (lf 128649974677556) (lf 12953460909) (lf 12953460909)) (node (lf 52232641372183) (lf 7305649318299359805448) (lf 52232641372183) (lf 52232641372183)) (node (lf 3326223) (lf 7010528444612839030810) (lf 3326223) (lf 3326223))) (node (node (lf 972878685320429716) (lf 126450682724380) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 102816351084699) (lf 7379562422871689527354) (lf 102816351084699) (lf 102816351084699)) (node (lf 59930430971973) (lf 5682263784414951669772) (lf 59930430971973) (lf 59930430971973)) (node (lf 3277119) (lf 8560054952304818077732) (lf 3277119) (lf 3277119))) (node (node (lf 11208532131) (lf 837764092583575592) (lf 11208532131) (lf 11208532131)) (node (lf 55530236715013) (lf 136352864600136) (lf 55530236715013) (lf 55530236715013)) (node (lf 15638257865) (lf 675621313334919188) (lf 15638257865) (lf 15638257865)) (node (lf 3359079) (lf 891813892698193962) (lf 3359079) (lf 3359079)))))))
set_option maxRecDepth 524288 in
private def p34590 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bd441c86dd0106001c11852038602039a900c83b0f5e122a8ffc06923fd455e0649157028947fe0408009084947f61a883b48933027c24c51fb80ea0b4c07351f988b213328fac1bd012647d28fbc3330e7d47d608a833322f547ce22684cea3e300f405446fd81921bf48f7c7e7103218e28f6c2d30ca147ae8be874ca1b3097486c51e7894e01a41ef91e6a3d301a48f3c44d084d436686c912ca22b032488a86f4a3cb032437c917d01051bfe37f80c8a3c701a40a251e18bee08ba8efc61109214776195824ca3b715442a2479da22a1e728ecd17d0f791b1e03486c6a3af1bd40644231846209028e5d1cb0191436686c82f490432104410866aa3ab01a412c804100fd474e17f83cea3a345f43ad5127a24e021a8e7c0690086117c04051cd87720bd289ac55109a51cfe03491610fce1cfc11f8013000e44d28b0c0690dca1c348b05155a2aa09128e5c6fb0eff205c3bf513b819244ec0f451c9852a0c128e3c115037602541b88333031e46b48e2d1590e29450600c80c922821b0a3a8c7e70ea1470e16b86488f2f20a43cb51c1845608bc8dfc20105691e9e3c287a68e6f1cdc06451bd80b60ab48ddc201045146e637b80c88a8b032426985450de946de8cc83c0a36b45fc0f251b385fe0ad28a4c1ff229146c603480eb014a02048d7d17d0dd946b608a814284f30dc413c452d89c214cc296512380ea448a8d5c2d5076146a604a8278a34f0bac1e051a58bbe468e321864ca34304ac285817c8ef321043bc519fa2b21caa3a7c8170e9d46763e187850de5466e08182af060945be04c8103055e45ba8ccc82f0f15465e169824ca32b1a748c9c6bd105a210441f4745903a1d1236bc6d70f99448e1699122a32343a42ab47db90821f6a8c7c6890d3a0cd412f83baa31b0b943bbc5df0c62193a36dc6db0eed20be418882ea3171bf406447c790821f1a8c4c68106160c928c3c30b064546160e883b48da71b4c35e518385ca19428c0c4c50a8d45e6340830b22f11d2e06491410e951d2641c87488e7720a439d517f8e5645f641486e0a2e301b412e9170a2f701ac0649157029545e619190ff06e945de4258776a2eb038c1da51738d020c8c88c869ca2bb1d2c8ae82f0a2e300fc03f46eb90761baa894d12905e142c633586bd2162207a8b7c05b016145b639c916b90761d2a8aad1550e7545960369164a2a306cc0d180c9014e1cde37a88390dd11b46077829f05e11b363d380c90da21bfa360c7370e7e1b0436686dd0f4a45423d0c6f901911b1e06486f50df21b0436386dd0f4245468a88082a2d320a43d051678eba0bc28b2c1f70481458e1ef84ff0859458603f80050285457e375915d90761d628add15701911b2e36580c8a2b320a438451578e12455641486f88d971b2c37d515381921bf4179875d8d9a1d728a8c009084d453e02d82288e0b20e4382514d80d60104079914b80fe449e06491270db9452616f8075067e0932385c8170e2d1b2e365870b028544c68988736a28f06ec0a1514590721cda389c83b0e25450e41c879ca28320ec37b513f878e0ec289ec72703cd44ee89387268337026c0cd5139819e0c1289bc70b102e1cf289ac14300fe44ce382913190721b72860c09f218144be366873e84631cfc06486cd0df908ae11580210461067e04d819ea25b07dc11f419f823e067a895c2ef225303243ab912790721bd2892c07505be448e0ff824ca24301d416f81ff049d447e03b83e1087120f6011803704510ebe41e86bc875b0ebc07083ac8eeb038c1d846d98db21dd287fd0ff0eed4476104820b0cf13a9e11c8ea68daf1b5c41a511b831606a288cc82d0ecb21043b246d5905e1b543c583baa22f0b941dd51158d821ee426751138d16108428251118d260da4357510983b244241d8510f8d260d9c3575103a206155a3c3d0c500711b6e36d8787077944361de833722171e1c3b7c84b0edd44260728548a20f149487951058c121932881c7c710821fa2880c1e107791d9e3b383bd0daa1e2a87fc84b0ec5431e19286bd218e1d9a34fc67b0d3d43f61848239066943ee39087c990621f223bdc7e10fde1dea87cc7c50fb3212c3ec50f78fb2212c41550f58bfa1aaa879c6090d551f4642587d0a1e320c43b350ef86060bec07350ed85b60a32875c2d9051d43a641788310fd5439e33f850f09b213aa872c20304020e1a871c383070e027410082db051d438626090bca1bf027c25d83e90931437686e8d6d0896358286ed0d51ae2113c6af50db85e2436639b88390ead435e06780d30a85435623084491ac910d603b8434a1a7002400280010952112427c8425028a43463d190cf902e1c2a866c4370b7f16d42df8678a197036406f8038a1931af43fb90c79062210a862c203040a19e2861c077097610d2860c4bd093142fe26280e6a17b07342a150bb894e134285cc0cd01b607ba85bc0e103dd42d60388107011942ce038847b0119151641c87b88a8315140718540979f1af41dd883f10821e22369c8430daa1d9c41f86d3105a2f3a858c84b107942be33d869d0b1242b641687f590821fd2855c5cf178142a60938198a14f19ec344869e979f1a7c32e83229783081c16c8254974b1adc29984e10a552e8e5d185150a2e2e925d1cba30a3e2eea5d4cbc1179e144c5d450a5847209aa34dc67b0d35) (ReplayFast.packedGroup 6 0x75407352a187860c1294fc03d08b24a3294ec46301024a6e37392998f86134a94bc03d0346029a885d10b07754a560d280a6a52718fc311513d8e0a44f2948c56b0b2d4a3e0ea82d507860d041d5522780e6489a946c36101014a2e16487a0a5131d44378881aa50f0ecc942c317070d0e861d080e6a17f076485f528387ae1092940c63f01cd49fe08b8152a4fb079c05387298dd61ca293dc241002e109a1a6c355069a19e293cc4c1087942fe17190bea4ef130421d52758ad61892939c7030dd949c68bf81e6a4df130421a526d8dda029a935c03d00fd49a61858372a4cf1f0c26a50ffa30e43fc1b9526586560eaa931c037045d1c063808727026e079419192618eca497e3c483baa4bb11b421a525b8b7610f292cc14524af433c364525581a2033c1d85253a2ee0eba928c3e10869493e2318086a49b0afc2d390db0481492e0a287050e01471627f814a832305148e28190a49307642a152478fce18da922c3e10879490e3ae82f4a483168421e523f86de063a91ed17d010548ee26183e1086d48b61eb8426a42f130c073520d87c247e62368414a3eb0b8c1d951f38b2a10528f8c50523d31f543b046ef822a06cc37686e90dde4564388872d0286063c0f2832b23c70dbc1db83aaa3bf0f8420a51dd8dd602a28ebc6bd0f1e0ef21f3c3e707ca19e28e6c1bf0fdd46c603f9179a266451a8b1c4ad099d45763b78762a2ab0af414b81f522ba09ea1b0c6df0dd6029a1acc3590ce20d8237cc0750df114f60e2853ca29b12e431c513581224772118c06d046143760369154a19b01dc86650d981fa47ca86ac4af24192ea615f90d88d8301bc360484b836a453213cc09504f1212607b91f8908f12ac89a484585824732421c09723bd210616591f4907f12c48b1483b812246c241cc5df21b920c65d18ba8905306d491646fb80e21bea413c077242d208e0da91e2903b12a48f4481b812247c240cc6b922f1204e23190d4810701a4041407f80d201fa042c069010902060348080810f01a404346178d6a185a30ac6b50c29184e35a86128a571adc295458b8cfa162a0c7c093031d08fe036823e81530244054427b812a09ea0c8c093032106560498194885301bc214442780de109a052c0910149123604b848c884b01bc212442d80de10b2215c06f0855064e0498192848701b4121424780da091a120c06d048109160368244829701ac0a5414580d605120a3c06b028d05260358148828701ac0a1448b812e122a247c097091d029e04880a68157024405543278d020c9a192c68106490ca6340832889df19fc27744f38cfe13ca278c67f09e113b633f84ec86471a04191427d812a09f2248c09709211a7633d869c86e71ae41b9452f8d6e14ba1bbc6b906ed0dd635c83748d4319ec35044eb8cfe13aa2c6c67d0b19161e33e85868b1319f42c447d390621f4a3b9c8310ee51fde41887f6901f2104411471f90821c7a362c8290d89201e41488068e0720a438147ef9072475a35fc8390d7d1eb641c88128f2320e43d6478f8f221e3a3b6c7910ed91d563c887548e8f1e443a347258f221c923f6c7ef0fd91f863f787e08fab1fbc3ea47cd8fde1f323d5c7ef0f551c8e3f78722901720744074803903a200a3d4c81d0f511fe640e87f88d9f212c36741fd909607f23ffc84b10151e1642587fe8c5f1e1431748178f0a206a3e1c7850f851e6e3c2879a8fcf1f9c40c48098fce202218ac81706291f9640b87e48faf205c3eb472d902e1cb2361c83b0d851e5641d87948d7b212435e4825908e1af2411c83f0d79207e42286bc9023210c35e466b904e19aa3b0c8250cd51cc6411866a8d9f207c335462f902218ba18ac761062907f639881fc80331b3c00c46c98d920062362c6c500311b0e36180188d7f1afc00c523986e206f41638394a25b01b48965147822a01ac8a35237836648da8cbc075232d461e34091868a5b1adc29650eb813a43aa876c09d21d942ae03a90aa849b01d4126425580ea0952128c07504a1093e03a824e84a701d41294293813a0a4a146c09d05190a3e04e828e85230274148443780ee10da0a9c07302a502c604c80b0811b01c404650a9813642a20ccc09b0331065e04d8196833b026c0ce443980ee10e221dc077087543d634890f4a1870fa486150b580aa42d25e0c075178148de04981110342063a91ac57700711b8637088290eb647328b8c0f522e148ce16080f907720bba918c25705e146b60de91ad233e07928d6c1bd00da0ccc8d651cb8f72134238bc0930e2d14f629e814b0e1a1e041cd453d8a7a472c1cd443d80ee10f23a7d1590ef91c5e0ca827d0e9e1c5a917d1610f031f9c3c047b78f0a1eda388c8390e2148b60878142a457154c2665229843642ba913c1c901cd48960ff822ea4470534094522183fe08b23a5c74b04f9487e16e8648a43b01c402a808c8df717fc04640c98df6032290dc16106c5471e03691c6a2a303c48a85219820e00a4010921788ea02328eec73701511c262a884d08df301a406480690df220a438491dd0285485614a82f0a4270ee40f252118b861932907d1430db9483603480970d9a479a900c7130f3d436603490d88def03241ef92010ded482e8cf81e8a2ab4554064512d858a44b2904c7b909a5481e3cf87af90761eba902c09d05a2039a37ac0690192)) (q (ReplayFast.packedGroup 6 0xa9c433860f11950a9e14a802f003a08b406b824d054e216c43c860f90ea027404d8ee71b8e0f1474742a78c5a027404f8623013617bc10b8ee71efa3e0448d860f0b121ff43aa9183054d0dce14a802f003a08b44348ed706d6251c06b80d5013a22bc1b988cf076a24d410b8f78919f0a54017801d045a0e2c43a80d7005e093404e809b1dce3a3c7bf88610c96371c0b98f1486e70a54017801d045a035c12686b9013a21e444483110c5a233c1b9838b10ea3a3a467c67b24a522be49a85ef113121a676b836b128e035c017824d052a027c04c801d013a09dc45783c3270e21a493a8623045a192c31e88cf06e2367c49788890bc22232497c5e90bde24ba6cfcde705363e72467c295005e007411680d7049a026404d88cf10f2232c2f782171ddd233e467829b1ce23baa467cd9f1b560ccc6d94869919e21a448d93a91b53026404d8df91c1522be06b80d5115e0ed41e748af852a026400e802f078a36a41b88ddd045222ba6d4c295003a00bc6d44e1581ae00bc126809d013639dc7788efd1dfe334c1998e149a3b096412b8d1c9e2b035c017824d013a3d947ba8e8f19f2385612e88789bbb0a6c14b8ddc9b973a3c6e388609b5f20b43b291869b5336bc1148da89b5f026404d829b052e36ba457cdcb05323e1243ac87504260874444487590ea085c4574dbb8abe16226d6c09d1b5a36ec0d181a51c2936ee6d68099013a361c0d08dba9b8f026404e8dc703463c5248dc91b10d13a3e7bc8e8f06663d929dbc4db09d94ed62768ee9864a3b963b687ce9b53026404e809b1b523b9c14c8ee89db3007401782289ce7026404e82b69ce33b941998e729bf3381c1998df91ce2069c6cf4ed781aa00b40a945b38b6619e2703c09901363b5c70281a71b5536b604c809d013636b476c81a71c0d4ece4058614a5a712bc96953b1803a00bc11752f1a5e218529ced3ab0d3946ce04c809d2365246e0c5891a9dbb1ae44074e0b8132026c6dfce0b273a38640d28dbe9c17382c76e539f8eda4e7a9d7c3df26a94eb634f93ab8db220da9d4c02d003a04ea8aec68906220c948ae8336a74f1b5c2764db7834e06846db53a58a36136c97ed2fd10214e8e98c84eaa74319ec34d882d0fea203c32f8588a73f20dc34e4e0b9c16069c6d9539d8342068c6c6539b85b2081c1275399a39e4e5e8998142a72b0b4c9c553938cb2199428242a58d021d9440782a506514e46106820f0cf14e3e5d285150a661f6c3f48556a71b025415e918aa71707fc127538980da07cc35f52a787c24a9a9c3c10907920c129c2c5ab08554e0e08a9156a703025c25887eea6ff09a47eb537d859607143d0537b8a9e154c6b74f51a6f615342a98f50a6f7420c2a88f4ea6f307441be8196a6ef04249bac1cb01cd4dce0849371839a039a9b7d03708b241329b6c4c308754dae16882a926d3080414652bba57610929b3c1011b29483e254844d241e10aa8aac61122a94d96294848aa6c706ec08a818ea6c34764267535f8c2218da9aec09d05b6039a9adc62121bd4d6616f824ca6af043c08a8d7ea6ab1b0c36f515780d6455a8f5d1eb23514d4e14c935183ee46a29a7c0630b2a08ba9a6c06300714d2e0fa829b23514d262b993478d2a19e29a2c2fd268702b415a5341896e1694213533f81ca034c127802101194cf60e7811f02a54c8e25d9322a2b706d48ad8148a67707441be82db07554ce61be90eca66f15543f487eb0f8e20bc27984ed088a196c34d5335a1e21e2a999c39d062e0e02998c55d0b114cbe26c850d09d94cb63c287f2a65717bc34d53298d26180c35653278e3e1fa2992c2db07654c8e1f48436901b1fdc40653218d02207a98fc6ab0cda166298ec60325d94c6e3b68322a6331f3441253178f8e1fd42c3866509d54c563028596a627207c988c80b0c2d4c3e1438386a61b144498184eca61715ac30f53098e462092983c56f00714c16318864ca6071f34980c8350d3d4bfe96e84db0fba4bf63e484eca5f70b6c1d852f9905a1a7a97bc56f0ada00e2901c2f924054bd68cc83bca5e704cc0d652f19016207a977c2870c414bb62b58598a5d70a1c1c052e985fe19421bbc30b06ed4b9e100828ea5cb464c34f52e381260244970c1e103554b7e29687dd105e1a7a96ec4db0a5d461616d837d23094b6e03687a522d244bc3d0800f04814b6604b84b30fdd4b5e04c810101cd4b5600f82289e170f8423584349d7f16bc398c8030e6139fe02f822e9cf739ec0dd8ebe9cf739fc73d81c31e1539fe0e081bd038a39fa75fc1bf037a3afa969c3df08a64b46213920fa41e020a967c1c721514b3603584ff107e43440a552cb808a01ac07692c710524b2638286e8a58f069c05252c585820ee41ca52c3808603d4134845f01054b062b8861ea57f03bc0249134a57b010c22384272577483c04052a980964aa20cfc1cf033d4ae62d286348e53029439481e6a56f041c859c05721654ad60e08333028548d608c81c7032d425e07880490151422602a847d0119421e2bc92348b97172c25584b5210d172e84b84a92111171601a811b023a10f41f6c5c50b9619e21f5c3ed07d619e23a5c095058e0dc43a552b3a2620902958c2d502120f1c18252af89b614aa956d0e5045d4aae0f991d5226208fa954c213026d4a9e2368436a54b12ac3f752a380e6) (ReplayFast.packedGroup 6 0x481c245510d8c56464a7dec43f0ee6149c7de4fc383764e0a7dfc0db004e06627dec44911e3230c4784f81905a3de63b2832299a3086c8c34c979902326463e81a3192d32066408c83034a3342640c1a7034232027b2c0a724e604e2775c0710122025c643849d1a71215642a915690f70b3415f8d430c9634a23b9c77310f63bac3548f81087e01dc038802b00363d947bc8d369ecb10fc038802b003611342208f649f733dd469b4fb180ee01c469b844b1a813e7600b800725a13e1603b807119ea112c67548f7910a249c46488f69dd71dcc7c088c31dd53e0647e852510f53dfe0218081080a1e5436f489f8c5a227a7bec2ff07a53de622684590c0610548184f659eca34d2651c0771946113422c8e54994701dc0388ca50882328a7bac44d08b240c27b5c69306ce1ab2775c07700e23aa484a84651ac53aa6226844b1af523c603b80711aea1134848487b918621ea456c4d909d521ee456877300ee01d4038801b005235d47fa9091089a21ec12c82611f5a3bac851487b80ee01c443d48ad80ee01c445688851102144c43dcea910f522b6888807700e23aa4478877300ee01c4456844908c63c564618d6291e33c544784f658c06105278ac07700e23aa44794e8d89f23a32764c3d7257923c603b807111e23aa63048484928301dc03a80711a2624ce7b582631f8523c63b988f111eb01dc03a80710892118c68948f391e623d4287890c91e7143428c88f28ee7230c3b9490f84ae096469848c58eaa0c8a460d1d105e11dce3b9909b0ee6244c48788c500ee01d403989331d523b242288369128221ec456c8c121ea22b24a0c07300ee3b2403a8ea9121e182476a85a904c243d444548c99192249c11c8884926701dc48984f92119243e03b807300e235d466684f91ac5231603888c31a7e1dcc461807300ee01d482a90451d763f5422884f911e643cc3488693121e231411c88809187037c458c0db0a9122ae123913702951dce3b980db01be1524354904e8ee7142c2928f7506d61a9c1b4817102ee3c5445588d10ee6230c489477391621dca461c68f00ee01d479085d90ab615c448388b91266250433f84d906123d92455c5a10ee608e446488c3115623127bac0db01be15247ba86ad0d22244c7bc842112713de629288fc9eeb01dc8224f6d8d261ab2699c2571a653d9631486b521612416154830491f33b948c448e59eda098468048cd84ba09647c148ad847223e23b9c07500e21dcc47c8927120a243c46684d90d1e15543f487eb0f8e1f4c2758505088a111c68d477380ee01d40398f6511e6243442a88c511ca22b42f5868d06123cac7558fef1c8615540f181df021e107c3f591570ee60e4419a4f6591ee23d447888ab9156155247bc07700ea17ac2108fee915713643f487eb0eca1f1c3e984eb22260fd446088ab06120c8c108821b0b3e23da475c2591ae122c64938905119a23ac45883090aaa1fa43f587f10eca1f4c3c7832304ae0eec48784d90d1e0ccc2834f2180ee01d47804f1580ee01d4442888110f621fc26c85550fd21fac3e387d321ce444c1fe888b110e3c062b485d89dff01dc0388d3704ba402277ec01b005208ba777c68b23d2444a775c603045d3b9e37187a3089a47fa74dc1b725891b0636082409d1f06ec0de910c9cef0a4c18b83829ce30f5c22184249c6707cc70bc2cd048138562668e0ba47a1ef2704c4c3086d37ee2e1938a9bf30b7c8fe4ddd81a603443244dd9878e07ba6e7d11d0499372e29481949b8f02540498d2506fa33726d9c1c5059e0e6a6d4c06b0386462a6cfc3f10cf1347e16282469a3b048c0a94191837604540d081908ea703fc046427b84f61d4c40b8634854f0a9c31a4cf9a5ea1a82672c81f1016184a669ce2f1c6613e46fd4c8580ea093c01780e6925f1a1434d492d87fa161e2af85869247196c32e93b49237072c9ae48db87fa4c5a451c5691145104620484110071235e7d98fcf0c223f62469c2391fad233e9598082917f1654251487390e6238243ac09f013a21d2451c5fb0b2d228614f8dd8913f085c2c64873922e085406c80d50136150c44f8f091246062c439489f925a14cc491489d805e093244dc76111071f3427548758cda189242ec63d0c9d183e70b8e090346362a10ac36b128e085430791b3113a0c4434488a110ba21d428888a290eb226c09983250eda20dc34f48698132007404e802f045e0ada430cdad1c160dc46d4485f8132027415a485b8b121d563fc87688c1f08548d9889e86e70c24192421586d6251c10a88bf06e619ec46b860f105a203c35b88d48c1f429c28a88d286e7027c04e862b0c5a236c93a88d8854f1f9c8c542159dae21a4153821510b60dcc9d48dac86e7216c1e483c502e638540c58882842b00bc14a801d0452085406b802f049a0a54065801d013a3d943078f7504ba097c67c83731efd183e04d809d1dce035c017824d07864e1c6e5421581ae00bc1268295013e0264047809d042a084c307875510be3a6c6848fb71b9e01ac13382631f7a3ec432583c3270e3efc7da8f211f7212cc167915090bf035c04c809d04b2347465d8c8507864e1c68f8ce50666068c430475582e605b46d6885e8c1f032c00e809d01363bc412d82591e02334c1b9c60501190a9e4348ed706d6251c06b802f049a0a5400e822d06e6))) (q (q (ReplayFast.packedGroup 6 0x2540fb86c2918703b4053488580ee01c444281771ac1221606d80cd110a146428e88c303de0dac49448c380e201cc8d0488580e201dc4428c8d00ee01c42508d5f08aa354a442c07100ee01cc662810f1f7e336c0dd924b008a069409c47ab82721c0c38a4501834e49f227dc04501da3b7a00cc07100ee34dc0398cc5110235840bb8ceb087e00ac00d8d5f1e2a154400c86a90d4e0da472d84151e4223da00cc07100ee357c2ed8d3700e633144408d6102ee33ac78a8551095613ec28080fb036a043c03a8d1318e231bc49487ab07ea013422b8e5b0d3620ac9de885700ce006449285f7124e2324442832b046e1b2a00cc3f909a21f0c00c47ab8f5617cc44247ab8d361eac234488189ee144c28b87731251176e44085db00ee01c447988c31a6d23ce2ed888111e533a603b807119d233bc2208cea9cb701dc0388e5b1aa6357c22b8d649cb724646ad84411ae123ce9bd88f29963110468a4c8b991e11046454ca79a5611046974ca580e601c46618ca38882332248cc44b266d23ce0388ca31951220648c845911e6220403b904102e2397264cd27100fd325614f80a8923301dc2ed88f3206222040b88e5491e711342ed8077258a22042ed8447089a05c472b45db923222040b88c950bb6329425a8919110201cc64c8dff038623cc2508d9491e701d471f80731bfe036c033802702ee066470f88f31c1d32660388ca8992b32942268919089622042ed84b51cb601c46578cb100e632540e1806702ee326407d84d10f724e043f78ca70122127463e4e5b910224646528071089a176c2a881771931329648c88810bb601dc9df8e5d194a15440bb8e1c994b01dc0388ca508ca398c73280731bfa070c25580f700ce396c8e553d38f861342732c07500ee38f415f82cd1c8a192c7324e5b80ee024404b8d91093a396a9dfc91926f705c44404f658dae1a82479c0f311e539fe3b68328923322042ed807709363efc7b28e7f1c9a410481f8f050a5205ac48c85511e713d960388fbf093634ec6508d3919aa14a40b589190aa2339a73fc01b004e113409d8e4e99571a1c34f48f3822a3d92440c5db00ee00a49e98cab02d222049bd88f51c5e23cc8458f5508b215449df907691e710fc03b807311e6118c76284f7120122060b4843f110223cc27a890091034f6c03a807300524f74223844d20fa3fc47668e7f09fe3ea412c8880a7cf1a7488cd11906494f9607a825d057e1fbc8ab86dd000a01fa9f0c6dd00fd32ae03b8cab27c2397c2318e5ca7c311442268e66995701dc0388cab19494f4e03b93d327c211449f1c44d20994f8682193df88c641029edc07700e24f6441c93db089235c29ecc45127b14f76039807119e235b4665855109fe24329bdc53100ee01cc0388ceb1ac24dec66284f712194f6e03b8071107235da9ecc44d08a642729ebc1f704614d2e162934aa2cb0b148b252ab84b24aaa9eac2e504ba25029e9c07700e234dc69e84491a754f4614f9128a79f1cec12053cd8756351a9e0d39f06e5472e3f791caa753006c013813aa5673d2c2268f4ca2a349c48ea45dba2a2176a461cd35088234ea458c2591f21176e95985db11864f04226845308a24f349d488b0a783037c06d8071278215246ba53cd888e4f2e226907ca79335849e3d07708b2422a959c5db0ee624a421f89030a3a149c95953a980ea00a473f93a911094f1632e8324a783176c3b993c112514f0e416876506e54f0628b890ca77f39fc9df93c091eb01dc03a8fed11ea3faa9e0cfa508c63e8a717ce2f08c611948494e2fa116119c84748c38bb6230c03b8e5d00ee01c465284651cc6328c03a8e3d087e47cc9df8e2e9187230c22684531cd6230c2ed8447089a395c9e08efd1c614f0603a8e3f277f09644424f6583463d92658c07100ea327416682bf1962192c64f53bd83f607e43674cab9956112465450a38dae1a6a461c0711185176e03885db2146230e4618caca7771e8c8b490cf0f4200340a253b58ed21d141365337888a3552968c55f0c521622851c5db214547f62b485989a6734cc68d47ab8f5620d2851c8f10ee601c485191fd1ad9428e03888f102e234ea2edc5db214605c496850a3a146177c478933708a24ed435088350fda15529dcc2cb23ed4ed699b8451088e428c2ed88f10ee601d4014907d276a39fe2ca8e7ea76b22449d4cfa904b23fc29c1c5ab1fe14cde3b991fd11e24cda458c45111614ace06f80db00ee152484850a38bb64b4447890a3256605c4233933780ee422a959c77323fa01dc0b89092a147114496885db02e2114c458c0df1162428a2edd2b30bb6114c4618e6e9cc31d9419445db81be036c03b85491cc1175e2ed866d0bad4ace47880771cba23c4228843f088e395c03a8e3f0ee647cc718825925654c5e0da8d7ca5a323c472792d102d623c4826877323f94b46039807122a2060a962d041257b111c81a51f38056006c8f952b391224cdc43f527385e20a540584efd8b2a3bf28f4c595055e08b27b2c091007a029c37686e922fa45643f7807f046a050a76fc1a71ec923c68f4843f0ee6149c4784db59b6a3b7c0d28dc09b6b069c0d08db491e3118c47852538cd21974282523d8e0a050a903c84f0fdd47fe19982cb22b547f628f8513122147a67de8f1580e201dc78a5151887e444e3b98526a223) (ReplayFast.packedGroup 6 0x1c403385ab10b2222c1198d55124a249a119c2cd0b5612dc1eb804d0466205431c487b80ea01c46588d1090ab176c00c8137109a114c2268447007e05dc087843f00ee01d4033885525663c9c7af84a123e6370c78e849b012203ac8ea81f3275e3d6a42ac01908a6113442685db021e10fc42a84a110f614e4889487b81e600fc03a8707219e1bac37188c300fe37546f9825923e6373242ac01908a61134223884d026e10fc84086a90a4d21362ed8019026e04ac06d80cd00e601c442a884d09fe24440be836b03dd213600c8855109a11442ed844d026e04ac03980710ee605f485c80751fe20f24811825d1121215600c884d089a114406f80db10aa13fc2a1909a90ab176c426801908a61134228812b00e601c448686a102fa20d40ee88518fda1562426c84d003213e4489484d8bb604ac039807102fa04dc00c85db021e01c46b684a9217201d40388d1700ce0f241e28d311a9a0afc07e833303821b2c1b288508ddf0f042ac87ed0f1904de00c85db00e601c400d8029026e32fc0878d3b088212a47d88d35109a070c27f88551a521bbc022804b190e47a467e46ef910201c409b843f0bb601cc65f810f1a76006425484411a6a21340e184ff0dde1c1c7d880751a1a019c8f98cfd03e61b0c1ef8d39093a321c078887b22ad220609b8071003234ec2208eeb1a6921560388073197e01d468682bf01fa2152426c13700e200647de8d3a8ddf04dc03880191a76176c0398cbf021e14e47de423b808a024408781b5118603b437686e922b21b143f7823b028504de09b80eb0032113403b92c50942379209bc01908a6113403b8075026e4b147e8905123aa3bf47c841378032114c2269051026e126c2ed8019089a01cc75b810f00ea3f4436e803f087e412c04b83df271247cc7c8453983860e5627f8144826f0064223844d2069006600c839500ee176c0398eb5208203dc03a8fcd00ce14e482281c3095604dc80486ef057e45c490386dc826f0e5400c85db00e601dc75a810f026e410407b8539208a070c255884d01b603346ec484d80e601dc75a80751f9a019c1ac902705960ccc42886ca8e234664350453980ee0e54820853111e10e5609b801900ee0e544268539203a118c80d4539909a14e42ed8019094201dc71780f5007e01dc47a91710dba1b7c38286eb1dfa1c446f584631bd91c4603b8029014e02a40d28c95052a0a643888eed26723dea426c177026d029614f80a48e2301dc0398e951f36043c95a4539826e006403b81770a711c06380845908be423a380d07508ca41ea29cd3c708c6117483a4395879242e209bc0190bb601dc09b8f390a723cc41ca807709421c021cac077007e3704075839524da01dc6e080eb00ea3c9401f843f22fa01fc8ea82611e363d648f987019e9611647a9439580ee370407580731d06043c03a8f2501ba036c06680271b6a065c1b787111e8607041658333256a47dc38682590f023c6c1ca83b7060a0a5415487011e591c4601380db032e0dbc06e80cd00ee0f0c9bc8f2d23921c0603a80771e4a07dc16280eb251246a229cc5db00ee01cc09b8e83021e01d4792801901b6009c8b882bf0dba1d2438292b51e8614e43808dc11b6a4de40cb8f2d06de4d4a380c5db003204dc03b80751e4a45c4372875d057e097407a80cd003649ca29cc07700ea3c948b886df0dd600fc7a9807701ea116495980a70942370209bc5db003201dc03a807301e6250409b8539018a06d47518ec51d5a24948b893d30dcd14e600c85db087e01dc03a80730e023fac762901b021e45c412e82bf0dba1c1441188812116213c29c47018032176c079803f087e01dc03a845908ca24940f3872b22fa01fc47b870122e23f8c8f98fee8e0301dc80a91f320411bbe03b80751dfe3f3209bc2e5128200642ed80f3025610fc03b807500e601c4033884d02f605f47df88651fd63b14787813726c60dbc37783b7078646b483146ef80e601dc76280751fd600fc06e80db00ce1bbc36e85390e0a0b2c49488288ddf01cc03b8ec500ea3fac07980dd01b603348ea8fa3060a0abc9b582951bd6400c05291c70dde418a09bc1b5021e03cc01f87150e2245f4381915923aa04dc95a882906121c0229cc1b5021e03cc03386dd0dc61c143f7872d1046079c29c9112928300642ed80f301b6033403b807500e6009c00d81a7034225047f58ec51bd63c3c0da80b1032e0a541b78c6f22de0aac7d1900323aa07cc16291ea98df009c06d819706de01cc03b8ec500ea3fac80d8c6f22e209748fb86dd20c61d249bc9351200525062ed80db004e006422c8199128131be03b8027057e0b2c162901326f23ff24a0c1a100ee36d42508f0c8fab136434385050faa4c02432c92510c924a6932906284674564087882904661b1247bd3d500ee2504442c2591f0d0066038807700e633142ed8d370032221467581b5021e05148ac872b1abe03ec49281e7034e23dc64649258aa223c247bc07100ee01cc66281b5021e0514386875d019a006c0588295124a23dc691492581f601c403b8073198a06d4087814522b21cac383916b00ea344c06d8027012a0b140fb9157235213241b781e7032e068466d48f7819a006c058829500ea01dc0388d1311e60aac67f8d2d04ae0afc07c82f09187069c46148f3819a006c15680b09193)) (q (ReplayFast.packedGroup 6 0x2b7e7bd90b88fbf2b7c57092dd0abe4c443ef50b9a1722cb287dc2ff21d61264011849f05720bfc1418eb5045d43ae25f865098df1364809480d98de060a30bc80d0c2d438e74b8c02a1b3180c2cc50d58cfe42e674b8b26a0f704cc997502187fa439a80ec13320271a1c986500397aa31a462c8b7713e6078428d8f9c9f7b3ef46154ffda786429a7dfc7cf0eda0dca7decc6d18c22dec4fd851b061204cc88c90a69f6307847ced2f5214d3e6e20982270b393e16302840d09053dee33d867f16013d6e0e380e69ea31ad43408e9710223d0c60989e321e2199c09983249e9b01ac8ad4f438d6a4c4a796c36506b13c860bf847902f53c760998f1589e63b941944f0f95f62bfc786c67d1d2d3bfe09981a921f613ca0d4c1e103513bf66158e698d6a39a46114eed811a05f276fc1331dbd3bae046817a95db14642868aec9dcf0b743274edf83c2156499381a89d9f04cc0f08e209d97046409d4be98a32146c2868be89d6b194432a82dd0bee1922752c1c703dd3a8e165913495a72bec57f8ad30cfa39a274bc6b51cd318a47344e9589da39f633483249cd3157c9894e65a3261a8270bc50b1c2e15342a98f5109d2388a70bce1720fe153c7a64e5b8d122b32572cae50c522b82569c6b90d6a2b4a717c6b51659385e2748e690a9e387a6fcc51525c932660798c989be703dc70a472981da1ca23a5c1bd0e95240e07b8902814b03e4052423b81da08ea6f5c0f71dcd234e2f488d29bb303f417a4dcd80da4df26e5c0f7241d371e0e192cc9b8312dc95c45c5898617126b9c25f249935a625690d89ac303dc86a4ba981ea2ea2493c687124d32560238c949233114c48c4d5d837e372a496c6291259351625b93849a6303c40534d2585aa4dda690c045258d347e078929e84f30b1c13c484781f6211a422c0f91089210e2598842907f01bc41f483b807a20ea645c209191523de03188f691e3129c4784ced83a6151a674c1d303311c9e0818726918701144614cdd83aa37e266cc1d923e920a6035882890a7041c413481b81d6206a3a9c5b710a501460288752999716ac3604cc989823c2a65fc1ff049932d618b835a9963179410b862d2661329e1698252994b00cc00f822e991f094c17091ec99170cec1284c8383fe0942121cf9d0485320633a85d898e344cc0404c6fa4fe06124b0c29724651b067ce86c092931ef42674941898a4922499c1f71a3d24a602f813a924f144426c8508924b1134380490d8d2a15a42e94839921a20e2488c3870552438a409c90d1ae2204c6bb490da7b238ba481c4632455240689b814891ef0aa42ca88f5840208b2479c0f1095a44d2478c3d9091523261c383b4912316ec7044887840e43aa442c93304ba2212440c04f08ae160c2024547897a151a43dc87b1102258410d896a9103084c10b897c90f725244ab821d1295219604f807306ae0d3c88e867907e200e242bc1d50765215614382b090a719b4339911d109b0b4c12747278556017405845db812604540dd9140846708cc4818515120108ce28d8511121904de2d58e16803301cc00c8233026e176c228844d1d99176e039807119961124664413780e601c411981370032176c393817719691c9e226807302ee3a122edc2330032176c42a803f089a114c4268fbf087e01d403987271d4a3b3c6d18e7d093647cc04888c302223b2c4298e9690ab176c119807300e2215463f81a710ca332242ac233003221362508726814b069c052472f84ba0afc8a5472780e63294223844d1d8514062208d6e8837136c275423b808a1402119c84d0bb6043c09b8019087e01d4038817710aa08cc20d87270e5e0244050804501e208ec8f98fbf190221940538ce319da3384429c6e907be4e2211dc44b00ea01c40338f850476346a36ac6d50d411cbe09b884d10aa08cc0bb80710e5e1284641472f8032176c09b884d10aa08cc393892512551c9e0bb807500e2019c3938d1519de08ee0228091021e06d4076823b11851c9e03884a1191d106e24d823284771bb4375915910ae0514063841b04750f3e114859c8467006442a887b00e208cc65382bf109a04dc0bb8ce901f206d42ed810f00ce1cbc6aa83d7009a22041e7872710ae079446486c3034e34940f98c8b11e634021e7c071012a024c4298d2519ba0d948c283ce910321ec15f80f901ba036c03883b70772352c4408dc7076122060388d55009a0f5c0da887b021e019c42b86eb11921b0c69281f31a02230c8de8c8a90af1c1c42b91b88e5f006442a887b00e208cc65382bf109a04dc0bb8ce901f206d42ed810f00ce009c22084a9124a1cbc1db83b91a8a22040f381a119b24de4690809523951cbe15f80f9036a01c4033802903d21cac397872722b21d7404a8093256a0bcc6908cd91a8a0a5499c4881836a043c03880670e561c9c8ac8095012620a46908cd910ff0cac99d47278e561c9c8ac87ef10af10740a24233803201c442a85db026e213472d864b110212dc43d817719d206d408782331aaa03ec4928857059a037406d807100ce1b2c19583331a8a21661e183b2846700640388855026e213472d864b110221ec0bb8ce9088221642fb88910466221c1fe887e912301c40488097191e127c6b442338bb600640338232910335cc2208d5c90b3006442a85db026e213443d817719d2) (q (ReplayFast.packedGroup 6 0xdb485a817a9c23027c25f82e31c21310e1078e95093e0ad415b82f9194a310c76f80e303a212648728ae49dbf06649434c4387020e1418e8c43045d3b3e314880e9d6b071c0e583849d470c5c1d483809d2b0bfc734c49f0569389e1c081d10331389635a855f0c52388e86485889c370c247c04e19a406384470bc2e30ca1339635a855f0c523392708d2032686039a6fcc68916cd317e07183b298af155c874869a988f071c0f7819901a600d424c4c43803e008c0cc80e309312c9633d867d164931061c68f9c986b062c1bb4c298d0e37e2531c6b50cfe20447a190f10f92156c531461786120c9a015c02b0c2d308617283c0981b46dc34f4bdd8a2a300a5ecc51118652b4e0c392dc93e317bc536461781be1262107c617041e2b4a3bdc6b50ac21a1441089f0841f1a041398489041e2f6474b8c23041e2f6424482730d023a5c62489f3091209cc3408e970ef62e625eccc2b189e09cc4fd8489173a1dee0c592dd0ef60dda5e9c7cd0ff52d1625f82dd16892b4e30b8ad3041f083c07282d11d69083e149820f0402126c2ce4ad384e61224569867f21712f1617f8bbd86ca0f2a5a2c293006e1262595c5111869228e20688a296470fd42cb4b1d86ba2c560e7811f03312bfe34f8aef905a1d943e38e9495bf3b942764a638cce0c9c278821107ea167250acba521f24cba4fcc199070527c6416869c93b7203c408882d21e24f1434e47118bf215a4388497b83c206ba4a7d31909e11f7e3548ce68f170ea41ae47118d22174a352c76306451a8e8058f2f0aa2403a30bd0df04e6122487d86a301a6038c25f849b0ca219340f782e50552177c30b86a50e22167430285f70cea149c3ef878b129e306a48dc5150a3e2f723c5c78b185a30444e68c4718151e2e5f4878b12360e2c3508383105a061c0cc87db02324b7476789e08fbf20c43ef8bd08e231a044bd89f91d2e308c3408e9718b227cc63481e10a361c441e0497b985625e66308c6d189e27ec28d86a109b604cc9d346a595d21a9458f47dd82661f7230bc5df0552038c06981ef21be09cc24485fd0c12180c30b897b13f209cc3408e9718b22fe462489f318763194299897892f730ac4f88c608c2f3c3c33f861692f307842108f56907315448e54617965a25e459386290abe185c49648139072204a4bcce9715dd253e6228c63187225e44f5491b8f161a8441688370fb61e3c88089d9174a27823c5cc5118d62ffc3c58c3e8fbf2f0c5e48bd717561e2e210853321211a9658b8983161e311c59746a3a1f609cc04f8489093200ac1f883e30d4645c417282ab0552480c2ce86a50f161a0448d838b07521f7a48dc6810362126401a802302760f8c141827f21be09cc24482951cee093448d897b03ba253c74b8b151842304c4ed8c0c92f71a044bd8e97142a308a48dc28304fe39dc7de478b84e6122456f46a589320f8c1f882a90b3a00ac04f920306020aac1728035004604ec1f7827f12361a943c547dd83c22bfa3c5c681093200d4011813b07c60a0c13f90df04e612241c18e77060e19c4883878b1cd20a0c13f824d0d0206c41398489052a298c3ee8e97162b27cc0ee813316ee2bfe1b9933507811f7634091bd0d023a5c4d78bc5168a2ef409983730fba2e92531c68113f23a5c50acc5913e604cc0f08e191c22386c6c08e231c3e3874709804f01e212ac0378ea293f31a0474b8bd48f172f646158c6113e2077453683c10f1643c41918325043604cc4f749f197fa29b463383fd04363e8478c85511f3d246e24c83f107c60aa42ce827309123c3c4f88b2c8d4b0de495186790d22487c32686090d4a023448d817a93e309cc86a49dfa54644624edd38f21c5253e4a78f5092f71a047a891c71c2e26dc34081331d2e2d147fe8bd292f3136c80e494f8d023a5c5e28bd3271e2ef23efcefd0d023ef474b90028e3b03f488a46a3893200d41f183f107de43ec86f827309120a540c3837f06fa066406781b1039e071c8b882ab0552167435187df0d021674139867912f61c748e38e97182627146068c2103c24e3c601471d92f61a0c3408035004604ec139894f1d2e1c7462089e318ae136c099901318751c764bc871d13e525e670b85df0c9625e44ed89f125ba43dc34d494f9ea2385c8c989b5135e253c314855f0bde48a24bdc68305ca00d4011813b12f630a44e48bb5182e307c52581e10bde26061e091990d3925ee3418bd912f6193490f934906da2604099871d18aa317c53185ef1ca526064fc89ef12b617bc4ef497b8bbe192c4ef89791886444c62f49798266385c0f08edf1dfe360470e8e231c4e386470880f1009e01bc25a82cf22691c7670b813303c23bfc0d48e111c4a160c38e47df806a008c09d83e307e20fbc2448f7b0cf21a0c50a87df22b625e44ba897b130225f4776894a942b2bfc58a8b1d142a2c8c5958eeda5ba385c87b932a8d47126401a802302760fc41f786790d22487c32686090d463bb28e3cbb51d2e2ec28dece97179545c6141849f05723ad48b851ad89b240728d0d36f1a793d467a886291795464e34081331d2e4bfc5e2517195ca12623eed0f10fb9456e74b8b1116322c945848c4783c24e3a572c023045d1f7e57287df15b51c76390871d105e1f6496e8c41188e385c34f511986da05ea4efc9df13f2444e96e90f70d39) (ReplayFast.packedGroup 6 0x44161098322a1f717642ea90f7898610d286ad0c50451432635b8c4ea163084c7fe50ad8d12083a83fc78907813d5e0f08f57035d404e14f8328a01f42bc41686671ef1231632e88c480b301640584fa1a0fe42342238d6e9eaf1a04390872521e21af433183249e1b177c776d1c30c991b2618b86c902320e1a74bc38707060b6c1474e118cf64b92672cfd104ba34ea617c6871861301e3428687187926060f0898097b319d41c04ad3a3221a7a55cc5ef12bd2ab6856869a950315a42fb859694fb430c2eb4a61842629823f0c21d15690fee072920e879f0c5c1d3838083131454603402b831230ac1e7802b07f61f82531c3170d2619e24bcc62b101d0f3e0c489790fc230b434086b50312437c60d802b079e2a9c24c862b097e203c7d0882d184e1a1453e869d081a20962f38be48fc306244bc8a631822122431486b518361a0441287e1174a302a53ec811105e4b9434e850b0a3e177c23f8be494c706246114a1589c230224bcc189160524b6316880e91070ff449688830ff524be26c8c2e831f43242c34189831e06244fd47f78eda1fda369c51907fa13aa0c7c18f031200ac1fd848913e6260c33f86d30bbe4c1467246d393e62a044b8452b80c610520c7c18921be063c01583cf093212fc7d0864d0bbe1ad433f897113fa443480743af8612208497c418f8056062424489830da627f426d86b50cfe0dbc4f9862919ca3c344978811075e0b24098882f0fb214ac96e84b9037e063c38c87e71c2218e2369c6b50cfe31146288c49155a146c314821d0da51fde32e83228c27144461c43f184e60ada0c4c18900560fc41e78499097e3ef432685df12f22cb21f8c18900562cb4099867f189e319c55c86b7043a18b473f42758c121aca0c4c189026600ac1f882750c260f3c24c84bf0c9a3ef430286b50cfe314455d8c6317fe136c315851925f9184e09986b50cfe122450a862b10220ebc3e487ff0fee18c4672861318d219942b084ed202631923fbc67f0d6a18ac40890f10c9a177c3fb8c6914d248a4109861716ed285633f848917b22ada13ad0df091228541e78499097e3e8432685df0c0a04cc35a867f14fa18ac4088a6321e220bc139837326662de413a8b5294fb3bb455a4a15891204cc35a867f142a18ac40883af21e21f641b98f5716ee31245698f42942b1ad433f8ab7155a2ad431493a487e300ac1f88a7d005606240998a150cfe12245eccce50c623ad43fbc67f0d6a18a440887f71c4a24b410e8a9d220a2aea540c21d1c4928562448c4918b2285461d4a7d831204cc015892f07e22bfa497c6b50cfe2f62364c317070e3a8c0cc4189831200ac364892f0d6a19fc24490f6925f06240158b27079e126425f8fbd165d1b263158a7d15020fee1e7860309320c5625f864c831312240c483b70056087c18a855f0d6a19fc74b90fb04e619fc1d787d9162e2b3426d92dd0d1242c40c38307070d0c56015821f0d6a19fc86f8811105e2c9c1e78499097e19347d085df0c0a2ca457a82758a3a24ba10fc62b1505062635a867f06de122492686290056339440886310fee43e40c4901d15e90626541867f1d2e09d431486b5075e1f6440887f7012a157c58b88b71652136c96e86850bc2435485881891c4a161c18a821f07f61b2276fc1991dbd49360158b2707e30f3c1f884989dbf3b7c1c2524b89fe3662523c213148d48ce30485250d653ba677484f2a4530c5c999839d0d260d9c443835a9407086c501520f81a60c14329520786121a343674a7d8c5218ac53e51f58d0a2b228f9c59f0b32104c98351178716445a609cf5107812f765ee8c12a3d71d5419451e98a2a2bda8ebc1e10781470e8e18654a3930c5c34a835e9f7f3efc99751c7a65e2f0a8dec4d915bf2b7c1b951b78a3214345f55199a65e1f3c32a878f1841464e1b49328a2e3144428e8be6a2b719fc9d151358d26438a70dce1b214d444e099837315152f66314881121e220bc3e48329064a19a432e84f10b061a7257fc1331e322f6457f50fb8cfe3a5c139933315d143e62f6892ca1ef339440886310fee43dc75a901d0cfe389449690f9042e282287cca81220a29d287bca83165232c450c50e98bfa438e1b486aca1ab1a3433e85e1232938463428e10a17318c4328501d8bfe1932809c50b21e9403e4fb89eb0a3624ba801c51b041d3ff618483229b3f0fbc6cf4e7f9cfe1af27dec6030c993e862fb8e7d0bae194c48691229f3f3c6455a4f818a22146c6194f57843a0ca21e7c03700460f3a1f8c0e501a60fc27a8c2e50ca93d0e18b839d070531562a88c5487e30c1487543cf87e20f8c1e74f198a363c3e0998afe9dff07848eb4efd843629ba776c51b15ff248c57f43bf8e4a1e3c0f083870702061c1c592e1077e028417282b49d6b177c3264e958a4e3f4a531c67f02663d0c3328a629cfb15a42fb85989c33086c9984e118bc21a72623c76b0eda1f3435e866109e1310e73e84f0841f1a04972402b841e3a54621849f09360ad415b8227188e00ac0718ea31d6a075424c803507e204ec2cb86030c0a3bb2015c20f1d2a310c24d849f056a0adc1138c47044a0be4180802b013e386470881ef0926193401c86050b220c7c85a838721523b2c08f867907660d0c0bd4c4787020e1433a8317063e311c76585970332180c30281cf1ddb))))) (q (q (q (ReplayFast.packedGroup 6 0x4e9445c892b28961a641db86830036149c21f876111a21a7c41a87ed10561f4441687db0f8e19ec0338913120e247c44a932f09b22b4c35b8ba50a5a155409a83af0a0e141407d81b507be12bc0c391b503f608d42ed47618d061a54a2a839d172a19ec48989071272237c26c944d06161f143e687610fa220d49c985a30d35006e0398071004e006c82a88d106ca510a82ac0711aea01d47fa945720aa41c41e193f911295166119944aa8af01d40398ff506663b42a2ac07500e63cb2a29c18b0a5946d603a80711a323bec04081a1236951463258482a89f04cc1b9544d9256241c997813310dd45fe188833483cb03cc0f2917f0101512e4a29449a74a1dcaa23c44721013a9e7538894a88b01dc03a84ff09ee24e444a82391fd92b4e28d8ad2a88704ec0c054418d720c2c367543f9a1a16ac69b532da65a16c29aad355010550f6188838d066950ee30a821104e60ac2a1cc2ff0ca950de17f864e97b34bbc1438bd8a86b0b749c88e76a867173c9d940a5808a02926f5c4a91bd537661618dd88b9714c42e546158c5218525a2c61d1689161e3148586992b03bc64a4d2181da3482592c681164914f6035853ca29b0b3c8a6518f8cf6463a8ffc06d23fd1b2e03586ca9d1f06cc747515181e645429ddc06b277550c60da93f2a57711640218080904737ac22690cf1046005400292ba9f87024c7e1507f80aa1e1a809d013054b1aec15182a520fd404e40788110f1243c480983c0925b19f4496542f8266462297ad2f50d39385e16a8e16a85b0b5c9b9542b83c2155a17bc2b9056e0bdc1495429868619e2a13c14d06bd50963228652a84719bc3388128a843173433c541f89b613c27b2c6950bb12d465a88f64a833506415a541d871a1d9aa0dc56f044a1662a0cc63d0c8a0a4a51ec5a91479303e6078bda9077114c41d5417856e0ae42ce82f90ade15ac1495415856e0ae417c8292a827072c9665411869219e2a07c641280619425cec6b90d6a2e725cac6b70d722e527fdc63d0c410fee25f83fa9eef026c04e838691433fec4508f76a81b377432943e3813e0f8aa05c1d9070550261c68acca80f17cc2f38a6aa80b0b4414853fb81ca4feaa01c2d105ae1882a00c56b1cfa18f49b58620956715ac2cc8ab327ff018c2cb485d8bee217289cc0e122714ff6325930aa7f7034c1824d31809234c297fc67504064bfa96ac03325a94fe612e902487c70f8c01c4c15948a08e460a53f7828a4fd600687eea7e7043c0a253f185fe0ae22e5c4b10b95347616d829297db075468e4bdf8a3a2fb25a8cbdf0a3e2d423b3c76706453dee3408f7aa7df084c7bb53ed86b605941b153eb85be093a80dc2e30c91405e26084369a5f13fc7e14c0f973e0e345be4ba99aea40148128ba91fe928566979017088e406a497ca15125e303a9f4c5ab1d912d465a58b4d0a362d4251fca3f149a146453253e58d2a2a9433c53dd95ea386c5a953db807e0202694cbfb0bd22902466cd2919fa23347b453d9842609aa9eac213230d4f4e1af93c7824619e29e2ca4f0836297a9e1caa506b542866ee8650a12b425475490a0a77b112c2328d36952f2a6428d8a96956715ac31291bb0b312a9618c93bc95372a6c559851915494efe0eb8182a74f05340be477b8cf61dea694d3a71a514ef618d8038999f333c27f8d64a7670b8412753af80da4f929c7d38f03094e9e13182571a194e96495891f0a66244a9d1cd41202209747eb4aed95da2bdc2898aea9413179c504538f86da4e160a7817ca6fb2e3c8c38b029ecb3d945ae537ba05640341dc8f3e9a533f044668d28a6ef046c08e8678a6df1494355535383960ec29a8c3a11f8209846944b3986160c2459c53498d2e19e23a5c1f70e953b0e210904498b7299411c8c5a9d83301c34e43a184be09a4686439f873e0e82661cec319861134760534781a2033c1d94a5189b229429a1c2d507654cde35a8c2aa6374c6c3e7532ba33a1342300c6010d554ca63e688ac942b136c50a4c298cf630a2462c8c50b114c9e2f78a66a64b03ec88a52df8a2a4b7a98cd19d09994c4e07e84ce875f1a241d753118d2217f43564a03843a280a986c6092219280e5018a82a1d31a4487446158abe1852983c21b1b75063e35a818ea60b14641fe841a9b773ff43aa8dbaa607207c2af93b28b5f08e42d74d9f897e367c24c521780ee485a980c3eb0879389633e8e248b1b2f4c2c64dcf85c2373a97fc59700c608a296fc68725bd4436292910ca5f310442cb52e586d21ac2966c387264a0e0a963c033006e1392962c6b518d9428e34390a321cd4ae6170824ca5670c24863529f8402483a944c6bf0f261012943c5690b3549f6344927ca4ff0fd4540527da606106a864c569268d292635a90c8904b2094524527388161672524cbe10be629225acc6890d0a2d627b2cb710a322d42277cf6509dd45c6184868906692fa617583ba97bf2d5c28e8b4c92372f7c5f4891b24e53006914838097bf2f7c8b8927c97bf300460c851717bd49f65fa850f186d49ce604851317c549c6344868516f149b658b92658a662c3a732c67b1cc949361c18385013a48a2836c09b013a0e127a4d24d20da154c7a4524d8a9e15347a24f479e8e41ac2a89070a4530c7418f8038a18f1a04863520f85a20a3a8e1c6870d122d82886c36b0d65) (ReplayFast.packedGroup 6 0x229413b8365114a224c00e809d005e08a49f788b4842b218434a85df0429218605185df10c2036406b80d5004a032c44e8f010d22251a433cd230b523422430c0a32922036478647b58eca3ff23d9cdb51c09028e05187b50f66251a41fc67119011ece06c80d701aa0094065802d003a027404d85df011a22748838525261a054c33886910d660ecc1c4816d02e620fc3d9893c907f232c433886111b1160e6c185831b1d1ed605185df128e1a4c065801d011a149497240a3814624f449a87b38bca2262222c36b0d59064e1b888e08147035c06a809d0136028c0c986710d2a23220c9c0a301ae035404e809b0bbe064c33a88c9042b438c4a341938146035c01785df0bb245fc2ef85d9014621f4356894681470854037809f0132023c04e809b128e323476b883f111239ec2228cb318fe32ec6668cc70a5212d41ef848b058e14a41b887b50f661edc3a8870b0dfe35740c980a3002609e248bd169084d11166468cdb1dae20fc0e085a100de027c04c808f013a026c48b8d6b1926337c69384af06e20b1c222879f22d21c4c3d0936301da069467981691959111604f8d6b07be12bc018801d084e10fc22284151ab1245e27f8916907f168404f809b1a92335c4448cc11a9e0f7c2578529222220fa66dc6910bbe1ab2646c6911263177c8714879907e48046ae421590f208544a3488981b203542a5487d81ae035404e809b067e232210ac5df0d221ab41b486910b42035c04e802f0136177c12685d90cea21f41c3821490fb035c017824d1a260074a4a809d1a46096c43e916d22c921f604e8d2303ee026c66d8099191a035c06a829b269609e41b793cc90f3177ca4c89311ace22242f285e301ae0354016802f049e21f4689836902a621e466283331a8e44341d9488981ae00740179497111124c649885e51125359e2ef86ad01b2035c01788750d26192412a8d670b4e344aa4cc88d01ae00740179497849e344c12d9495845e33fa9dad3b5064d4c1e314930683f73a1c0fd8e80955b17b4556549385560b541c381d101cd3f1e2f78fc6a923027404f9274a91f46bc40d548d82be0d72a45c7f51ef33de4333858aa913474417a4147821e051a0fcc1f303f20c8a9cfc4a9099d498e4f9821b12bd2abe344939f1ff929ee5088b19042e29ea530c06324c610523f0c7e114c22aba402c66706451b6636c8804918b18b4462548783e6521615f8240a9071bac4615481837208eaa3fc0ad057151f60e093f2a8f703dc95d418f8c52063a60cc9e902663062a3cc4c50ba551de0998954a8eb04cc4d554738d2a0d8aa38c5710c4116be34685aea85b403c653864ea1ff0c2c87f540b87de126293ed3770071231610e88c49f470a0c1c34d019a0211447d1517f8696093240cc18b10313f1e10d88c49f171314a164f7383a6502a699c23922fd341e7b98d331a0d3dce7b9825d04b23e2a7b9cf7304c63f1a744c1bb036606fc7444a8f80d22a3a87cc0f501f203f46774a8f80d601bc66242efa8ba098c1774a73951e29cc10d89fe9ff7146c93e4aada1f214745564edb8ae23fea6d8d4711db636c286dc29f01de436a960c63d258151c60d38db0a8df409c2d48fc8a8db0b2c1224ccb896e332aa35c0eb010551a60db80fb0dfd50f616e8292a0231a3411c943c9c3b38747cb901104ae3f5a70ece1d04ca096c7e04e1d9f06097c7b44e138cfe203a702ce051b2136f66de8d849c1b008c0464e059c3a068c7064dbd9c0a068c7094db19b7a06846d84edb834a3b6a86ac05521a9227644e80e6a8bb0104a2e546784d2021aa32c0410101518e08a8144a8c34e4414641e5836a0792737c2070b7a093a731ce6f09fe398a177d1d105dd44ee160913aa8bf16dc33c545d84c601faa2dc3df095e109aa2cc03d01010dd61888374a8af1d74422520b836a482c0a15455857a0bd2a26c79b0de53d2602a8597045d3d1e7a48f46a89726444aa823913c9512610382d90499511625d83e90879510e96d84272877004400b8230a457112491553f9897212b42aa53a9897218ea9d2c06b00da0ce292bc339236a01ac92b500f85c2094a462d00f0cb22312807d00f0d394e8629985568daf1b5c65553939c3616048565303905632aa1d7c681075d4b2625384cea3cb092411451c58cfa4e8432c86571c4546d619a833903820512398c7310b5944fe2b885d4a0ab43ac31f861e87a307ac1d283d09017157c3fc880b28761622753c06307c533a633e9302991701cc926811f00712b4e0e5913e928b01a48f24939a23a0942495c5c3254d247e07e82f1099e1f0c3af4913991610f49808037068e0942483c1c309ee4fca47ec4b51ce123be25484f91ce1237e1f490df26b615c421e48d1895e0f7c21248b9823e33a244ac1bb028921be0e191c48ee713a4201476191864b2441445db8ad61882282d189046b3b94997423381ea020a0fdc6a91d15006645c80192896244c2858cab105a1f1ca26401b8ae24bba00cc0192752006c039807111fa05f40ee81fb122624ac28a8cab106a1fb49d2855683f743cc4a240df81d600f48d8401ba892006c11989448037006c06f87731289037e48980df0036251206fc6930d22234400c88fd0a4a24e403a8073288a3a9a00dd3a51256006c47786830d3e20d43f6942b10dd019e07e83c08037516406f80db0a92)) (q (ReplayFast.packedGroup 6 0x98c02080830dba45147da8d85057e07cc6a4823f1b3a0cac26284bf1b32364c9c081c3037e331c6be4fb59cea362407e82630082020c37387c30dca1d7436e91431f6a16847db8d9d098a12fc6cc8d9311a213fc27a8d7d1f77057c6cb4fb79b12098c07e82c327360bc414b8d869f6b129407e91e71b2612fc6ce8ce199c2134a7b3c10526ce31f473a826300823a5a789c3c31b153c360a98d7c9df7081c0ff82b69df3081c0ff82b324323bea649c1ff0042360c77c8c9301193bee656864c9403361c6c18d8905660a5c5004ef98416081c6c3821101a6041c6c482b3052e3be423a846f1b36166c2c18a0184ca280277cc03708693bde2398ef5886a034c0464ef1a17e492a76bc3c91b1538764688e1d1d43056c6be4e1d89f2387274bc0f7010539ee07e84d29ceb11342248c7d1c3b05d46cb4815852e48c23d6c8b91b0a07fc07e87ad0f7220548b487e7096e01bc22684d319c216849cd938b1b0e0b7c9c68d8d038235f41288ce3868a362a670c44d096e20748f3842b19c2364c29d8ce31b31381621f844b1c0909ee164827a9c175124703c33f1b1538168618d909bb3451c6bf4dc187be0f646c88d8f1b7b11bc380401780da1bfc11887b7002e12426dcc09527ad36d61958db19b0e36b699d8d7e9b5705cc6c54d739b2a22e62d584b701fa352463e8d8b02f205cc6cb8d81190211243de9169084e10ac67084f5117236626b7c5ab096e45a439d8427002e04da6b5cd971acf05e46c54d4981fa0b3412e844d1995349e2568d948523169c12f82bf1a160254049800f1b0e35fc6b9824106fa0b6c14a87410522205c691c60d0c69342e15f806d0462462c89481f103ee1f9c14a8d870c6a4ce4876860d06f23a5a467c003001e233a684c097094e1bd2683d0c31b2533ee0438c7c99e747dc6be48b9836a06cc6be88b91afd338e2548ce3058612a431a860d19e60f548604cf7999a362a670c011058603f4254806f2229201e9cd8d8685e70b0c07e84a900de112c67088071bb209a412f826518fa362c6c28d8302e645246c08d8d036e0bcc9a0801122290bce67088071bb209946c1826918fa362c0b98d8104be36148a48d8d036e03f416182f3052a12a403787a522d21f9c3d08dc1012a18344438d86900f201c134825f04ca31f46c58d851b0605cc8a48d8107723632403c5a5089612a44038cf3884e45a46794807889612a44038cf38f7a4c4a403c3d71b1e005c00482c301fa338417882950b4a112c254917d0e76201c04182410bea31f46c2857b00ae48846c182971b0e221c3068dc119c71eb43dc931299c3112c254875f0f864c4a66fcd8b19b705840b28c7d08a2365a66bc4a91b2933360ae8d810366331e99e8d7e8b7305846c545b38b7216ca660c46d11212ede5db93cb1aad2ede22084471ad9183e6d8860e952b2f5c5cd838d16f12a4e54a8a8b071a2a4a4dacbb7136a04cc5734cbb86e209f2659c0f71c164b22649cc93195b130ca1985cf006e10f2649c4750c9932360da84f902913206254922a98ff043c3654193812a064a5c9c93f099d251e9648611127f1eec3d7848c927b018409d4937894e4d8249ad433242124c69b08080921703dc94e48ff8436299247dc4c3087923b68ce84ce91cf12e442548e185924d7a46ec63d227d23668ab93bb11ab005421248cb91963e5c7eb82591a81232e465826104b633f2465cf6904ce3432463c38703a20e0245ad351274522be97f822a914b3c4c1308ce09127099c12d8ce2911319d430d88c8832f04940cb42159a0e224c10a88891a0e224c10a8cfa913b2d7c5c7838d177122665c98b67071a2f0a449cd0704ca099c12d8d0a9113097c67b487da8061904327487386d20d62435c44d0882356a430c1070e03015c04646cd804200dc20a44459ade114c8464025913200942f9844501ae23fa222c8af004909de26c851109d9036609990c681af027c04c840d094500964a3802501b200c406b843c83270b1c36540d7804a036404f809921ea3c2c25140a38ce219d42e9408f8bbe114c38040258146251c01286931261009644c80d501ae09dc1d9906d111209dc01280d501b2032c06b889d04c211141d9809f013a026c0478ef11f6e3ed429488d511ce0e34463408f84ee009406a80d90196035c44e8261088a3b5c04d83b31cf601a404f8099011e064c77c8ef71b5639d477a84b108a603ac27f82c70d9a23420c9ced704ee035c06a83b304c2009406c80cb113a027c0c98fdd1d423f6c29484ff1215111606b80d50766027404d8fbb1fbe064c77d42778bbe3dac43980d501ae177c7b5809d013641b4464867108890856130826904ce3d9a051c0d7005e177c0518861042a09dc1279193126e224c43e886b1c3a026400e809d005e0ad4114487d8146218410a9193126e224c2f58f8511f509de43085df226a09da433c09d01364a1213bc861013a026c13b928511b909de43e80a32922224c172821504ee23b406b88b510ce24dc017824f013622947e68f0504b60dc49309186914b036406b85a50b5219247ec487d9126085405180d7126e17ac47d802f049e3e14435c099013605cc0b6886b0f6616a47038dbd034206946dc4867842a24dc01780d7049e0274433887d02e605b46d6886a90fb3ecc2d48ffe84ef028ca48893f10c2026c7a191b311ba) (q (ReplayFast.packedGroup 6 0xb7c2ba8037005e00846d5808d027e36442e18ef7086211bc6cd92a30b36160c0bf8ef92542280209fc021011a10fc1038d871b3a0b2404a824903fe0b7c01985a1096e04fc21594ad126a35f2a56cdab1b0206d49dd94ab81f6365209fc033126a35f409f84ff03b23662a54c2071b0e02540ff8d7d294a0b7c27f8d9903b2168486b813ea94f1884a05413f9b0635f427c8d9709fe36640f8802f0052039c25e8d951b2604fc6b0cd6718f904fe1ef806f0082479c6b0879f027e1b0a778c2071b0e07fc6c1802f0052529c2e785f51de23642a53c2071b0e07fc6c18037005e00a447d8d9109fe366426290bf27de42f408554a5840e361c0ff8d83006e00bc01482c91b3a28f485f8d9909fe3644705c5cf11f528f61648d9d057a36242fa93ee926b07540a942439c16361a0c9c32b00f201bc25480f703261b748be9143228a529451e8d7d0486361419f939b1b1a24d46c3424388a609842d48242947b01e40c986dd2286529422985df082e0d140b28d85090a098451e4193889a03dca33808728ca36241308d831b0a07fc8918345032635f2a52c4a918fa03dc2d0844d103a00244985479a892361a943cc811b013c8627c81431b2e06d40bb8d80832703dc169844b004a01d4254832b067e0d1c19d824f1b1a16840e08ec91b1e064c6c194650dba450c382881d002a050a0c9c1c1227e018c114810d0552064c6c34935838248022b9cd7d1b5636047ee810705a6366c012832b00ea093c2d08695250e023421f893502fe3c842398d8f1b2a36441eb84a9084e1e8c86791470292050c6bf84ff021a366401c81d30ae651e494e493585a6093c19581791b2e36ac6c08d95294624d46c854a381f63234a50cc810f861c3a943cd8b1b36015c6c781791b2e116c02a92870b0602245fc52278212489aa4fc34f0cf20f9c09184e4a93b129c1ec848c9ce3013c1eb80fb095201bc3de87c322d223bc73884271afa13d42d08d992736075c6c3809503ea0b2436286ff021a3f740a9549b857e52663258d88a5cb10fc22f843707c2363a8f7d2e51b110b662d082d91b0e0b4c6c482e11b3a01ac15d91ef2719525e16c8d87012a0b4c6c482e11b3a01ac15d80fd095a1bf2a36c1c100d60ccc45587a122f61cec00982469157003400788aa9fbb06d40db8dcb9afa0d446c645f5812a173c6c8806f0b7a366c07480d3019e034406585f518fa041494e8d951b02362425482bd052e099489482f10ebe1f0c7ee45f58b9e36442de8d9b01d20104229826701061b7437285f50eba3624404c2bd052e0bc22facd950bea12a42568d910b9e36722fac1091b02365407480d3019e01042d080950bea36446e58809058e0b246c68d9d0b8e17349e394971af94f1e1a8815302424f1a404c06910961fbc6be81b3036e35fc6c68351267917d60848d811b2a034c02085c31b36119474b85a104221b7437286e7228a20243e1946d1b0a170c6cd826708ca17d448185831e16365aa36c1f5058a096412053ef9b2a500c074810718fa36540848d8127de361406894991b2251b41275499821236040838c7d1b2a03a406980cf1046525e27f94958a923662a36c03701a610f2a01c4a709524fde6c994451b214fbe04a81b5058a0964955884b27720cac25584ad1b1636346cc8d9d23c70f0c66c51a9857a0a5c17791e323514f5e27f8f0ca79b070c0dc8d7d1b02056c6638c7ca797450c70390ab178236442d085bd0856114c6cd53c385ca07749b1810aa3b712ac8ed53a39b1645246c15363820e11d432a534d8c1a0a4a9a5c7bd0f7245649fb534188ea170c99f8436a627007404f80cb004a364c6cd808d1b2a11d43198d90a5cb192c6cd529d80e2041c07352859b0247dc034807901d2365c0c28345068236146c682cb036e1fbc001890aa4c3366493084f52442365a930cd9919be450c8fb80e9084a00440048d8b01020d141a0917d1b0a37346c6524b836e0b043f75201812a0b1c3d051f7a3ee4884900922b82ba362a910c1651b1547de6ca816100e612a425384ad1b22364c6ce809f07d2511486191f70d2a173c04493c2a403129463e8185068a0d2419e8d85240209846ca8d9b095212b46c88d9d0b764c0290cd367242312a42558d9121c23662900cc7d065602e42528d97030a0d2419e83411b1a365425484631b22021c98086dd0b424514a365131847e44c404351f7894a027c25484ab095a36446cc8d9d07d210d404590bea2ff09648b6cd8b068a361289fc3e7269944466c583451af93ffe07e8441222118ce84686331ffe36227eec1b51afa3204750463381f60f7c2538071020e3f746cc8633036e06d40d98d8d1afa35fc0b1809b1b2e42fc9158d9d0f7a45a421385ab267a0d446c2463381f60f7c2538633084e45a4888c7bd259118ce6b580fb07be01bc253809724561eec3dc87af0fde123431990e38c9636727eec0fb094e154426687bd22d2234427f84f51fb9431e3dc88469fff3ffc0da85b91af93ffe737806f012e129c07d87ef0f72359c07d8c811b2d39be15d82bd057e0b0c6c38d851cde367270ec2bf095201bc07e84c5097e36646c980971c3a36040dc85510fde1ee47ff908d889235aa7ffc4a909993f766be8ea182c6365a70ec097095201bc73a8e1d22d21e840e18ea09f6b109c2d48d9a998f39d40378d8901fa) (ReplayFast.packedGroup 6 0x6c4079813f2362452c6bf82cf03a23632214c2431b5605240bf833b068e10a464983eb010a4d042b98652885336ac0bf8d971afa36040a48d9109f210a46c88243068e0cec19f814901c2074c4738207273639dc04285a10ae2367444b85d291cf074c6bf8d8d11de361a121c14901c20934a2482091926361c6c882431afa362c0bc8d9709f2239c0ec81d31b1a35fc477c38906e228ba473c149289203841268209192636441218d7d1b1605e46cb84f91b563604214cd990a9e294a121cd8703aa073c0eb81631b1a35fc1c48d991b2e0dc427a8a2e8293090c6be85b90291090e2148243029110a6a248d87012a038412680370042094c03580cf029236ac0468d81087e10a42e78ef717da36746cb8d951b1a0b2425680fb0aa64a64a34442981c2093401080cf0292023421f8dab1b0251246c3809504a616840d88d911b1605e46cb84f91b2a03ec254842b11b21e8c16390cf1b1a05140e893568487090c2d080cf085216f42e18d9d1b22225e06790b31b1e0cac6d58d811b2a12dc1eb80fb0882225c2138d8d0f4607440ec90cf26ae21bc6cc442984920cac09e8dab1b02366c2b98d8904ca362c6c18055243a08bc0bc85691b2e3d242378428848736ac6c080cf01c24e2c12782531b06008401b832b011a090c6cd82651b1636240bc8365060a365c77c84299b22528c6ca42439b56360423e90b32682365c6c78d911b2a323486888ee829306c40708c7d02924e2c9cd82531b06239c6c3832b22fe367404a82c91afa362c19f89131b2a3604a0180f7038e4d5c36541498852366c63e8069036216842de85c31b3a364425b81491afa07540e781c91b1a35fc6c082cf012603cc37e41498852366c2de8d9d0b86364425b8c7d22c205246cc81d9039a090a8b0c4291b36038412681ff1b06362c8b085fd06d9458663e8d8b04c636241e483c30487244c6c041499b2213fc6ce85a103620cac0a4870f0f4e212c216807d0022005436582cf0592090c6c6442998fa0384214826704d236646c18d8b1b1232fc9c58345067e0cec19583471afa36341778d81038e4e1c6bf93570552451c76d8d870e0e1c341b887130f0235746d98d931b3e3672042c0e1049e16f4a198d91010a4582214c1d703b207346be82ef1b0102166cd80e1049a053c6be808509fe36640ec81cd1b02359c177408581c209340a78d7d1b360cac12785a10362052438790cf0f4e1b8c6b38c7d08a602140048428a2c3038412785bd1b3650cc6c8824d065616840d88d97089e053c6be84f902921c3c3d38cd70855239e6c1826704c647ba425c4ff085504fe318832b019e0384126944904a607fc6c38d83012a0b2442588e7027e31f2425c32b2892361c164809501c209340ff8d830042094c0d880cf1b16212c0468c9302f210fc6c88d97096e13e4a5588d8909731f4177884b1b3612dc2e18d9092270bbc6cd8c7d01e636340d880e100d2244c1958cbf2892094c6c18d870b8616f46c88d9d096e48048be9465089a3652489c2ef1b3631f40798d8d01c60e646c182631b12362c3258d9d112e36442e18912912f06c416784b7112e13fc6cc81d31afe4d5c65dc0930d95225e9dd8f4d012a00446c3842d0b424e6a1ccc2ef1b3631f407980e103fe37ec9c58d910b4216f46ce84b71d924d3c6c742ef98fa03cc07083991b3a0bbc44b82671b0632fc9ca94b9065616846c88453296e36640e98d7f228e1c3c86787a70dc60204004881d1b29225e17783991b3a31f40798d8d0362038c0708069112e0cac8918d830082403c126944900fe16842e685cf03e2361c36e917d223a364416392010e924b4c25a8d931b32502c0e9860d197635fa44bcc7d01e606c407188971b0601048d8807f1afe1b7436f81d30e0a1e546cc8149028613fc27b80151b22365c7858d8f1102365244bc3991b3a31f407994b91b22114ca5b80871b321b740e987051bb10bbe1cc8d9d18fa03cc6c681b101c2362416083b904d20bbc195924322c10bbe63e82691b1a0ee416080f3197e360c02082ef052a0a5c6c3820721562f041478d910b4218749698d92873331f40798d8d03620384a5988971b1209a41cc884506561d6c65f917d28ba360a44bcc7d01e652d46bf81d31b3212e4a5981b101c2036c06a8069112e099c6c18d8b03fe32fca5b939506560d1c19d8d910b9219e4093913f1b1e473c9cc93f50db9225e6cc84b9112e0cac8918d832977212c917d449012a361a44bcd8d1b3212e407981b122c21f9c8a685a1272a225c4258d82873303cc1dc8269245e0e62a5cc0e10b9e4e2aa5bc0f309fe12d44118d94a96b52cc0d88c7d012652dc6c885a5096e114c36394b504ce07fc6c154b7812652cc071863118fa52dc01b820b03fe081c6c1843d04ce1744425911d0966529c6c954b7a96631f469394b5822a024c0d880e10df152ce0708c7d016e0b2416782c31b0e36346c4820703aa07446be8d7f295e360c0208267236252c6195824ca95f448c1d4936aa7c308c43f7800727c152b603b802501ce0b548c68d88a5430b342528638926b00cc1a8893497db09242e785c30ba2367409f8d9b223a31f49508bed1af94a860ff8d830082099c1038d870592025416f802f0052239c07384a5098236646ca81c308ca280607b894491cf072c0ec8d8111ce366209fc20703fe)))) (q (q (ReplayFast.packedGroup 6 0x11342328d911b36170c21c4cbb838201ac11e80030012001402081431b061c3c8ac93950f4e168440e8d910b9e3674649c4ad059e1e82646c06d1b0e025436e87ef1b1621966c681c11afa06dc2d2c15d1b0108ce12e823288fb364421f88650b4216942d58d9b1b0a11f49ca8d971b0639c442348659b220f5c254843f0ea7109c8b487bd108d01966c78d9107ae12a4037809f087e08f404284bd191a36746498d8100ca01c4083929d23f6481416a8d851b0e36342d581b7122e4802032c09f097a32346ce8d911b1e021463e8483197616842d58d85272a0b4c8fd87531b0601949cd8ca7049e361c01993ef294e21946be4cbb895208f47644c939b2212a46c7823d010a36ac0848c7d23f64fa46c24c8d897a021416b929d28a131d618d81232821135621f8553047a1352639c23d1b2631c625384cc803b130c04282d7253a007401288531b352fb615f80f903e6090439c912f0f2a2fb46cc84ab1b52308604b8d0697db130c93b8cc9086a16ec6c783d51102366a489cd951ad608f46c28d9103e604dc3a087c31b564a1a44bc0f30101225604a8297225107569dd842482a349bc06dc3e907c2128a042c0db18fa021421f8d95019e362c0bc8d970e0211546c740db810a36540a88d9101c6118c22c89131b2d02166ca823d02a236440428d8501b612b425584a71b3a36646c981d703b2074c1f48d7d1b1a35fc19981d518fa225c8a38261219e366c3718cc110834aec6c741d59b2a036c2538d9302a236440ea8d97073311cc86141d5810a36146ca80db095636640ec8d8d03ae35f40e68d8103a64d5c11e8553256a499c38740db9b2a06c41cc8d8101b636340ea81d103b235f49ab8d991082365c27b8145112a1c3a420c8411ac1036e6ca823d01b6210463e8bed073236040428d8500da06c41658c211afa075c8ed8d98984302146c2806d1b2a08f45f681b105961e8439d8333048e004c3654bed9b2a08f40a88d91010a36140718097012602f46c98d7f07d2073c0e881d31afa36346cc946d09ee10d42398d969083365411e80851b0a21040498003001a35fc0e781d11afa363463892b490830e646c08d95047a02146c288411b36098444b8d99010e253637388958f86211a420c0851b0a21046ce949b108236746ca823d01b602146c281b10dea0974a4c48419b2a08f40a88d91010a361403681b101c60b343d0917d2576363c214c3e124b90e666ca823d010a36140d881c9038e072c4208d7c872b3624121d0e31b3508f607b80fb0485036e2d081511b22365406d8c7d1b56360411e847508de11cc6cd8d8f1b2e154c1ca81511b2251146ca80851b0a01b40d880e11b260f6426687bd0f761ee43cb87af0fde220424682c5057e360c3068d871b120804154828e847b05446c880e30875036e2d081511b2236540428d8500da06c406d83992646364c04b911481b702146c282cb047a08dc6c6894d01b50e662d081511b2202146c280e30732365c5f68d8f254e366c1308895000610a25f6cd95010a361403681b100864aec21486dd04721c143f78093001a35fc0a181cf1af90e660a88d91010a36140d8847108d6366c6c78261008625141cac097072905466ca80851b0a01b40d881511afa07540e781d7039236346bf8d991b020b2c04980fb073231f422691da93ff02040048426873305446be839902c627fa516c441250527fe6ca81511afa07246c081d71b3215446cb844909ea2f9a1cccd9502a235f40e78d7f012606c40428d8500da07246c080fb03aa363416581d71b3210fc8ed41519b2a12a40428d8503620e646c080fb02a213fc6cc81d903a621066c68d7f26ae0b2c1998cba82a336541cc8d81095203ec4118c7d02a235aa1cccd95095202146c28dab038e07340e58c7d1afe36646c680f709fe21020a8cd95095202146c284f902a236046d581c7039631f46bf8d8d01ee21020a8cd9501f652840428d85191a05441cc49618b7231f24a6d133010d244e7858d8e912b02146c28261112e366423380870dba45f43828dcd1b1a07540e88d7d1afe13dc9ab8894885302146c2806d0362452c0498d7f039e074421448efa7220a4a473c5710c3a175244bc0851b0a06c40eb81d91afa4ee46c6442999e636321ccc3331b190e56a228d92835f11940d7438981f203d4121cd811b5631f20a8c1b103aa07440ec8d7d26ae0e546cc414981ea517206dc1d503a237646be4085810a036c63e8ce30485036e06d808503923604079806903ae36640ea8d8d029206c403f917d02a251246c39201053b12ac6ca415199c6021206dc08501c2036c06a80410086360c6c781ff049e093434a834f02a244fa042c29d01090bbe7038d8c827f170c12740859afa04fc042429d9ace10a20d7c4ab128902166c081cb1b1a07346cc81c71afe052407081af049e093404285a1065636748a3870d0fce45320d7cd81039636340e38d7f029231cc63a820903fe081c6c18d8707120dc40f5894d145a06bc39287230d7a1e3414e89ff18420aca09fcc7d029203cc09f8d9d010a07fc1038d831b0e010403f86dd0dca1c143ae83991b1a0bbc4b091ee873306c40e88ef126ae051209fcc7d01e605240d88d27027e225c001800500821b2c6c182c305920e646c494af1b0d225e0a4813f01e606c444b807f001a4e5a44bc0690292) (ReplayFast.packedGroup 6 0x123c149836f1aba36642608d910b560f7c66f8426891f364c6ce84a5012602dc03686ff0f6e462c3f3860d091e14a46cc84c11b2216ac31a448f894a123a05ec4a5021a00cc26184c5097e36446cc8d930a5235741ef80bc802f0d446c2806d023e35fc0498121016e0434019838b037a191c49f89ff0e16005c25284c3098a12fc37f8d911b32364c3db85291aba0f7c1b8871b0921005e323893f023e35fc0de838b06a236140498123024202dc0168033010a1d2c2d083ed0b6636446cd8e0b1ce2361c2e8854b0c1a18746cc8d93096a14a400b4e71837a02dc01a81f706e236e48b284af0e72364c8b584990c1a09f2705c08504be09846c4929d18f91d2e3a58dc7810a152a3a5c647127e047c6bf8093016e06f41a88d8500da00d40908c550dfe1edc4ff870b071604340198d990e96364c2948d5d06e2361c2e8860d19bb12441ef8c728e9735fc24c806d0c1a18743a58d8698e723ec6c84c5591f6335c6c849ff8c8e24fc08f8d7f037a0d446c2806d0126048c09080b70192365425484a71b22364c1f694448c8f191c49fc23d1b291c6e30685d11b0d191e6ce871b023e35fc04980b7037a0d446c2806d12221bfc3db918b0fce00d449f8d990c8e16ac2d38d911b36511421c8d9308da365429488f11b1d191e05b93a90c1a191a49fc911006a49e46c88d8b06a236142d5806d023e35fc04980b7037a1e848be916902c2336c4ff8c7c922312dc25993f68e3736741a88d8500da047c2d086471a4e18342d08d9d1afe06f404980b7054d18ee3f3863a8c8f047c6bf81bd07160d446c2806d024202dc01985d11b0e07dc32382791b160a540b08c7d1a4e36e412c92d51b05191e04980b722d646e425b84b31b22437c6c945d187060a4a1a8cce306a10bbe2e485d10cf102f6248836f269902de15d8033016e093438d8d9d05de364405e80b7018e0434042832b063624442d085bd0c8e0bf46cd81231afa152c6cc886f0e1e1e9c425844b1b29244605b82bb0066093a38dc0b7057600cc12682cf0e3636321abc0351c150bbe05b835705de02dc01a82cf1c16367238dce07016d0d5e05b82bb06a300cc12640bd816e0aec019824d016e02f46ce82cf05dd052e1ab814a817b02dc15d810d006602f426184c5097e36546c88d991b261c6c12a832b10f20d446be84ff10de0d5e86888d086a300cc05b82bb0e36095408f812306ae0d446c694351ce121e6226908d18f91c6e05e84c31b2212fc6c983df098a36646ca80b7018e043401a801f004e00b42d085bd1b36112c213879f0e261c6c1b792291aba0bf40938d7e8e3702f42d084bf1b2613146cc84c31b2202dc15d810d006602141498d87058e36341da8cdd065617d66e38d7c817b02dc15d8027005a00cc04280e7017a0a4c6c382c71b1a093c2fa93a2817b00b415d8027016e00d400f8033245202f412782fd8b8e508205ec03506de02dc15d810d010a048c0938d7d093235fc6c986490b42173c6c88879292902de15d8027005a00cc0428d85057e0b146c48d87016e02f4901828e817b36141658d8d016e02f4060d2491b3102f66c282c51b0e0b346ce861d1b2618341658d8d017a0df46bf836f018e04342948d5d0e361edc24740bd9b0a0afc6c48085005a0aec05b82cb1b1a009c07382c51b0e00cc87682fd25f502de6c28d95058a361c15f8d89059636341668d9d016e0aec0868033010a13146cc80bd076a2b4c1d8829306560c6c6c083b70786186c2a893d306aa482c6be40bd859a367425f8d93098636441ef84c51b32009c6ca82c51b0e0afc6c482cb1b1a031c06080bd021a00d400f802d06de48a41be8d7f0a52357438a871b22d21edc24888f10c1a363c4888d8303e61b140208c7d256e42347da4935838a33341a08d8c90a7070c0dc8d7d245636022c1c0690a9a12ac11e87ef0f722122105c4ad1b2631cc30883d9127d06be01b843d288a23ec21c84a50982364c6ce8d99012e214c6c282070416361c3138611035e11c423a846d1b2e31f46c7854d07b224fc42441af840e361c16481ff1b06082c6cc823d1b36160c63e8267008206bc0e181c51afa24d46c645839b3636646d5846f1b02166c2c18c5490a7025c2608d99087e129411e81f100da0b344298d9b1c0a31f46d58d811cef06e48ed4e058b4e0b3413082410e82205c9504853887e11c423a846d1b2e31f46c7854d07b2010c4248df30f7609643d78d83091a08042eac6111b0d15d631881f1006e00842d085751c0a0cac34a82490baa361442982cd048e31f48a286dd1b2a08f495d91d51b1e360c2ca91f89c0b00cc0428152805300cc0428f0d095a08f42d0806b005239dc6c282070b86361c6cd80950592462c3f787e70f7218d43088d931c0a133a73bc029047a07c40178085059a39dc04a80971b0e364c16882010976360c94e8c7d04b209048a286dd23a939de166806b095a08f40f880850f421cec12383331b16363416a8858805300bc01481c3036a07046cc8d811b1a13046924e71858e361a6ecc1c122fa01ac11e92011b0e1b748a1813d001a00543f782cb058236146c48dd918fa4e6c2d085cf103a36426ecc207273651242de8572900f0704035823d1976341c36e917d22861c140a1800d002a324c6ce8cad1b2212a440e92010b42201a683c23d2576363c1f38081087e)) (q (ReplayFast.packedGroup 6 0x6546c282d3091e1b2c29ecd271b3a173c127448f85a606f601994b0832b005c6be81c1012a01ac05b8333032a129426084c3019236646ce877f1b6502f600b8d7d0382025403580b7006a06f46c980bd1b0a0ccc24781210f42129c6ca448f894a1304261938d1b3214f46ce40bd817a35fc0938125002e35f40e0806b00660bbc24780e5094a13042618255271a36646ce832b0a7b1e046d9448f817a35fc092812705de17420dec0bd1afe049c0928035097606f42478d84837b12ec0cac0171afa070405b8035066604843be839a82431cec9208932817b043400b8d7d038202f40ca80b7012a06f40908d85066614f46cc8035087a1684499873d21c21dfc74d8d80837b130425d8d990a52364a090c0b7002e35f40e0806b04e604849c687e7006a06f46ce85d10b4217249ad8d930c2218d213cc32b04a1048601a84a5024206f62e7843c824312946ce84b311be364a05ec0171afa070404a806b016e1c2c06480bd1b0a129401a843d0b9e03066938d9c817b1c643c087510e2a1cec0fb833304f208fc1759238802f00d405e8d9d018231cc00b80bd1b3a0b5c6c482e11b0a04841718d8d071202dc6c5816118fa336c0ae80870dc23602090c25d12c1030600b80bd1b3a0b846c282dd1b0e0b5c6c4838905c63634072811f1afe048c09085a107da16cc6c88d9b04be39c205ec0c1002e047c6bf80930246048405b80bd1b120b441698d871b0a06f439c85a50b4245942dc8c7d04c2366c30c85bf1b2118666c2806d096e24fc8dc45a5837a005c05e8d8905a63614036811f1afe030404980b7122246e42dc8d8b18fa03cc2d245d1806a10f20dec11f1afe005c05e8d8905aa36341688d8706e20b4c6c281f701ca02dc01a916b04fa18343088740817b005c0728123024200d405e8d85037a3644247c2ef087906f605e8d85071216e463e84b70066048409181bd1b16047c6bf80c1012602dc019834504a2168466d86c6837b09a46cd8d8b068a09442e0945e817b005c068801f017a09746b9825f18fa36444138d9a826f021c21f8434817b349c03683890182005c08f8d7f0126048c09080b7006a462c3ae912f017a363409b8c7d1b5621146c04137818201b408f8d7f012602dc3d0801701ca00d409b8d9119be35ba09bc43d086a168421f86f4817b039406882db1b0e07dc09b80bd1b21030600b80e501a2047c6bf8123024202dc01a8027005a02d40df81b3037a36646c08d8d217e36ac69282df1b3a31f46c48d8504ba02f46c88ccb08a23eea05ec085295a366c2df843c802f048c0908035005a02f40608d9d091e364400b8d81244e362421e918d0b7e366a00bc0c11b3a349c00b43518ba2364a00bc11f1afe06cc2478d91002e364c1a885d18b4251121a8c3511b0a01b408f8d7f012602dc0168027010a02f407380e923161f9c00b8d930182367401a8d230931123e0608d9d0ba200b40138085017a039c07483511b0a047c6bf80b70b5612dc2478d8103661c5a247c0e91b564d9c1aace75199631f200bc3551b2203046ce84b30ba200b40138085017a039c07480171b1a0d446c2811f1afe02dc0868035087a168437b949486ab03046ce83511b0a16ac38d40c18ba200b40138085017a039c07480171b1a0d446c2806d023e35fc0498123024202dc01a874b0c1a123c6c986190182315433c861b1112361c19581f7225a1ce439d916b0f5e1e8413e818d0c8d030605e8085023e048409180171b1a1d2c2478d930ba200b401380e701d235fc05b810d06aa0ed41d9836f076e43bc6c482f50eb21c4c6ae80c08c33021408f81210246005c6c6874b091e364c2d083ed0e363642247c6190c3a123c33c474b817a005c6c68123024200d480d85a107da364438d87418932364a38dc5d1005a009c04280bd01ce03a41a88d85023e35fc05b84af0e2e06cc6c08dab26ce39d43608c7c8e2f337ca2146f780da024c0df90dd01920cac38583b506de3572323c60d0ae233722e8c02d004e021405e80e7002e36341a88d850246048401a8e0b1b3617446c890cd08ea31f412e86468ba300b40138085017a039c00b8d8d06a236142e88d9d1ae6191e6c48d8b06820f0c9a345d1805a0d446c280bd1c16366c09181210b6617446c386490c9618746c48d951b26097463e8dab0c6636022e8c11f0242005c6c68273010a23242a5c3411b15123e1aa88c8817b005c6c683511b0a01b408f8d7f0126048405b84a5127e02f42478d910ba235cc6c48d8b070e4a3a247c48f06a2361449f80bd1b0e07dc25280d3002e3634036811f1afe024c05b810d098212ec2618d991b2636740df85290c221bfc38b87b706de210c6e08c7d04ba362c9478d88891f0d446c2893f017a361c08f8d7f0a96364426084bb098636646c98d9d037e14a4308848f14b5152e6ca83511b0a24fc05e8d87094a01b408f8d7f012602dc2a585d19b3a131425f8d991b2606fc29486f68a9707dc252811f1afe02dc09b85ab0e8236e43d381bf0ba236641ef84bd1b2502f600b8d8d017a362c1a08ccc817b12941a88d8500da047c6bf8093016e03248c586ff0e161f9c3db80bd1b3a152c25d84bd1b2216ac691803300560a4a2e8c4a5084e20742248ea118f9152e08f8d7f012602dc25283511b0a01b4064870b0dfe1edc05e8d9d0f4245a408680331b26) (q (ReplayFast.packedGroup 6 0x24fc05a8d7f024e049400b8d7d016e0434019829118fa36ac6c081b50756367417e827904aa0cac36543ab816a35fc09380791b22005c01a801f004e00b4019824d049e4f942db8d9b0ae60bcc6c44291802e35f449f80b7021a00cc14886f90382363401980bc85b7131485e42d9897a42f2148c0b31b32021404b85471b2502ce49f80b2826f168412740b380f2364408680171afa02cc0e184ff016e24548bd40b3816636142478d8907120cac00b8d7d038600cc12882d9049902ce1488d8900f2364416d8d9d0b560f1400b8d7d038613fc05a8d7f016e021409b8095016622ac6c3946d065636346c583c306fa0eaa1e2c0791b22005c6be810d05a20b546c38d8d066616944374137927e04da16dc0171afa070c03c8d9109fe02dc086893f22ae09e601a82788523005c6be81c300f2364427f80b7021a0e241488c7d1b5636041e28d9d22ae00cc04a80971b0e364c16d842d8c3a50f21e2c0791ae6364216dc0b51afe01e46c880171afa04341b7837d1b1a0ccc437874f1d350a461c480171afa070c03c8d9109fe02dc01a825d018216ac6ce813704f3025404b8d871b2612fc119c61d093104de00b8d7d016e070c03c8d9109fe04348ab40c1a5b650ec21640b580f2364400b8d7d016e024c05a8d89071203046cc84b51a5d030601680b51b1203040138085071204dc094412182f231f205ac1211b3a02d46c280171afa06ec04980791b2202dc086893f1b2a12a46c58d2f0d963664195833323c6363209bc1211b3a005c6be81bb012601e46c8806b016e129425f84c50dfe364c6cc8d950f4e0f7c27f8879084903061c481211b3a02d46c280171afa01e46c8808501ca0b8c6c68333018212d4a4a4121816a361403c8d91046604dc05a8d85002e35f416a8d8d066624fc0904137927e01e46c880b51b0a04dc119cd731b1104de00b8d7d016a36140908d8b0666363409b81bd810a2162090c0790242364209bc0791b2212dc00b8d7d0376024c05b810d065624fc36540b5806602d409b8389109a362209bc0b5026e00cc13c80c0826f01e46c88027005a021425284b7096a36746cc82e10253435c07340b5806602d416f80bd9c0e093205ac93f1b1a02d46cd85b70b7a02f403c8d911b3a048625b80c1802e35f404981bb021a02dc36540bd80f236446ce84b7002e35f40dd809300d602dc086803500660214195848f1b120e241269449237203946c3871306e2188424c8d931aba525205ac0791b22335c00b8079030e177c05a82e1127e35f40dd80931b2201ac05b810d010a032486781bd10de46046cc40b5a846028c2e98673025101e60608c7d04661684090832b002e35f405b8035004e00b405e8d85066636346c58079016a070c0da81bb1b3236046bf84c1078a4cec6928d871b1207dc12e8241228a1b7409b4079802e35f409080bd1b0a362c1998d8d018231f403c82330b420cac05b808505220b6c30cc8591b110b6e0608c7d00f208cc2d080b7006a0e2412e82db098610d421f88cf0de90b6e05b838900f208cc2d080c118fa09746dc8d87002e35f409083331b1a0cac6ce8d0b05b6024c1db8dac85b70e2468582f5001e4f3c3ad429185aa0b6c6c48d87071209746dc40bd818231f403c823302420cac00b8d7d00d600cc2e19197289209346cd8d891b0e0b7c1c482691b1a070405e938d071a1d74a2a40c184661684090832b002e35f40198dab1b0206d414880c11b190a4630c80171afa36ac6c081b500f208cc013802d010a10c423a93631b2a366c073823d05c60b5416f8d9d1b120a446c24619806a007c77a435781a610d203cc35700f236321abc0c504661684090832b002e35f401980c18666361412694971b2901e603c8c7d094a009c01680850172039c17180c081734d8c0a88d950956366203cc079094a08cc090832b005a00cc042835701a202e46cd826904c236248fd8d8486af09346c282611b3602e62dd80c080f301e405c84a5006a04da03cc079094a08cc090832b002e35f436e91451b2a12b425592111b3a36641ab85bb1b0a366c19982610c3236346c591e30215186611985a10242005c6be8027010a0ccc8b28d8d26ba361a119c035046610f2267c23d099d17261be8d868467005c6be80b7021a129426084bb1b32364c6ca81c3012e08f48ab8d95047a005c6be806b094a13046cc81c3016e12ec6c980970fde1b7401a84f70872365c23584731b1e4aec63e4121824213046cc80171afa12940e18d95047a043405b84bb1b26025c3654121806a10d421f85c9219e1b8c30d8c7d046636140908d891b2a0e2495d94671b1e14f64958d9a86af12b41ab8d9c824300cc09082d30a7908ce30d8c7d0b92433c371870d225e10fc05b82330c32362405c81208c37172438787c31b5611cc6c08d9509aa365a30cc43f016e17441308d9b08da21046ca45d18ba2020a119c25d04661746003823e8b93005c6be85c90386371c6cc45c9802e35f408681428b67173c329419584c2233c86e4121802e35f403580b7006a065416982d505a236146c68d8703820254090893f0f41169689b8932832b005c6be80b7021a00d4013802d010a039c94e80e90212365463e8d81036a050c36590cf0126000c3718d7f01020494093843f08ca43346cd40bd812a005c6be80b7021a00cc0e080bd1b12) (ReplayFast.packedGroup 6 0x1fbc6c98057294a0f8a1e2cd9501a636ac6c080850aa2525206dc01d1b2201946cd8d95089612a40838d8901d2034c06880b90b4200946d58d811c160afc24780da817300746c880651b3600946d58d81017236142d483c501a2034c07481071c1636246ca80db057e12a4225848f87564c5ca2143c5803a36440328d9b017236142d481511b3a00946d58d8100e2021405f8d8905ae0f146ca80e71b2612a422584c507be1d4c6cc40bf9b0a00740328d9b004a01c4042825f017e039c0598d94817f01946cd825f003a36442d481511b3a36ac6c082dd05c6361c6c684d522c902e60a88d9d00ca366c0128dab1b0201c404282e1201e4e6c9d9938b1fba361c0108d830172039c046843f1df636ac6c081511b3a36542628d990aa208f42528095003a364403784d323b61efc15e872d1b1207a41db93fa8173025400e8d9100de01946cd80e9020e36246ca82bd052e09942549128803b00740a88d9d091e130c9b1843a803b01946cd81511b3a00746c48d950712009403880170b42173c6c282bf04be02e43ad875f0e761f0c12081f103e6360c02a803907c20fa46c78d9308ae4b2205cc0b91b0e05446ce801d1b1201946cd85cf1b0a097c15f85a1091e36541c48dab1b0216e41788d7d052a4f0c2a38d8317da365c2a980be8a8f01548dd40b982a2367400e8d8900ca366c2e78d8504be0afc2d0848f071236ac6c085b91afa06d405c8db8891f05446ce801d1b12130c0328d9b004a36ac6c08071010a039c15d82e105ba0b8c6c28d871b1a097c0fb848f0b42090426ac73b0eb62112247cdab1b0205446ce82e31b1a06dc16e8d87012a00746c480651b360b846c2825f00da0aec1c48d95108a1d5c3f784a71b260fa447d41d585861e820a8c63100ca193206dc2bf0952112c2d48e7b0f7a45a439d927a817f02fc6d58d81036a0afc03680651b360e24012807108c2476c6cc815126c6036c2568d9d217e13546c694570f81036e15f806d0a8902fe15f80651b36025c05f800f1b260fa425d80db1b2e118473d87bd0e76490412040db812e0e646c94065891e36740328d9108ea036c448406580ca362473785b91afa36546d58d81047a35ac25481b5089213e40ea801111b1123e0328d891cde365411e8dab1b0216e46be81b500d612b42478d911ace365c64084f92695075622481d4891f11d461084750a8e365411e84ad0b7235f403580651b1239bc6d58d81036a20e223ec4750b864cfc21d40659b563604989847d1b3a01946c5447d9b2a36ac6c08085003a0f146c886331b25019624792b71b1e36546d58d8108ea364423e86331b3201946c9448fa56e363c2dc8d7d02f2365c24784f909ee36442a3c1511b31123e6ca8d9708aa36ac6c0855317cd0f1625f82d725390eae6d58d810aa63a820eac1b509f207521aac4a9088248b205acdab1b0212a42628d99211a154473d40b39b2236140598d8306aa36746a4891318f902ce15f806f047a12940698017010a22e46ce84bf098a364c6cc809707be21e4059944323161fbc3d085a9225e1b748b48d9b084a4f5c27a832b1b2e17448448c7c816706e40e18d811afa36ac05a8c7d016623421aac2bf05ca12fc6c984c51b3221e404b823d094a387463e8041198e25140dc8d80868b0b946ce84c51b3201bc11e84a503fe081c6c18d87057a4f3444a42919b120e2426184bb1b3a364c12781ff040e360c6c3826522a906be0e181c51b9504fe0d7813e84f3130421e82791b2e118c11e803707aa0fa46c984a727364ecc6c389471b3909e6664827924ee363ca2284710086364c6cd81411b1209a46594279887e11946cd85c324ed05066538d950253362c092c32b068a0cfc1a3833b1afa201c6c6412184ba0e248be8086818335f40e08cf2817b15ac2ce40b787c2330205ac4f51f7501e676b8d80805b0b4c05e402783724e0200bc0791b22335c6ca8027002e3602013c027127e01e46c88dab1cea31f401680b38f4e1b9c043402d80f2364473a80b511a210946c983d70936363a013c0c11b3a04946c280b31b32009c01680171b0236ac7c58c7d04ba362200bc0c11b3a09e449f80b5002e35f405b810d036a455a060c0b31b320a4449f80b500f2364400b8d7d016e04340168085024236246ca80c11b0206d44118c7d253a12f46c9809722ad030606082910166366401381211b12365405a80171afa04946c2893f016e01e46c885ab28da36340168dab26e60f1c73a8c7d097a4fec6a282591b261e946c187e70552175431a40c19b2a01e46c881251b0a16ac49f80b5002e35f405b80c1036a36046d58354824301e46c881251ae6361205ac93f00f2364400b8d7d024a36140598d99021a02d40da81411b0236ac16d8c7d05b236746c985ab07be365440e87a3219e3c846c540b5824a361403c8d91078a363405a82d505c636246b98d9c816b04a400b8d7d024a36141d58d8b06560f146c680791b2213e46cb806b016e02143d0917d091e02d430c825d024102d60928d85016a35fc00b8d7d00d602dc0198db90462361c0f9837d26724cec6c1936b052a0edc8958d88891f08e421080871ac10f1600b8d7d024a361419983ab8522005c6be80b7021a1b2c094c0b31b32009c0168085012e364c25e8128852302cc1488d98824b02cc6cc8125052303946e341259b2a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18e205ac389002231f4032803b0012010c020881d1b1e360c3d2859503fe1d7490a822c810712a40088c7d089a0e2436e86e722861f0c67040798052364400e82e5002231f4042938b1b06010413180650dca1d747db824f068a3212014c5c3027d00760088c7d1b1200746cd8079005236142e18140805336546c4807900ee02140a88029095a129c6ce8d9305ae027c07340299b1200746cd90e31b1200a40418d87058a365411e801118fa01a40c980950f421cec499832b02a201e403b8017010a02d46c9809f01ce0b5406d8d8c816b362401480831b0e0b146ca823d002231f403480b5032705440418d8703ee362c6c4807900ee00a400e8d9b010a031443282d50786039c3258305013e367414a8d930c2209ea0a8c0831b0e0b140088c7d1b16365411e8d8900f200a403484a5098212ec2618d991b26367405a8935038635f205ac611012a0a9a041c01118fa02d46c582591b06365411e8d8900f201dc00e8d9b00d20214902808311ee130425d84c307920f0c6c78d991b2636746c08d8d08b2025c16681b723b502d66ca823d1b1201e403b8029010a362c0a89205016a129426084bb0986360c6cc8d931b3a07cc04b8e33059a44bc0de823082a3362c6ca823d1b1201e403b8029003a366c0088c7d00d202146c38095058a459439d912f0326054407384a50982462c6cc81bd926a36a46be41519b0e027c44681511b25064e6c38095047a004463e806905ae0b546ce8d8d10ca324a0a8c5b50b76189c6ce8611111d02d66ca8d8900f201dc00e8d9b002231f4042920511ee12ec6c78d93008600c203ccd910052004463e8d95047a113425480b500f2364a06ec32b19ee35f206dc3331e1902fe900873b126502d66c88d95002231f4254823d0052126c7648d8e81070b4448240798f3a479a032c44d1d2d00c622c8cb28053365400e8d9b0062192c6ce80291b0a16ac6c885a100ca4c8c6c984b3012e01dc166801118fa01a4042823d00f20b44902830509820aa46cc8d8304b201040418d97229606e40e18d8102be35f2041c4630a9a385203cc23d003a366c3258d9d005236142d58d910b4201949918d93002231f46c38079223e363a03cc4b300f101960148d85003a366c3258d9d059a11b46ca8d8f00ca021403b92051b0e1684a228d95095a08f40088c7d1b2601e61ec8611091a1ec48be92ba806300a46c285a1003a366c0088c7d010a192c17d82ff1b3a365416685ab1b2201dc018843f08e211b46cb8d8f0086019490280e71b0e01e404f820b078e154c6c04065898212ec6cc8d93012e0192018c23d010a349c1db801118fa01a401893230982364c6cc80971e2636340e280c90dfe1dfc40b83970c6e23841b7860d280a361a03cc01118fa10fc6ca823d095a323444b807880cb11b46c784711b2e004463e88530b0500c603b80e7006210da014c5a100c900760088c7d003a168401480be80cb00440a08c7c8053007401280850b4e16a46ce8d9105ae485a00ec01118fa007403a8d8504c2222c00e80290d2a01dc03a85df107e01cc1af8d91002231f40c98d948053362c00e802901ba06f2014c01118fa01d46c2826100e624fc6c682cb01810076012801118fa005c042801d04c2099c6c28d831b1647ec89181ff068e129419d893f227e363c0148ec91b2100a625d84a2803b00746ce80250bbe004463e808500ca00a46c285d7016a48140738d87127e0b5404a91651b1a1cec8a286dd010e004463e845f08ce363c6cb8cc91a4e37346cc402980ca00746ce80250bbe02148fd80291b22028c6ca801118fa114c0128017047a020c6c1912303fe1a5489f8d8f06aa010c3d386e71d2d00a625280170866365406d803b2196092401440db802231f46ca8465047a4d8474b4065802231f403280bf8282361205cd11d049d020e0088c7d08a601042528017010a4b4c0418d930dba12f48a18d990856212c88893d680cb00746ce801118fa021416680b5240a361c49f9165228a1b7405c8d91096e019205cc01118fa4b940088cfa816b0b340088c7d094a24fc0328d91098212ec6ca8d991b2611946848e05037e07140fb8d7f1b1a361c1be936b03e6360a032c4530d810076012801118fa021416b8d9501ce08f423284c3097e36446c991e70f4e1b9c03280b525a601046c19395003a361205ac01118fa09841338d85272a360a032c0251b2a004463e84bf1b26130c6c891e70f4e1b9c2628d9908ca08f400e8d850b9a02040088c7d002e001402180411b1e360c89181ff227e0cac1a785f4803b004463e8261010d0046042807100ca366c01281511b3a02e4008801d1b120b5c32180e6803b365400880b90b4200746c881511b3a01946cd802500e20214254844b017e0b8407384bf016a364c3de83df122d004605c85a1003a36440a88d9d00ca366c0128071002e03440838d891b2a12a422580db1b0a173400882651b06362c02a8cbf03fe0cec01c82fd227e0f541f78d8f084e364c8b48ffe802302e40a88d9d01b636142e685c700ca366c0838d891b2a00746c8844b095236ac6c08085002235f41d58e7b0f821d7442293c71b19004606d8d8500ca366c0838d891b2a00746c8844b095203a405c85a100de36ac6c08071002e06d41e28e7b0f7a1f043dc91690eba109c1aa842b108a00441ef8d8f1b1a) (ReplayFast.packedGroup 6 0x4c00680291afa0074074801118fa04246c081b50e7e362c19583c3001e02540498db0801f00a46be801d021236040da8d9501d2034c0088c7d00d21fbc8a586dd0086021c927800f1b1d004e00680291afa007407480d301a2032c0088c7d00d2097470582591b12366c6c18d8b02120f0c6ca8d81036a01d43f787a10dba45a495d80131b1e002400286cb047220742148d9080eb00a46be801d021236040da8095012636d403a4013803a03a4069801118fa4aec0408d8f08c6003e2268d971e163642006c0291afa007407480d3002231f40348d8d0382003c6c48d95001a361419993b904c24aac6cd80131b0500360148d7d002231f400e800f1b1204246c0800d1b1a448c6c194bb017f004463e91231b06010400e8141005235f46ca81c101d201a413391972892366c1048d870b8248048be8d06801f00340088c7d001e098c12e80bf1b0607fc6c2400f803a03a40088c7d005235f46c681c1001e4ee46c2400f801a004463e800f0082360c03cc1ff003a01de068824c801f00a46be8d8d0382004463e8069003a03a48a5800d1b1a00a46be801d01a20254001800f1b0e01dc6c18201017e01e436e9145018232fc6c240c1866608fa05fc01d01a2004463e825d049a361203cc01d01d2004403f8c7c80ef00340148d7d1b1a004463e826300ee3614199887680ef48bc006cd8d00ee361405f80c11b1e365400b80951b0e081c04b8d93003a03347538d83001a0cac0148d7d038203a40088c7d00f236240a1913328b9030605f800d00060cac0148d7d03820074074801118fa365422c9397010102fe0148d7d0382007407480d1002231f403487ef0f421b748b48d9500f202fc6c48d8f01664b0c1318d9b1b0637ec9c58d910b420d5205fc0291afa07040088c7d00d2007407487ef0dba034c06680cb002e01e46c4810b1b160cec1a380b51b0601041318f67128a3644232853c816b07fc89f4079802204a463e4077865600a46be8d8d0382007407480d3002231f403493b92556098412e8d831b3636246ca801380ea1fbc3d086cb0dba1cec0028013257602041238d8f089a16849538d9080eb00746ca80291afa03a40088c7d012a00346c3814311ee433c6c786e3257500c62a8853e8053005c042815322da00c46c480291b22005c0428153003a03a4069801118fa09746ca844d010e1b742a492608063005c04281530062152c6c640318052364400b808502a647dc19580311b0a01d42d585a9048501d600e80e9002231f416592ab1b0604246c081b71b2a11340348ec9032a363c6cd88f7017e361a018c017010a338c0a94029a44236546cb8017010a054c8fb832b003a03a4069801118fa118c0188d9d005236240848d81030a04941a08349067a36146c69301059606dc2d085bb032a366a039c5150a362eb2018c03100523622018c01118fa365c2318017010a054c00e80e901a6033406581091b0206142a98349067a4a1498083eb0dba15d401c803b010100a6008801d05ca48ac085401d80e6364403a801d0982214c6cc401d80e636440088c7d003a00a46c2825d00ea00c46be81c11b1a021403b935d1b0e0afc1c480790dba1b948a2875d22ca0bc440a85a1052a360c41e843c806336540398d91003a00a46c282bf002231f412e8017010a054c19580790dba451411f8245000e1684a2292451b2600c46c740799b2a01cc6c8801118fa00740148d8504ba0e2405980871b1e10fc92840759b2a01d40398d91003a00a46c282bf002231f412e838900f2363c0218459128a233c04b835080f303046c3809d00ea01cc6c88077003a00a46c282bf002231f412e838900d202141f080790f42025c6c984bb01ce0b746ce80b50b42233c06dc43f218502d60398d91012e364c25d80291b0a4a9c49d85a71b3501e60398d91016a10d405a80731b2212ec6c980970872168403c40c19b2a01d40398d91003a00a46c282bf002231f412e838900d202546dc938d0f4216843f3917d0166363c1f080b5264638246c9935f1b3902d60088c7d003a00a46c2843f024102ce02184591d2d020e0da8d8080f301d400e80291b0a0afc0088c7d04ba0e2403493e080eb365414e8d99003a00a46c282bf0712004463e825d00ea03046c680731b2201dc25684a71b3a364c04f90be80eb005c04291f702a501ce6ca8417003a00a46c282bf002231f412e8389010a3524059844d0952367403a8d87013a0b7407380731afa02d4427807880eb00a46c2801118fa007412e82bf09520e2422686c10b4235246ce8417016607dc03a8d8d05c6020c05a8d7d2546026c04f8d7f1b260f7c80d81210c1a1d343d8827d031a124205ac017010a06ec0cc8d7e810700a46c280950952004463e844d003a0afc12e838900f301a48934075805236140fb80950952004463e844d003a0afc12e838900d2449c0088c7d089a00740148d85057e09741c4913103820372014c01d00520b848c140299b2a01d400e82e5002231f404280291b360094134846501ce01e41488d9105e636741a284c5097e09546cc8d93065606bc88884ff0296234400287a70dce019203ccd9b003a0b9403c85b31b2101e62d0801118fa119400e838905e6367425f8d9323ce1e9c3739466805300740088c7d0052364425480790b4216f46ce82c3010602d41318d830f5a)) (q (ReplayFast.packedGroup 6 0x160ea048ad68aeb0e341ba4573871a266213dc67504f5152e29e8b268a8f2c644be81e115c113ee08784fa858f0b2c1638fb28a7f3b94193453d98462bfc4f940c185960302279c0fb19011356225886a899f03d4a33449184ba4dfa090c3690241123e2548a2c887b03aca2c443385fe0ac2215c03d28d50b5616a8ad2885313d447e43d186ca0f42213c0f912910fbe038907e87d719fc44d43e38cfe311a1e4c6291b750f1602f8786878706eca3143ab80d607048c5439781de4f421cac1d303290e2616e861d25cd0dbe0e286fc86ab0d545db84510892110c6aa4355a7920d5422e84551abd0d5683a84631aa50d4e7dc904086a319b433a818c869f0b7c129434b83c21bba1a4c607081a165c336936e868f17c434784210aba08e42d843458d1a34ca19ec6031ed50cee8c88caa85fb0bfc8e093f085f71a443888f0123fa0b8465f42f38f4e0d52177c30710410b6e2ae85ae85af0e341ba81a11f390b462f582391fdd09e613c8bc107010b1609984f2854f095c86d429d977204cc4db4291881a4c5213ed1eb266109ee1ae835f05be02e213cc2df04a909a633f92fc84cf1a2412dc67b2329091e10d8246849b1ae4188882080930124201944d014d091e340881f0d7a1fe43b688050b1109168438624848712a441142418cea0c6c18c92f8847f1574345866a847b16f48074231881a167a116c0a105322282105c3eb086908260da8c98840f126425141f7871a2eaa0fac4b126c90756034872e837b34cc36c85ae835f487c80d8380832b04640cc41938232071c0cc418d87d610e20a8ca410bde2fe20a5c625093a0ada0a0c21b017e0ca209fd0df11ce3b6a09cc287056d04de301931d00c64a42094c62919d104960928129114a04dc2a888e4826f3dc41308d048253224c133825b1a32154468a4125824a3c7c7d785511f550496092812904b23cac2a88ff8825333d42a88d7a824b23ac7f941218a4a1a4c35840dd829e0c5c3c5401b8c7a006a066c6412501031632f90ae818718f480e40bf8eaa162a05dc09f097a4dc205ac66f0cee0d72042c2ff0795020e09988f909e501e6381813880eb0a2c2089290805b17fca1b40298bde294a00ed32718b1005e1438624802712ac0e287ee80230b8c9ba400f81f20752006c0fb2549001e86f84a2800b003c19580131b0a00a46be8005003a001c8918d83147a51e2003c011000e0032007c011000e007408580131b0a00140148d7d003a01d46c6800f1b0e28f46c181ff0059003e03a8d8d0026361400780291afa004463e801d01d2005c10393791afe46c401d80411b060aa41144075803a36540098d85001e00a46be801118fa001406380c301d20b3c65d8d9d00fe1b746ec923c8027362c0088c7d000e360400e80e90026360c8ea86e70f8600141668d9d1b2a0afc6c480d3010a192c6cd8465108e5252009c0050596363415f8d8907860b146c382cd1b3a00746ca800f005235f40088c7d01d20344042936b06fa35fc3258d9b076611941959179010d003e002801d01a60344065800f1b0a0afc1668e0b0729003e00280c7002231f40078d8d058236246ca8129017d003e00280c7001d001e002801d021236241608d8d057a361c1618d9d057e361406380291afa004463e80071b22004c36e93cb09fe0b6c6cc4013803a04246c480071b2200141608d8d057e36147b393a2800f00141608d8d057a361c1618d9d057e361470390aa800b007400292190022001c006c10b0039001e006800519ae364406280291afa007407480d301a2032c0088c7d1a4e36546ce84ab094e001c6cc8d931b0a0fa46c591e31b1a004c9dc400d800a335c6c880c5005235f400e80e901a60344065801118fa0cac0068d851b2a12b42538d9d1b260fa439f80139c16496c6cd400d9b2a001e66b8d91002231f425584ad1b3236742e78278800b00340038d85000a003e70380291afa007407480d1002231f41268253224a360c13182671b12366c08485c31b2a36046c894a9104500160148d7d000a020c00281210dca1d7436e9143005235f40dd8d7f001a001c6c28013001e362400b807506960d4c03c8d91016a360c05d93791b0d02ee00e80e9101102d600e936701a20334065801703fe02d46c7813706a901e600e9367005235f40e18d99037635fc0088c7d04f24b3c1774075803a001409086dd0e9200a46be81bb1afe00340038d850026003c6c480e901a2004463e8017010a4de46c393a303ea46a2002c00d000e361400980291afa0074074801118fa01a48a5800500821b2c6c1832b00f1004e00b80950126361c9bc8d7e800f004c00e80e900ea362405d83b72912004c00e80e9002231f403f81210006001a05dc0751b12004c00680291afa0074068801118fa021405d80070376070c0da8d7f1b3236049b381210dba1b9c8a287c301ba36446a48d9d19b20cac1d8912d0b91037600e80291afa06d46c09367099e00740148d7d036a36049b381c31b32004463e845908c603746c74121803a00a46be81b51b024d9c0e18d9901d2004463e92bb010e363c73a84631b2203766648d96800f01d46c48013005235f400e80e901a6004463e80690fde1e848a593af0dba1cec0038087048210fc21085a10876364205dc0291afa0074074801118fa025404980bb1b0e35fc43f873e80eb) (q (ReplayFast.packedGroup 6 0x22b20a7c63d0c99022645c86950bbe237401484d7173a1a7c41688370eca1f1c3c78089071622ac46f88cf003a136461484eb0afe29a45938265173104fe90d835a811305442ef8431004a3ad4322813f01160224073814f28e620fc2178842827f05442ef84311d6a1a5446e80250f3a0fb441f842f027e210c081840f040d0fb62ef869527da1214217869506c60fb40a684e4827f177c34a813f02a210bc2188eb50c8a0094073814f28e6210c32a8305081e02bc25144d78bbe00a426b838b1156230465588370f1e226a46fca4f0bde308a26bc5df0d2a0c5c0a88029117232d41b193ed02c21a7c2428eb510561f441f684d7115500a601488d90bde2f7246cca430a2a2912467c3bb118100a67c085110a3600a21d3c3a70752039a460ca390bde2f5245cc687115730ec2f78a58914b0f8487b46fd85621bf415a415182a217cc2f68a6891373d441dd44318c8610c42eb489583c225da449c1d901cd223e18b839d163a3d0a284c39d0799135e34a84d70ce619dc7b28363082e04f4284431b8636509a446c6b518cd222e1d280e68a7f1364099853f09d90fc610883f091130e7c426424d89b6093243fc7a917c9202e314880a90f309cc2194877a89229f2437c13327cd07de43781f7167d0826020820883ef21bc0fb8b7e90df2e1c1c68b5290d70ad486286fc8fff2c541b1433b8a2a0cea30ac7f30ffe1852432c0d1216d1cfe421835e841719cc33b820a88fb085c65882eb0ffa1d1c39f4019803211f21e2c0190789104600c84108d63006435842458032091203ac01900e9090600c82408177006405d40cd8032033242cc019227d004600c801090a70064a49484f80324bda426c0191801212e00c8f8a873f00641cf484380322a92420c019245120e600c924c905300648f9482780324812411c01926b9207600c8d24902f0064901481580324b5a403c019217d201600c90ee81cf00640734039803200e219dc53306751f9e3e682768f6f398c701465ba2b6196c70846a58436157418492070d4915f6960860a849b09342be841a8f5b1adc5f847a98a222faa3d3c37d03351e962238fe484d31364134479d8bbe19523c5d0431fa616ac82c47879f5a35d412c8ff48f0304cc7df477f9e2e3e542a88f908efb339c69f85511a751d7e71b8c9f04b238aa3adc4d907d51d6612c8e9c8ea312a4212461b8612186a36bc5110dae1d423a9c7531f1d1d5634886ae8ea716ac7cc47518a2222b23a7c2631a2d19e6145838686ff19e41bf94608bb313546b89447211d028e33a86710cee17646e780a289ab249426a8d6487c70f8c19286630cd2253a234c55d0be211a239fc5e52149166e30386ab0cda166a397c56f03fe16622eac38d1a664eac2ea470f86161d948c388210422156c2cc470d80a2128a2e3c7e114f516f62de81a50346387a2dec0050342370a23ec09b1eb50d5e9368b1e81df03bc6f280fd1bb503be07780f120150a5e14b8dc8858b0f84237835680a701540ff870d011a0344069938b00a611f4928873e80a71c3402a808d01a24e2c0ff807721d2014a038c2c5026614fa029c07100aa07fc3868077011a032c068938b0e1e171c85a822f0b7a1cfc34a949f045217d4028840b154a00e402993e5024e1d3c8a4872e8e9f149c0bf472f87065062179c2f310511c3e02a870d011a03449c581ff00ee1cbc02a870d011a03449c581ff23c10bce179870e8e9b06d40e08f44804f15440134427895a109a3a5c6871bf11d2625384cd233a02a23a0c4f909ee407a38bc71709fe13dc8324717a0ce13e4838470d8e1a1c5c0ff873f03fe1cea386c6050e191cfe02a822f0ad23d2239ec13d036a3a240e18ee28e7721349d986528e73144428d8a528e5f07fc486822e8e37011494a4719895a134a38bc1ff00aa1034117471380aa08ba386c05524491c2e494893d0b3911a63fc87a91006162c23482590b611bfe00b84bf25dd1bf602d822e8df31ae45cf4579999e35ea142c579050a188237bc287056903060e083331202030237ac09323990dee27b83c2804f129c07d80272411065e0e8837b032d1bbe5a68b6f08422d822b9c5731349197e2ae821b0cbd1b862998bea89c336bc34d41db8a66138429693a10a0e061c0ee813d03b51b6e28e851b15311b660dc81c31d1501de03b808c80a701c4029927c8da3280c363ca19042e086c54146c1961e144458146b1954a50a22daca211452146c50e44118c0a16d4a0d84108cd70a1c2ed41a9a61206a22eec211230d082e10585dc8cbf17942c546478a2613842998eee8c730c6c91146379dca4eda319c1e1031618ca31ac38d221640420c7c67d031d18ce1c686db0ae9189e0be808d020e408a30dc68927cd18661608c9522be1b42308c67b13b517fe28d93b68beb041490e45cd8b9a2bc42f98a128bab1a142f4869c8ba73e4c80682571fa517464f5851b1399173e55c89f28b9b17a450443758d120e34188915d064a1d8c3b687650ede45dc41b878922e20dd48c783bd07760afc747811501f205148b3870c8b93385c1d845c3857e03f4a3d825d1181099613291868b8330440998b168b6b16d42cb45b9806a008c09d45b78b5e0ca22dad2f7044e167a2d9cabd130a04cc59a45af95ae26940998b8e8b4f018c2ca920c8ae715cc4db45a581d649aa2c4c8f9276d) (ReplayFast.packedGroup 6 0xfee08b816f1d7a350419985c307750e4e14a86890d3a20ac3b7882d0eca1c7c34c8309155e0dcc9d28211009639f443f852706da044c1fa911f20860884188c68909923f4c1c58ca704a621949bd42218d121a7441687c704423c3c45689d30472254a110c6890d3a20ac3b78309274a2abc41a87ed105a1c7c60a81f9285626040f084b504ae0afc2ac8221123d07e64e189c7084226e2089c3730af6167418890370ce6156c33683af1272044c1ed8fd3080e07e460a87930d7e4b8c431433b8d1200a434e882b0fa220cc401862b0a6229fc4148a748623167481b855b09ce0eba118c051256e0ae20edc02903b6230439c41db8052076c4608b191612151c19d8b1083b721340ed8c2284434b8c1c9412d8d6a25e2039c07300522e8c11886890d3620ac3e88833100620b43e3812d15ba2b6456d88cf21cd04b62bd86890d3620ac3e88833100620b43b286b50cf60dcc7fe880f0422012c3158e7d0622513c0968ba1175a238c5d98561084208843374311934e26ac4d48829136108862d884e304724e240fc8733044108c6014868917461a6c41688dd15b22b845568ada80e71ad434480290d3219ec41f860500e61a6c41688a3052208c433a856f04221ed456e8adb15c60fec188827906da234c503483f8d6a1a2401480730d3620b446e8ae1107e2b6a46ec8dd0d6a19ec76748dd97962ec478c89ae85070c7414188d9870e231c0ca43fb8f8e136445683fb1041233e1fa882915022b8a460c6b50c52099a45cc2250b390c4618483109157307c525889b84363ff2446d0c1005521fe302823090a708e4571419183220cda188c311159d213631486b5215920a626c86891051210e2108926907f18a470948298ac21dec21085b10662249a412c4d90ef51e9e34094408e3703c438d471981fa1c622eac6850ba9031632b80c4806312ac018424381e6090a0e8c1d10f4d10c62b68430900b1a0480942a7857e0a9a3f3c6b525e106f634681bc8fab01a48a547a98d6e4e4a3cec06926a9075607a81d485f70264429409d8bf20bea03ac09d00e904a635a8128847f19f411f40c58d760312116c2e504591b6e07c924a801b06e40064031837200c2337c681240d19168368c8a8b9f173c54d4613a0da21322e7ca970db6147c54f420b8cde082a1cbc091072d159e43f85178a2e14746054565883622b458244bf8ace159494443039422146c8f441eb83d6474a0c4c51b03110bce179851b0c2500a601484be82a3205c15488c6805305444518645000e1d2c014869f105a173c46f88ab1e1e384c36b857f164d042e0f683030116042a39ccf8117b9198634491f4897f05442ef86551dda193412584bf0cc104fe02d813e8cc308c4206916f094512e65b9851b16bd0dbe25c836e8cb71ad44fd46458d6a27c444644cb83c2469a0a8c4cb02a234a22e6c1331dd1132e0a885cd02a220940a880070be6179c28e8a250d121a7c4168765289e2562264d3ad22e10e4e28f90a7106e1e3c41a87ed0d1244040f08391072630342ac84cb099244a22e0c2af0ca5023e04789191aa6115c6af4507a77a34ec229904089d713ac32d415182a239f410886450b822f942f985068c8b191428e87a88c8b054473e8211000e19142f993dc8c8b001c272c4e51455170600385af9606386c5af4531965a18ac53b44eb8cc213aa283c5171485139670d8a1889af50bc09987e70ed5121e583827715f110c6205859685a74e6c169442f8ad23c041f090fa84830a44206856d04810fee2ad8b22879b1ad453642d3849e0b4c15842498e7223620c0c5270301037e2b58290803b37d46ba8ed101be3c42003c249000e0072179cc1b0a2a302a039c073177614445d7424189460fec103413f816245bca064007852219b433985df081a4a4411888a3004a0904179848708fe014c09f90d5000e0abc32984c320350bce148856d0bbe08c44518025079a0bcc0bc8f8507db23ec32643cd852215bc2b688a3081a05340b180391f0a016ca2284a285e719d417943718cea0dc2179c66d05e50c56103831509450e962cf840b10510dc697f859886b706042fa817e867f177ca1c42f386be0bcc1ae42498492501c69442f38e5e4faa124c6950d32007454085271cfa177c2b4840b21f6014c0318025049200e49bb82f3274e0cfc1a0c0d301c607ba19fc01d150239f4031840b004a1a542ef856921f6092401c88430d32246c29380532192049c9bb949f03020cfc1c18541086a243431e943d10260d048028e6d1e2241c41b885ae86831a6448d835713823c3c5f242f3950239f403185690d2a177c20590fb049250e4114401d803a092e12582f2816b02d405c42f394d217a4632424b8bc217bc535401d803a177c17983a504950bce00e91a506ca00942ef8655100a07ac1e64265a8ee2912125d1a3004a177c4028654830b190c402408982fa0d040c2401d811214c42d0832b005222e434f88ab049620b4415883511be00743e387d10fda155c26c932f115a141c1798554849722ac3ea88de811322e4014869f106e1e3c044838b0bbe3d4446741db9e1e27ca044c1510112190c80e408982a202241258029004a099407388b90d3e20d43f6882b0fa220b43ed87c71156237c00e827703b617044f04265917200a434f882d0f8e177c045901d195a22ac24188df07ea)))) (q (q (ReplayFast.packedGroup 6 0xe7468e48e78d6e1ae459b48e58266248c577869a91c7396c12d414b850e052a2d2d48f0b49238644c81f708422a523ffc7ff07050a26144888891bf13644a948dda7362332469c51d0835233e82a80e6890b059c24241298c6204a2460d3231c12188a455c8851a26095c69646158c2a4b42454c68d047217949968cb0914f09cc2449274912b0be43284877842e1ed2437c4db14a1218e5958c1685a3108416847358bbe4a44014433b942a1cd419d40b1804202c2426cc09184a10845f140658082019232cc6590f690ece1c088c70765187e991923b0c3d095607282548a7714ec6484843a6da193241fd3bf101920e60728c5e84ef19dc13b4829972e2f441c68b728f371e6c62e4445888a11947548d628fbf3544837844d20d11f468358d4d089a41923dac67d1c4518960e18f08892f125c31247a5897a188a3cdcc4d0a6630f23bdcc6318a214cc61f466fa476204a2b3ceb720520ccc7e844878ace121a29dc53b1be1141e7af844d1eb1119e337850708ce116c2308d548e9f4c8c704930a8e6b116422690148e67326c12b8c9c8cdf141c337845d08aa35c2337cd5b08c642022ecc0350829141e28385d908ae11646bb45d99ada117c84e45c38c7a4b0443b8eda8b6b15bc2ce453b88c611346f64321864214ea2c6d449047a176a298c5311a190cb6661832d0b1916ce8909395079516366518cc48aeb28044a280eb1bc9159e2b38d1508ba3f922b3c46308aa34422b2c023087115861dd90711da23fd41998ba88a8f3b6c2ed860a8a77410c9f18d3c8a633f342268fd08a0335642808d628a0f421483e84651aad13c6278890f1a0609747c444f19f8a1d3c7b744eb9a063ea42268fa489c7018420a407f857e01fa264c4471fdd121e68b8fe708b23fc2208c45d08a240c2203c4071a2a1124689440788a2118c7f542f59a2e3fb42268ff080ff03d412e82f523a201fa1fdc3bb205a3aec1998fd4875f0e4c1d743f385524a7a1d7c3af1a290eee5f886e117ed0ebe68884411a250e4e1c98459089a3f8a1c9c7a51fd50d4e01f803d00090cee69584411a590cc607981e8811f023c2ec432d88b2111c76242798a0e09e2111c35304464af469d4321864234ec2248d36864311449ef42799a824144226904684ef19d41f9424d8f0a1f12111cf75088234d2107c0e522e904f61fe858d2041044e67a87df19e1012e089804b16f504be7e385b48227083c02586b5005212e4732812f02262d5c5638b61235a2642097c62b00962a145388a87235a258a089c4b90d4220dc3c788350fda20ac3e8882d0f8e093408988a711522b04561897304ee22b40f0942b025e0fd41118cf9078212ac29d8a81058203f456486cb10864452089c11316aa3c644c6411389721a8441587d1105a1f6c3e386990d0e2d7c8d68c6f09b222b409583f515020db44c985610ef61e9c18383210b66044c29389891f2610841ad813d124d044e45683f510fe044c4c7424d957e2d0478c8986841f012c35a8029049a083c5b686292386096a107c515041e18a45b1424d80961ad40148e650c522dda107c67b0d6a2044417874b0d3906464ad81331495012e025820f165a1a24014869d105a1d9412690b104f20642188d0b112b509e6a278a4a849b2ac44b78f19154508863e3824c841f1a240258029065a1a7441b878f105a1c7c5968aaf04220c249f38331032204cc60b910113020e2c1c682e517160ae405080af25c2061c1c188390cea49ca0c8c689009600a4196869d10561dbc41687c70ef22cb4557821106124f9c19889c913ce146c13c89a10d720e342ba8c41041e08840c8427980962cb419889c913ce146c01486890d3a20b43e38aaf042209e435d831084f3012c59683311392279c28d868900521a7441687c7155e084434c900309d60fd42ce86750ade15a44fa827906da256c11c8c7a865b012c59683090d1200a419689b28663012c59683090d1200a434e93e7105a1d94198813311550cc64f7868900521a744168765165a226c4ad432d90de2ed2188c20f13a9090633284f08447146c2ac420f89b2083c45642218a36136c7fd820f875e0fd42ad859c83b701446864113a5be2e940c38489070e035e15684a28097012c360804b03b600a4557821110fe159a039caa72162293a027c0f70101012e0ed868900e600a434e882b0ede20b43b2871f0d6a1a6402780d70a4e088c1848aaf06e64e94108804b1cfa0db4188811307ea447c82186b50d12083c315822084471a24014869d105a1f1c35a82670c5614c453c833b24fe22b206bc605052221fc2b7914f0481013e0ed868900e600a434e88350fda20ac3e8882d0f8e1ad434c82950726035c293836d20ae17dc1989037009e089c6418fd3044604ac1ad813d0776139c1968b1b12fe2c2c57881e1124e11042ac432d8ef608e41968a111f62252a1ddca0b04722bf2111c6990a4e121c72885b90276045c21c8eb920860ccc1118f9d265e2252198c3f5223e410c2b2822395ee2bac2108afc809f3e4c2fb857b0b3a40dc339866d06a2013c49c90431fa60f5c0f982230e6a1e6c20284412099035e14a868900521a7441b878f10561a6433d860511460a4420680d710fe0db42ad903b20a2104464190571fae0fec729840709ce1b3c196833107763af42e181631a81101e50588d315f9) (ReplayFast.packedGroup 6 0x34c38487371fae115c4e147378e1210fc49f870901a63f6439b89c39e163f2a4d9c1a7227a50c239bc7371faa3f4425680e908b2343407f81051ba23c8c4d9855126551cde7e884ad0e1210fc0748cc921863f2c7e78459012e34340ba810701fe058c7918fc11ba23a7c4d982c300d606d439b47099fa203a42988fcd020e03fc082806f09523f046e88f23012226cc37587091fb20b0c4e14709820e3f040378fd10952041479180ff1ba202444d986e90db63f2438489411fa9270e8dc81b51373058c74f470981fe37447e881051e4626cc37987c3095203a438449b3918605bc71c41958346065477949af87123eca4d5c43d1a1926a6054829926f23eca481c29501511cbe39792b8914f1ee448146c18d820f2a33fce35195e09647214377a85e1d8c3ec917725ba229c1bb43e38cfe0f8a49dc605287109063e682408cdf0af448b44678cde119a3e8c68d16f9101e3e8840712751d664cb813316b914863ac84f0885313d422184290f461f5c2904877812a4a2a283c50710ee114c2258cee90ef3d4c2328cea880f118c228906285eb101c17a482386ca21da3fbc06309451c460ec88228a131af43fb825a86cf1a4c1b38509221d052e2b5814b01790b862b485f90d2243ec65f80e505c210d4388439f8f8e1d944918e12840b0a1c17f84330dfa081418e839e934f13d427f8ed289d713ac6808463089233fa4c7c10521652636113822500710d4e1a980808a0f141c67a4987a6d6193a4bec0f3010d25de07d84d2854f01bc04b84af0f4107ce0f982a704ae52124b1caa1148e2bea4b0cd391a7e14a466a495998962da411c8a5c929f382432645c38bee170a4a4d30f0cea005a4a3c56b0cd60a1c7cd84970c26210417185d0928b1a0473f45b18bca15742d8493f8b764db246ac4a7109122ae220939e910b1c148a184ff096a235429c4741a04a1d0475984f51d591d663ac8885127e095c45584f9197124fe67f84f9196d2216442826304ba3a323d9cfad204a095c7fa47598f6613e47488759197924ee6a384491a9524e6232844b1a8d18965348625149d24d6a0983828bb3007c2ec492d9fbe353c13090728f6722ac7c345bd992e16f422687b292031a4c35748f78872410a324c61d0c9123ae97d91ab056916f62de8ee10b7a36dc70748e3902a0ae245cd39b27d60e02280c5011f410e96a0d8039044e0e9217bc021044e104c05780bd05ed1406280844d08b241e2447c56f11712226109853e91071a5454085f71cfa10bc03191e4888b111484a41218c0e048243cc351223e165a39fc05502c61cfa2f0c9f3164e04cc61141ff83fe178243bc39d11ee1a5444748638cbe2f4c81047a984363892312ca5914d61894536474b98ba07844fb46c7a1d6128a05ac693016a0d62360c2b50572080447546258bc6188a10ec62d043917be28785ee8c47136428788828a130c5c1ce948d0a11186e18b92ea843b08743da45ef89b21a2c1f545e1a7664e543284515819a4ba225cc0e101c619221dfc057082906260c4886285f70bec3128e7885f706ec0df8eba81fb03f407a8d3a849309247e386c085e715442e342ef806e2b9214ec62d10ed064683485ab1fc104be097804b053a18f475a8190853b06442f785e1144a2ca462e8c4d0f52145461e4267892a188a09cc28710aa04e424b8099015e2104309883905f506460978267009615ec0c88287003621a424b92710d3a20b441b878f05de12e430d8aaf053a084409c8925015e2102177c12f0096006c93882870cfa2c7c58b8ae91606260c59486b709b60efc2ae82ee832304bc5ca874b0d3a096c41687790f8e1b1c17984b9032217b4480861b05ae2e3a363c12f0e961a7441a87ed06ae2ba458f89830d8250aa2f6cbd1177223f48e345d1850e0eca133c2670d1224d472d42678d3a20b43b28267154e25c48898a8284cf231449686b7162d092e5538f0f12e104be09780290bde17b42bd8a410186092a110c3090a7d06462e88220825f064436386290d6a099c31486b50d3204bc73246c7832218a435a88e283231b1c49c887916f61a2455793c10436064243cd1b305fe22245ca84b90d1221e413344b9933212e44728b5e90f31a74416876510f2240425c944f0ba12406472822090f31de43b2937d1202084443c42218cfa26944e689990442278249cc6c7165a46cc17f8e5b159a2c0c58f851b0d3a20b449c8ad711130a1c37b8497268a02bc444863f0ca124e633e8edd04422c5a363c6c7118a24e44b846c7963e2c0c28d86a1105a1b1c54186bb12591b1e58f851b0d8d24e67cf8aa6926b2314545465985fe19621cfc28725d61bfc9a2839e805b18f4016493387fa234a495c0350331249e31882da924b4bac88b8854924704cc19485851885247e1c58bd890a320d428f88508d8f1b1c8e24919941a29e46588b0a915304cc308c6110cae198c9f345778aba22a216dc5e505b5125e2bb84968c8f1adc323436f859e0dba48bc0fb1ced1a9634086a485f7040c17d49138a3a2392488c3090616286a405c365073a021232cd2e90c62202a062c0c50cb2096a487c51d21450c6e336831b109d1d260788748921b0bac4c0490589b21e9a480cb8f1606304461a89cc91fb0a74574477581ca1dd213dc67304f523de9998f43273623da47cd3770e1523de58a835891d7)) (q (ReplayFast.packedGroup 6 0x3c8c2a7842921ea3f3421c843b0d5e008c0718693011a2032065c16702aa343474f845d09ee2faa009c00100c208a47e682991fa6004c7ea84f50195004e14c8fd3123608a47e68fd108922fac00984f91d3e0554480883e853305ac79181591d3e05bc68682291f9a3f4412184ff051b15047ea40cb97d61144065422980c2477c49e911f0ad24ddc348891b1d2902ae6f580ab219e3c8c1e1819383263bca106c4ab0417153448541f58aa6153479181bfa1c23f52081c45902de3432065c08d1a1902de40e8652815312a404ac0f111da029a045c15f1d3d019625684ab1fb2212c7ea40018116374407f8d0d02063f0486b8fd500ca3c8c7e88457012a3ecc00082ad119a25344be409580d2025433740018116374407f8d0d00d2040c7e090d71faa019479181b91fa2154425580010cea19c433b80e901a20834146837f06f23bcc7e48093077244ea045d0d71faa019479181b91fa21544255845701d213343df872d03ce022c71c80651e46033c0ca408b9fa2435c7ea80651e461544255845701d201140d39319014d019686b8fd50002034c06780d1102a04246e88fc1016e38e4032871501520a5414c808b1f663bcc0df820d051a0694088923e8153019437680cf01a2034c40a8dd1020a343401e80e90151019606780d101a620546e8810500ca343205bc0cf01a2034c40a8dd1020a343401e810921ae3f5400086710cee115c7e880cb0236064c77981bf016e07d410183c507aa082c45a822f045215ec2ca82951f96425ca268404841700040fa8203019e034406988151ba202440828d0d007a04247e08fd121ae3f542558457085615d436f82c1057a1bac7e48fb306f20a3414a881a83eb033c06880d3102a37440828d0d007a04247e0845701d223347b4842b053e477436f40b782123f0406780d101a620546e881051a1a115c7e8805f00c223347b48fcb08560a7c8d7909681671f943df84d2815713e4121408b800219d4338867701a20a5414c837f1f65009e03486db114d004e27c81571d3d002e9648fce8003435c7e880d3019e03447ea84ab000215442a68f231fa6041440a81091a1a37447e0800b1f9a004c238893f0876082c2df401388ae3f4407493610921002e7ea800b1f9e033c06880d31fa2154479188151ba2041468681091f8212ac0098295053e0a647b48fb307124b9c7ec860d058635a492387c08027033c06880d31fa2154479188151ba2041468684ab08ae03a4476881a80173f442a88f2302123f0406780d101a620546e881051a1a12ac22b83df0016206c37686e922d21e4446885330915002e7e8845701d2034414a829f05323da47d992e70c1a2e4a000cfd11faa12ac22b80011f9a004c6e8808b1e4604140848d0d1f8200f40138fcf00161d241738df2804f0414686803d02123f040138fd10956115c07484cd1be61eec46686eb10360a5414c89ae811702440378fd108ae245c0138fd10956115c1628d0d020e3f0416082bd1f923ecc2a287bd0f7645a43d786eb01163f3c1ef88d103ea13fc7798e9f06fa067a045c0e901a2187464a8f6904024b9c216829506fa133c055406588ae0192013cfd9004e3f040838d0d02123c8c22b8fd1108e1ef4032d17d0879009e048806f1fa2115c1618719122e1ef4791917d020a26aa009c0011f9a01bc7ea84571fa2040c0808fc11e46004c7e78097004e3f641618916804f3f3c1ef81011e46040c7e080ff1a1a01bc7e88fd508ae18c401380651f95009e255804311aa37cc3de87bb004e0e8413187970f5e0af42028615293901967e7809702023c8c0818fc100de3f4422b80650cde3eca032c05d020603fc7e880d10116019415692e711ea165455940659a1a23340328f688027004c045c6e70f86022a009cfd10956115c074801309a5022e22b8fd10956022a009c1011e4603fc6868fd108ae03a400181031f820af47d982c31fb203fc68680b31fa100067e88fd50956000405b8fcf0e12374407f81031a1a3f0416182bd00263f647d987bd22fa02ce056849d07123f2c46680b28e133f5400080b71f9e0b1468681071f820b0c15e8fd91f66187486f42c59fa212ac22b80e925360b12267c1a31de50b1622b843c816f3f4425584570a8a1ef43dd917d0f2e1ebc05b8fc10206041c4d58dd0816f115c7e882c105860af47e48fd91f66133c6e887091f9602dc24882c51a191c26478852903a23bca248c4910855133e22b80ff1a1a1c242678fd68e133f6422b8fd10bbe02dc7e5804301660f64a4e840504c618522a2c4571fa2022e07484cc80033f447ea84ab0002374407f810302023f040098d0d1e463f4422b80e9000701a43de87b922fa003400180808027115c73d8fd080033f447ea84ab08ae03a404880011d3e01ac0e18544800302447e88fd5095603a406980d1019600047918105244e343403487090dea004c7798fc9023e343401e8fc108ae03a421e86df0dd626a2005cd0d007a01a47e080911fa212ac22b80e901a21d242668df3052a0a643dc88cd1f661bd400993691de60df47e4400181223f447ea84ab08ae03443848791001a01a4000800b1a1a041c7e0808b1f9e1d242468295053e0a643068f6925ce3eca045c0691a1a022c861470988ae3f44074920888af3f44069843f08ae3f4c22a84491f9649447e644579fa2) (q (ReplayFast.packedGroup 6 0x45a47ea808b807a123a032c00d1f9610fc22090c31f9901860068fcb013e00047e880611a1a01a407b947b0dba022c7e684bb07d2019407380bb0032072c7ea8ef31f9212ac37a82cf058e08cc7ec4065813e004c7e8806101163f3425d9445218611c40af8e9f001a3f2c686947b22fa03847e88d0d01ee01a400080951f920704a128065104e48047d9409585c602da045c00d1f960184686947b0dce1f0c07b800d11563f2a043c0091c72043c045406182ea004a006c013001238e424e8dd1010e3f347e8800d01e2069c79181751a1a14c41a986dd02be3a7c442806080bf04440d087ab246d004e009849f1ba1004e0048e3900260054791401380be004c030c2d91fa9017e03084bb1fa6002471c8fd1001a0694779815b1d3e017c85e8fd480bf03c425584f700bd01e60008dbc80c33f4c7e68fd108923f347e98fd101e2056c74f82d91faa15342548885241101260048e39002b069c00640139fa6002471c8d0d007e08347e8400d9fa203c40048e39008a01847e9800d1f9611542748d3100921bb400a8078801b01847e98fd101e2002471c8045000202a41f0800d1f9e129c05380950de610fc23184610f8634347eb84d100ae1bec2a690171fa9003605480db0002004c0048e39008a0032054c0611fa63f440048e39008a3f3422480a880c301847e880f1001238e402280a101563f3423990c31f9e129c05386f30f861344059817519923c8c2a88fd4816711cc86184a281573f440048e39008a12a40558fcb08820252055c061000211e43804061801238e40228d0d00c20032043c46b218501867e88d0d1a3e3f2c21f853108ca3f5c88f85fd0a4d017e04880091c72000408781c322ae4fcc15d870700321bac4618f2280b350c4a418706809f03e4909403d89ea13fc4dc8fd28063195485a8598804f51ec8ec88d4804b10fc237846d1a1a3f5c07b800f0f7a45f404380cb26a1004e6de8d0c801f1274013400d887a03ac1b040099fa200347e980090aa63c8c0aa8e9f1fa200347e980311f96004c0078fcd09f2009423d80ab1a1900960068fd3001e004c7e880090aa61214791400f9fa200240068fd30aa63c8c00781be8013003c7ea80311f9600347e88013000200240aa8e9f004a12b425484a71fb23f347e7846d08de027c05d8fd700ca22d4359864100522992012c00f1faa00240068fd3004a13e48708fcc804b00240188fcb00c200947e6803d03763b2c7794025801e3f540e680311f9601847e8801300020f84236846f09823f5c686802501ee039c15d8fc31de6046491a8ea5051200e201ec00d1fa63f44009843f21a600f436e8059009e343202cc167001300c47e5800d1fa63f44009843f1e46002423781571f9a3a7c27c84a9036a00f43dc84f2807b450c3828425002a0512004cfd11e46003c7ea80311f9600347e98013087e34340048dd1007a060c0eb8194804f31c47e7400981f6000404c8059093a3f3c04b84a7099a1ef43dd917d0f5e225ca3280091ed212348b782ad11ae3f0440380271f9100f607d803c801f3f440068fd30026017c79181551d3e031c007843f0165031e382837b032502ce07b84ab0a9a482202fcfd1001a00c47e5801300be3a7c0ee843f030611bc7e68885218d017e7e8800d1fa61534009843f02ae34344238003837203ec3de87bf000645f4396843d010e51941988dd105d23da48b78fc0806300347e98fd1002610fc2a08fd50a9a12ac02f8f2300623a7c0ab8d0d28f61b9c3e18848806312ac2a684f7006203ec059405f832615047ea800d1fa63f440aa8e9f06f6433c371947b001f059c686400d9fa2004c21f80010a1605ac0b781591e46343474f800f1f9a11ac2388fcb1fae51ec01286e522fa1d740638fd500be3bcc0068fc1116a21147e48427100e3f62063d47b0dce1f0c2a884ab1091017e260804183a6150a006d47b0dbe1e5436e8705004a010c7e681b500d203ec0008c7918f6024c08a83c3228e1a3c020800d0fde3f5425684a71fb23f3c40385c507d23f2419780c70d8607c401c805f11023da2063c3db07ba47c2020d47b0dba1c148a386e70f86010c00082bb018e01047e489770aa23f542608892808300041c882c703ca068c6e882ab00b1003e0b58f2302b23a7c0da816f1a1a01a47e880fb002610fc254824309fe3f5408184771fae00941148ef301260a6437687a1001e3f0402092971ba1003e000800f05823f644038fc8808305bc686816b1e46056474f81b51fa203ec009824309fe3f54081847704523bcc049843f022a3f5c1fa84fd0a0614942858c7918f6032c4be86dd22861c148a3916f1ed20104153849d1f9d0a9e1ef945b0f3a168c18983eb0d9e4c0c526429985323432114cfd71a1a004c21f8ced03a63f3c1148299a2fa10f40438dd1019622d2114c02500021ef415382bb01ce13148b18fd88207056474f816b1e463f440b78d0d048613fc7ea84a9082e03ec0098c7918f63f2c241804328f60f5c76485df0dba1b7c8be870502060e547794103848613f428181b500d203ec0498115228e1b0c189856310423afc3b88c930669032e8b788ca807b00f494640138196004c0b58f228027032c0b78d0d00263f2c7e881031f963f44a3d86e70f8603cc9cf8fcd2186002a065cfd3123615047ea86991fa6004c7e580010196) (ReplayFast.packedGroup 6 0x1bfc0a8849d0569064e0b48b1f0bbe180c2fb836d0326223c1288001032a012ca4880bd04222abc5b786850d3a20b43b28323128e2ce20cacc5b16e1064e30285f70c06177c1fa8595191e00040c9819516e208e46354195852a012c0a58c1b172e512c04184d702662d441ba88308327512c532818b147505a6a1c819302d22c7c2fb860318d62dc43468a6504720c241c583350ee21d944f4944f183505a6a1c86050c0617dc0c98b7118d6299411c816702d62fd417f8b1f23a605dc0b4817313d206540998c1a8343165425093f0832b390464e8e3708ba098c71d85951c51064e00a94390bbe06540c98685163e06841c5899128964e748b841a18c0a06540b582ff010a474c0bb817312aa512c4dd81a109e2147460d41a18c0a26ec2ca8486832b50e458f81930c0a177c3428c1b031604cc9e08b4c832750e44f2860517e6177c58f818b9226306a0b5cc83178210ca0b3c085069e00020adc3a70c3502c600d80b0807b17f401e8e7c829f17f40a7415788620e920aace4f0d52399a0a3c69126dd02762fc90f51502027423583e105c247f20a2c3fd08d1050e1858b3a822b26f446989dc822304cc1f1410382a2193a075c10301e603ac6e2410382063d8c6fb8ed51f5e069c0da91510e763fe2081c6d9020613fc0878def1eb23e9c0d381e704121ca439587032551040e6d381fb1d32069c8a8873b1d5503ee9ff859881ef165413b898c81e30c5c3ff40e78eb22b2a06dc91524b1032e1aa81770445031e2b6859c817726fc5c28af310322fba05bc18b06ed02ce4c385da8163500442e40ab8a161aac48d409f8402027a054c6d114d22adc1098b26814f2394593409f851e483c773409b97b6318c04ac1e113f9022e3ef893920c6114c6a5406783c6019c2ac4087831650ac0f092e10a6a14dc1de83c1071e0a8c95f40818472000203cc693220d01d64eb8421137d019609989e280c317ec03a4049a87e350a020c49b002d00f621882e0804f11ac04e40158bee50e2009c46d223d003e261847e80171a143e84003a8de40ba000c0131a1a000421f80091c7200fc7e880f701021b9c3e18003001500067e880031f9e00047e580131a1a1164a3d80270dba1e442a088f10dc23f52000c0091c72004c686803f00020f8421a8fd1094a13047ea800f04163f4a007c00107c210d487b911f001e3c8c043815f000213047ea80131a1a3f4407b8fd9094a16840048e39007e01a40018fcf012e3a7c0e1803d002a3f04161836f0faa1b2c7e488b5119a0cac10791850b2a018c956403d8026343407b8fd900063f3c04b8fb311ae0b2431d8da8802b3f6400084c11faa004c68680f70b4201a40078f2300063f3c04b801506de3f2200ac0e3078e4ac415588eb239220e2009c00100f2004c7e98fd10002000c7e780091c723f2c02683d908aa13a420187930f321e443eb949d0c1a005423a8fd7005207d4291401580061c32009c00f02ea3c8a000cfd11f9a00547e98001001e3c8c0ad8d0d08a2002471c803f002603dc7e580810dbe1bac01e933d1de61c6c020403d9f9a00547e98001001e3c8c0ad8d0d08a2002471c803f01ee020436f86eb00263f2c0a6803d008312846e8403d801e3c8c00081c9001238e438d81991de500560078f2302be00067e6800f1e463a7c00a800109f205d47e94001802a3a7c0018fcf1f9a0004468800f1e4605d47e884491fa500961be8d1c8003002471c810f00063f3c1ef84af00021e7c3d187af219e12340a38539078651f41958fd51de63f2404d8807230a235a00acd0d0a62002471c803f00063f3c7e684af1fa203dc498401380063f3ca3d80f7126d003e0248dd1001e004c03481da80270a347e8855101f6000c7e784b10372025c8e580491ba200947e5800f007a3a7c0208013114a3f6416182c91f821c9c7d940139fa23f3400a85310892004a00ac0031f9e0f7c8be91691fa203ec0048e390ea200549ed8d0c80830a347e8855101f6000c7e787bd217500f60048e39021e00947e5828d1fa2154407d80031f9e12c40dc84d10f7a1efc8ac872d0286241c29c81e906563f4c7e683b707223c2c41c8fc8804b003c0248dd1051a3f442a880031f9e009c0ed400f851a3f442a880fb00063f3c25880091c7210fc0078fcd004a3f2c02683d9004e133468687bd08e61e5c3b98fd2804b003c7e680491ba20a347e885510049003e21f80491ba20a347e8855101f6000c7e783df00823f2c01e8fd309ea1d448b4800e8083000c7e783df051a3f442a880fb0962009c2668d0d0f7a00548b48750807b10fc0248dd1051a3f442a880fb08f211dc14c800f8f7a003a00ac03d0519004e0b18fd2801b211436d87568007002471c80611e46000c00a8dd080073f440308f230a823f542a884ab001a3f3407d801300ca430c266847300063432006c0611e463f440068fcb00823bcc04981b3014e022c04a809f00020aec07381d91f920b3c16382c11fb23f0430e82ab01620a3a053c441095201bc9924041812a0104045cfd1001a3f2c22084a900c23c8c07d8fd50aa213343de800322d2022c68640959fa200347e584410952018479180fb001238e425e8fd5012a06e42a881e7099a06843dc8ef3110a2c5474f4095801a3f2c009872b22fa51ec686809507323f3204ac00d1f961cac8be947b1a1a))))) (q (q (q (ReplayFast.packedGroup 6 0x1d6a0a2c21718a2009c14d4121842e31440138bf102424c345e44121824205146244121842e3144013812117e1085e58b8217000e04bc624873507ea304436b8c30842f30444f088e50a2230c20a2c29d1821009e6088a5f004e31442f982a1162e23944f04027828a085c60890e92622009c1b58c49053a2f2210bd0f5028b31341518c49186210843458a5f054230440a29020827b0a8c624862d14be085c62685eb186204f460842a3989a297c21f8603226a50b45b58c3110f20b42150cc450a2630c214fc61d09450a7658b829d14be0a7c5f883fd05422dac8748c4d10c630c2150ca5f0be2086c44d83c90ed2313c3fc814f0cbe313214fc9e1186218240998c4503c2466214ecc1113c22c5c0998c51025e001c61786110d3a1aec1cf882c853714945f8422d914208b414d8f828487090c3894231963e2ce41184235846a0ca214ccb650102295a12ad05b0b5241120cdc19b0332007c12a428f8bca386204bc41f08462faa049c39d26660fcc5de40918126025c048892110e2242496e87e30e4a4bcc45d428da5be2e940c384891291031609780070c5a23140628217000e0c0c73286b7141d031609780070c5a0312144c3a31115083e1078b1e84fb21ac15842558c2624ac1c24243a37e0ae2119c03910823e8a118c323163d08a651b895d03c229920b4c16915e90856804902707723ce2101c55d0bca0a72100c2030402389c872420d841a27aa0a0c36b02810816109821b0fc229cc2828aa080bb105402e82b883db179413e41bf843608520b3c89125d105060a08b0f0282286435986090c0605041148755221e2bd45668b27084208e42bb8167150505063598603028229a43598603028208a4887824316ed050635781410d66180c304822903da177c3aa910f046621d40df8205043608c465887fb0ffa1f343b6861716a62d9c8108b5e84632a2c1188a9c840b095451541bf810a3df410281cb037e0ed212ac6810c122904184855d14b2299c3238a5e84671acc301860903da177c3aa910f0466189488787550d66177c0f682290c120504119823116f62d9c3118b5e8463086c1848239046200049da8255082108ce5208bfd04364b443fe876d0c2e2d4a0a0c6b304661824301814117f21d541444141845215741fa81ed0d66177c0a087550d6618241198a410513447c190427ba1164e0c84f4255887210ec01b825484531acc301875514d61d548878b790eaa3174114827b043607b430b876b0f9a1d54144932f184d0a263aa8c3c84f71d546324249987a2de46138bfb09b2143c56f42298eaa2ca20f6c2290d5e1d5413d8afd1166092435985df0cda18243018a1315e22c841fe90e70c461f2c59687f9113e29fc7be808505fe06fc0e581ed119d09ee3aa822904ef27dc0998c26849308a43aa8c050eaa08a4585813313a508ce95b898f07a508a611982290eaa443c1208a4e846708cc099822912be090e3aa910f048308e4000834f194e0f2a119c2290d662c3c58f8a1909b218243018af5164e0d1c12686d2846308e410d800119063e4a0a2c1450f9508a6887821d959a2d7c09989988433182c31e85468313062439c86991236142c20688a30522181423f856d07d906260c48629049108561098aa8841f46245cb420d8a662782105c75f0e66098c12e8e28841322c469d41fb88620bba0fac55d043907a6348860083cf001c34e41e58aba226c10d85e510b5078e09981db84360ca40a082410ed507663fa821b1ef100f634886a710f209e2013ca81004e00f20ebc1d9149e257c51c81d714310766301833d0a1628ac50c830906d61ab4527866d0b32084429f895e83af0784099932f0f9e1e3c392876d07820ef44bd86190651074e31b8372809f06dc02741cd847a1cba0e4c66d04f5046e08d8928837f0b8c44a41a588f608c20c9c29f05423d5a0c8c67b0a1105a65ff8bf713823c645f24115863a1bf2075cca5033102ae17f93f10866014446e4017869200f462e819302d22c7c00b836d0a8202ac60d80eb0d161a345b040eb972e03ac4218b39283609440d283ad022a06fc0e48a530bd6064208ac6b90d02156c33290d90b2e1c3c10883f50ee2461c08a83450ed6142c9948a52839306fc52985eb037906fe35c84d90bde1e9c1fa87630bba167a0d2cb9701d6288437785eb075a41a208ac337068a1c5c52940eb8d721a045a68a3b17d62fcc34683450ee21c3c26c8c1a815705a40c980ab0b3e165c113856d071620a4059c1b30c2502ae0b48b1f0326005c1b680ab07c223ec7de40ab82d22c7c0c9801706da0fd41c580172836094441480ab21b24c7498f855b0cea306c28581650a4a05e40b88177070215040598c5d022a28845a68b610bd6085410c87b70af20aac0754115861231845fb8c390d6a17ba059c0b30f9e1db47fe8b72815720a41fa838b0422089c0d983810c260c1c3388409183602ac98d80b38836311200bd41b04a2000400b81950d661ab4338866d21b2165c05981a50206045441481bb870206ce154865482070eb441c81af1eee040a0d2c46b10f102ce0d183ad105202cc31f9245022b000c62e401780964bb4108929103462e5c8c3876d106e1dac3e694910ad6005c1fa82910c3e306c93883ad1052069408a946f0d39069605b8bdf0b99068ea488946802f0c1c59c8287002e) (ReplayFast.packedGroup 6 0xe6a040c009002a00942fb8c830c060db400082110c0a31ac4ac80a101020c240a14025802a068c0128307001217dc6418603002a0db400082110c0a012c6358959014202060658081132e2d4410b8b5c819728fc4ae8217149902865658239142d009600485f71906180c00a836d0002165411386051eee251c025809b003a00949668b151d9600ac024c301214100ae90e81ef02f500967bb80cf01c606c425c921d003205447a08ce71e6e3cec79784b30086075200ec88d0056124c7b98542801300742fb8009111e0b4c0a586050c060054012804b06da31ac0248a3f01022d42024c0150bee180c012801d0296012c004888f05a60db4000809b005e167433a80190ada19cc302804907062c547408f3506662df204dc0cb045101260258c6b107206bc86685270f15009600a801d005e00242ce86750032052c2b6888d0cda19cc2fb888f05a6180c73986050bbe03c425180a100a202bc427804907164e9c31c850b030e009415882e501361a84416871f0f8e1b545dc88fd035a4edc4d6409b93fa026c0d587210e461f243c683bd177226d49db8bc6809300242ce801d1ce6052c2b6888d0bee223c16984a3015e181402886750c06236418d82ab02e219444488120801300740178e730296181430185f7002a163c2058413034a210400c80f705061c2c08e8ecb022e22e41c180090d62149c0c140098706012c1b692cd107231ac00484b9254e1d4c024825914dd03de00a801d005e39cc209840b108200640d286050c0603dc58a852702f903de00a801d005e39cc209840b108200640d286050c060e1c1c1823304fe03dc1b6885702f503de29393a6803321941a0801903de24d41d48382805f0c04a3f401d82ba05cc2da82b9256e057415b860502e600dc2fb84390c06057429385b502ca0ae400a864b05f20fd42b78033005e177c14a939b093604c42a0819d0d061a5c263832b102e1c2c0d893850a82246c17281dd244e0b5454780f7003a1e1c1dd879b0a7613ac17a827b008e096416588f31af100762a0891b148200745378a4f02d60d5c606890f28e905ce0ae941702ba0594a0a416b94de293c43784ee82cb126c9fe82b882bb18142fb84a10b3a0d44250888f0c0a014430185f705a6149c1aa8a410776246c2a0878682430d54520891b09e24ecc32840f7a0e2101c1dd40cb98d6065411c8b4903c2265a05dc0c3106e1e3c41a87ed105a1f1c3b2871f03ce04849be8313163e2ba456b8983116e146c043c0870835005617f8651002a50e440580bb268a02b45a288bf27e102ee00a91b301760a245e240bb85fe194400a94390c0a202c19e80d309860bdc04681a106ca088c0b44015a8720054974408594de147c2724015834224ec17f80150bee03dc386893b010a02ec17f80150bee03dc9cd936d05fe0edc14a83af06aa0cec065806d02ca43e415f91d3065a07444a0873d0a02172c14e408581760bfc00a85f701ee0b7449d80851efa07440e583b506f225240d784c30342088c2fa80d780a24fc205dc0150bee4e6c49d8a4116a602ec000823917f502ee49d8a4105fe00542fb80f7273624fc5f580bb23a605740bb81730342035c29040bb8c0617dc49d8a41002a4e6c17f80bb243e06840b582ad0d8d05ae1dd85410a4e246c3d940bb871624ec5a986030bbe00542b582870342167410880bb155e2bd207bc2dd21d6192200ac93b002a0bfc328936d05fe24eca1c82b50ca2005424f927509720d840cc918108661654301816b00a246cc1a580f705c623221b0c2ff127650e415a8651002a127c93a84b9230210cc2ca85910c0605ac028803502ce0d2c17183b5063e0e1c854934886970bfc1db808523a605dc0ae80cb12361582190cb7917ae08447fe87650f122e6c1c6874b077909e63018654844342c499a91a68123001c048414585ca0d14108827917722b8c5df8145168e08844d8427984f209245768b1e84f342d41728345069609e4635836d0a4e012c8d083210ad6187a13cd0b504220b941a2860310f209e4047881307ea05dc2838541088a154460d8b1f1e3a27921a5c34b049309dc124434b963e0d2c4bf42619bce374c1308c8886a7343c7f0883b1fb50a4e1b68292869f287c0eb8a20868f214c55f40c9836e0b04027872d01910d165a789bd15e22f845f987dd174d0cde0eb8a0c866b306c0eb8a42866342d4430859e865f3fa42648d1a864f25bc4728aa28627461c2db41e7818620b433d880f0d6e0482061c0070d42079c34286870d32062461e80c31235064662c80c5156902460c886570cc645ca006c09100190c0e0488c7e85cf024438e42d981220eaa0eac09103a90b3e0489256859302448a042c7812247fa162c09123950b0e04886ca857b02449c442bb81223d32153c09122ad0a8e04886be8193024406442a181221b1214ec09122a50a6e81a85951f210a6658f90ff172d0a4e14c8c6a842f04cc31b8326828b2ecc28c8bcc80233df400892e8826323bc9638292804f304458b812116d63114618850d1f7e04c409a829b012213640908b6b0d1e085c628802717e205140a08bc9053a31243038b1706121a0448e87630ed61f3445683f52522292462784bf0d9d0a6e0908b6b0d1e085c628802717e205140a08bc9053a31243038b1706123ff4108859b25da16641fa8a490ab6)) (q (ReplayFast.packedGroup 6 0x207a04dc0b30f5a028c5fc80cb175603c457a80f3062e270407b892501361e2207bc0f3016603c41438ea3079e032c0518ca51dbd03ce5208af5170e028c5fc855d19a21d8c5f5808117c903c657a8a4116a61a340658bab01462fe4059889b0ed21d8c401876f05b6404487e8631123e2e1a06ac7f9051e2902065caf502d2050428589c1004e2f94099858903a62e1c1b38b52816729040518bf9016629d43d68202816729040b480030f5a2fe42f281f51539028e0018168813b000c5fc409b873e2f92048c015034600aa045c6bb0d6a02445964089863a19e202ec6a50d760792020c8a1045a0a5c6ed403d8d121a145ac86611326244c5a740318a56017200fc9a10c56259200ec30b003a4414315895a803b0624193896912ce20944b640038a82007c0a0801d02be0cf4301933d000644341b586ad0cda436496a8597086224f413c916f013a10e4a1680010c1e005c12a824912fd007600f8603000644341b586ad0cda436496a8597127a0cf404e942d04f20cc40a0817b2562007200fc603226a09e400193fb0c06027477682790006180c04e834910860cc4a1691392686007c0458a41077624b200fc60304f2000c09b809d0692210c198913926864bb41b891bb070222640fb882915261114299813c803b00f41fd8b52802f08344ec40038006002433686ad0692150432a8331003e506c2b4873b0d56005c00a865505ca464c0bb81250039007e00185930ad619d43368fbd1b3e002432a82af0945000e0208015001216642cb8017052a464c1a480310862128424d865526d649d42a083ad1f7a073432a83490b32007c348894f1dda05141a08003102607dc7a340038d4e00f40fb8002803f166432a936b05ca3ef40e683490d561ab447c817705c243dc00e84b90336007c2b985bd03ed02063458904802f01048c98016808301042b5800e808300242cb8041001d00ae00a800f06da012c2a083ad181e1dec816401f84c2022c6df8989068a08e41a9400f8a82002400a800f0b32165c00f8081005610bc33886910d2a02241f0843521ee039432982a9076502261b6800100963ddc2eb864302a2022453788b504be17d480590090d46112c5fa40898ef6416a015c00f0012166401581fb001203ec0598598805700540158009001e03ec2cc8839203607ec04493430ca5022606a8841020500ae00f8009001e165c2cc8317011200ac1f283e714c60d341a185270b720d6a015c3a9062e219c00480fb0b3200544c6809b070e049c08f81190d6200ac1808ddd0b820ad204dc00903661662044c3170012003c0dd859881030024a0d808104a20c5c45c4081801203ec2cb941b01024d64a2483810c260f8405140818012166402985972836219c18b8695219221649bb812702460e0c8a493110301007e148800f801219d40078381036621fc33a800f070209fc2b4856d0cda19cc0048015011202e404d801f23261ab435581b302f205dc2cf84a105720494172801d83ae0d3c00e8081066a1f744a940a184922ca204dc01501e2012a00fc0151eee0024a0d801f18d610e432283630ef60db41498ec317fd02262b68569087219d4007838104fe0e0c7bb866d0ce60024a0d80150172026c427864502320d8c02580a10d5a1aac0d981790b3e306c1fa808918b902866358bf514ca30dc1688b708137002400fc01f02ad02262858b1f011204cc2e6830916a60d3c2f5867e811326ec4aa89cf05a22642040c1d71469003e00a8081107219d47bb800901121934007887e811302040048015107244d429380090c9a19b42b4867301ca02e4071801501a607bc0048839226a19d432a83310112119c46c8a410776246c0d98786801f130c07285690ada19b49c585930906003c04ac1790e7d02062b480091dd9007619b8b1e803339b47b08df525963b42004c0190012165400e804985520ab4012c29f0ca1007600c80090b22188493a864b1cd1006604080150012084401280bb004a0204061882d0eca00242ca82110c0a180c2fb80150af60c5c00e80490312487400c85270a8202541ab832902560c5c9c78089274e27e204acd752132420c7b080f307b23dfc22c909a810300940048595044a181430185f7002a020418b88b9003a246c29380490a821dec90e80191ec235d47fa822904ba409417c8087a336128a040c603165e180c5cf8603002a2f6c3018c630c06002410891870ed61fb4302808112361dec2ab40818c060252012c603002a002410885f719060db400080250102012c635809b0142021c5a48b3b0616303c3b3408784720c2451b941d1461020601280150012084430285f70bbe020404380cb01ee2c7c5648b1315a218cc4bf40f7802a17dc190800881972d1c5c08ae3174e2f34344851f09c1021e0408009002a00942fb8c830c060db400082110c0a177c2bd82950d0a1a744168765010e032c1a38a068197032c1914087802a181400480250102180c10885df0d0a1a744168765046203dc41b878f106a1fb43bc871f0bee320c1b6800100da045c473876504621f1c38f867b101e021c4c28b3511ca2af2043d187158225cc0438ac4822f2abc11c8a0f129628140f082d7223503de28d851f177229045a585d51705032e342860d0cc60c2459c891106162ccc11b8b31130a096c28f81e10c5e315c97a8783038a) (q (ReplayFast.packedGroup 6 0x4cc0c5890d1771019e28b803d0426030c416876506460c34187865d0cce0ca441b878f106a1fb441988030e8a1f1c003801f136e09dc43689cd13d60bac5f491a7026a234c03393d904e20b2c0ef83f70592111c9fc85ac80bf208c015404b803a15ac14886990b9e092a014c963026621ea00fc049003a15c473e85f71db603ec05891ba803b0074025805f002a00aa00ec04b00be030c4168765007a023c00e93d50426022c00a80c3105a03cc04d801f26663d0c1ce80f6803b023c02f804b002a030c416876500521a6433d80f30136173c19386b50132007c4079187042239f4553942f00390266411804a803f19ec00f880e811f012c02f8015018620b433d8b2d1c5e25e4541404b80be023c04c80a70096002458f80c3106e1e3c4c1810315d1026604c80bb172e269478c8b8e8177017c01e808f013202ec004804b018620dc3c7882d0eca00a48c3821110fe026c062942f03162ee4081c1e11825031602f803d011e026405d80090096030c4168765230e08442cc855b1cfa46244158277139a02044ec40bb8096030c416876501e6026c00f93d512e220b43b2942f154d007e014801f12262a343158b8a8133023c02f8099001e012c061882d0f8e03cc04d80270a3a4edc05d89710c5627ea05dc133014f087c596409980be003c047804b018620dc3c7803d1772306c04c81e1234e2a9a04cc9670c562722047c1e70095017e014801713e6308c0c480a68093005c2a5403d9432299c4af8f19149d00ae079802a802f19ec0978007018620b43e38017013600f428b8027126601243148c2a8093236c99b880e807b0314097813d007a030c41680070422522c1fa80270092005c04d80c5025e15ec09e803d194a030c416800704223984a4583f501321d948c38b970a3e0bbc1fe83ff07f2183441a87ed0fb61a6476d821911820c8c334830f061a023c07080cf2716487419784d500da040c2aa82a10a6a1ec4246805f0a5d023e76d82ef11824ec404786fd056a0a1405680cc811f026c85a808e81330c5c1438e27261d022621c90c3258100f60448017025e031405d83010132006e433801b050e056c01e84971182125431f84c68133005c04d851705ca04f409780c3106e1e3c41687c70eca15ec01381e712662ee460d83c1013207848c381228177005c04d85170112031442a812f03ce02ec04cc12f018620b43e3813d043616149e24089802e03142bd869905fe4fc424f857d0ca9005e00b80c5021602b404c812f0af6049409f812d01760a1c04486fc827f02b404c82ab05fe02ec0ad8495252504960928026825b19441e880cc824b04f410d8125149d005e09f8143025e030c41687f5000e4b4409780c3106a1fb441687c70312005c2f689fb2856318200bc13d025e030c41687c70eca001c00b812d185504fe09e812f018620b4417867b04360f3409f86291021050e09e812f018620b43b28833000e03144058659173a04fc10d8312827f292c1cf895a82170314097813f23660bfc328810b06ca0f4406686c0827f04f409780c3105a1f6c3b287f5000e031401386b7027e4b44a4583f5094612240a1839f002e4aba0a1c3230cd20c1c297818706264c3c615413f827a04bc06188370f1e0314108821b05720b9409289511772475c60d41258d6e04bc061813d105a15ec1cf8124827b04bc09e80c5004e2c7c061882d0fb62c3c1468130827b04bc596862903cd04de06682668263260c56b9453161d04b649188a8818b04bc2bd80c5004d049e0e5881d11c50316061882d0f8e03140c8897115062a9c09985fe824b498c4c1412381362e5c4cd93051339048614c88ff163d047e287809a823b04744028f56823b0a944bd87210e4643c43c6832903260f0208cc01518d22cbc31486b502321fe499041199dfa1834636833f25a103665418a19159a2ba423e8b28817b40e481985291e0502161aa8481013501ce597830b173d00f6433861b050e056c40387a48057036434c809b0a2e00f4014802b00e62cb47178e650c560212039c0290a2e1a84416876500e600a432d8e65017a26541888326817b18ac4b840739e1e01ca042c69900562a0a039c82d0cf602140398b02810b2d6c0968a8480e720b43b28072807b026c06c85170d3215ac01e8015001202442cb85c306da0eb408c861f205e2384823403d81b204742fb811f017a20f43a786990422026c28b85df007a1a6c4198745105a1d942c68123010a04840928b29159a08e41c9826c824b3ff478c899882472c7c7fe818b1321047e04d80d90a2e04742fb85df007a1a6c41687c70eca0fd4013841b278a2a9c08f812196063ff45af411f84262c0a08ec0d90b86036404d851724e24bb4108929107ea1a7c013882d0f8e106c2d740d9825e14f406c4119813604642f385eb14dd04662ef92ed0422026c63580070be6289470d8a12822f088c04d410987fa026a081c12f10a2030a07bcb15110e3cb2079c60510fe0a44451840d086215ac09f831481e316ac6f1408980660a2c18e8e27011103660978b2681ab115404d40cb8b76182a059c10903dd028e0b7817500a2183a04dc16901460da404d8bfb262205a2051cb53014605a43d68af50612000c0a78bf917fa18a44e080d917c9028e04d8bfa813b1684120409b82d2027457a868101362ff43d6862901aa) (ReplayFast.packedGroup 6 0x4242003c0c50012029c06f891b000e04c405b8066800f029c26c8007028a08d428280c304260252003c007005b13b4772820e801f1aec097808b00ce2f0c099811c801315ac00480df0162165c00788790b32246c293815d07ea084405380530196424c0ab80710059014e04a8125016e014a04cd18701320ca205bc0b7004d02f605e80eb12c1044e0898cef023233aa08dc13712c204048228f050a5240fa073c11b01ce048469d411b825a3502066c14b1c9500e605982468023003c0b28039007a18a409f867d0022061c04780f9019205140d44011801e059401c803d0c5200440538383060e19f409f86bd0eda05141924039802241b4143861b25d60e1433b8671063e046c09c8039038e073c24b83ef223100e65ec906d0072033208dc0110c364bac08d813880730a1c1c0831f070a033c0cc400f8072004430d800e82d34acc0634145828a03120adcca91cd6039c72e414d80e634da05dd0351a7604348204099813204cc05d401f907a007a09bc1372095052e650810d1c9905160538133011d04f615186e8826f413c2948f06805704dc01580cb144504de51280b316e904b608090508253032429980f28137107404d41278832026a091c44101350486225809a8233112404d410d888e026a080c44d013503b6228809a81d7116404d407b80f6026a03ec07d0135039e229809a81b7117404d40d7889e026a065c5eb013502ce2f8809a815f117c04d40ad8886026a048c45b013501ce231809a80e3108404d40638a26026a02dc0ed1365012634690fc8073000c048403184ae521a017c06b01b500b60968131061604b4033891b00e100564cf897f1362005492f40259e721aa47aa401988e649da008c0110032003c4348ca505de08044468039015e1fda00cc011007a003c0b2862900163dec01386b7004a0e2c15882e5179e03e2008c019004a002c06f8869002200bc09c83a9026e056a008c01901be21a401284970022002c01686770ce219d418b831f0236188437f934707de0b8c4ef402d81be231c075838680330094008800b052a00b40b28009001e10c493a92ed2922068c3359291131a0cac364814d1282127448d8527028a0062016c09b004e00941c5800b005a00f476d815d0bc6157402d8049003608442c587fb0f9a4c14018941e803700bc00d81388093002c60d8bb90092042c0f083bd0f120764029405b87fa0312016c38b0c1a00b2018c007163d0096143803d001e05943148273004a177c094864c804b002c143800f164a059401282e5007a1ad41c58103179e091c091402d804e002c01e86b5001e05945928629102243c43e4802d163e306c00383fd188500b65928165260a2ee477f8048804b0a1c01e8273001e059459286290abe42e43f340118396004400580b2802b1de43b2918707e249a2008c0110396002c43283b08023072c005885f10ca07bc1a08101024e0ad437b821104e600f400781650abe18a459286b50f6a1ddc3f3400b8016005c17f8015005a0094008402d80160bfc00a80310046128417e40258016149a00bc015002e035a008c6510caa032c042400b823200f4056806303d64ba408c803d00b6187431880ad0502018c07191b3002200b40ae828917820094951871107160a1c9f881b104e600540b2855d0cfa0bfc32a81210bbe002c0bc8171023200f402d8287071600540b280ad00c6038c8d9802d02ba0a245e080250aba0bfc0a581030416039c02e81bd0219002e2ef800b0942050c09e8085082e009c06284db00e61cc209ec43f08ea051409e80f3018a14343a08ff52132424484d82bf095e0b9a031d1b30a29009617f8119007a016c156816900c600920b4c05b055a005417e405b823200f48d982ff002a0ad4158805b093e329412240ad85fe194408c803d002a4d14056829f081e0bf208ec1e10239001e0038c188243001c0904165800e31a208cc007023101ce003807281cf001c0734075800e01d20aec00718d5055e003884c8297001c4974145800e1dea0a1c0070df104fe00392c4827b001c4a14135800e2d92098c007172104be0038c36825b001c5864125800e2572091c00715cd04360038ad48217001c5804103800e29ba07dc007157503e60038bda81ef001c5cf40f3800e30fa064c00718c5031e0038b7c818b001c61640c3800e2a4205dc0071719029e0038b2e8133001c4d14095800e28c2047c00713f9022e0038aaa80cf001c4eb4053800e2932024c007139500f60038c6c8057178c04d401f8816031a00ec0530129001e00e80490ad60a440248007001201240038015007a026c2f9801d0092007c760882d0f8e4a441fa802b183600f404d85f3003a012400f8ec1106e1e3c41a87ed105a1f1c28b9491000e055c086856b2522187c1fa86990056301c2938bb92126415c0fc836d18ea07844c0910128563b4c2ac82ed05d2071425589a7054d012e07c80c8802f014485a8242800f005c003804b164d00ae4698026800f012c541804b163e00ac00f80071d8220dc3c7803d00ce208c4c184cb15d1019e003804b003e3b0441687db163e04c401340078096007c01e8017000e17a40158b208097012c00b853c80bf27440998c028097012c01e82130056030c41687650626012c015805f01e6009c04d803d0426030c416876506461974194800700ce)))) (q (q (ReplayFast.packedGroup 6 0x177c0018e5d02b6035c02f40659cae02bc0488ca900bf05e4733405580322712026c01912a1011e00c898a808700644ba4003800e48cc001804d2081000e00b8007218601540328001008e000c07280d3094a130490e904f1a7644d42d390350086017c0ea80872015017e02f81c3037201e202ac01700ca0004036804700060394069921d1a76013482090c30986412c82982cd107240a403f802919ca01f403d900b25b2466c18286e912063792026c0470006034c90e8d3b0422105c073810d01760a6c5304003800e000c032800100da011c02f8a6105de08ac81a8435052a410408b83d702c605bc028817500aa3adc7278de51e7a08bc087804d1a4207c409e407f80be07040db80799d6e057c79e4065800e011c98881fe808f001c0018f9101523e4402f8295008e402c0328de501de0acc03c8d3b02c605bc0ba8eb71c9e3cf496580a506561bc4a24875d00020afc918407984c61692032c29500a2001c69d81490dca1d7413180fd262220241789001057e4e6c0004047808e3794028800726221284013849f022e150421d8439026e038c4954047800e0a547c8805f008e4c4418082f900ca058c0b7817510c2023475b8e4f1e7a40d40108023021e348412784390dd2000482083d70579019669d85a50412000412780370d9a014a02fc00721ea4134032807900be34ea03cc00700ca1acc008843901a63832032d04d208203b469d8051000e005c82680d720a203b469d80ad206a4adc80580ef00061abc2ec90b3131e1a4c06880cf01a63cf49a382530a92054c814904f1d6e159c16084b509ee0aea02fc0db223e40d201fc275000d00a6527895f002e00a45338a191472078452c850d220641ea014ca590052299a016c0070006316401680b314cd00b60038b1f0006316460d810914ce078c4f54019800e005c5dc8c1b03c200645af8b03061200b45278221154e000c611889b043602cc3b28767260e1e241c5889d18560f04975828705ca0452016c017000e2c0c00c8b5f1772306c0f08525149e005c0038bb9005a1e2440083c105ca000c30490f51846309c493864e805b001c3b2889b0006308a00cca4f1836005c0038c0b0032018c5dc81e10d260da400190e9005250ac3f487eb0fe21d943e9878f077a0e2c0168317196a4e6c1c0402d80c6308c581821b19a20c8c5c4807124a500a62998026803301e40034017800e0dac00b8a59002e293c0038019002e4c340148003007d00a6014801701161f3c3b6944f12bd00660038029002e022c0a0850b013e0062014c007002e0504285802900be027c60d8a2109b20d9c016405f8052005c515800700be005c1b3808b00ca257ca178a3280cb005c527405f800e005c986876b0f9a0024527803f800e022c0a0850b013900a60038017261a022c0a0850b12a6290c50f8367145e020c084800914a900668de8c1a802f001c0018007261a019c045803f002e3daca1c80290162032c0158c3d13da30743c08c52802f001c01f930d00ce022c0a0850b002e02ac014801907ea447c2ec8f8f127a38b402f807113da3c7460e4019800e005c033930d02823e3403f817502de3e44716812300ca3e3c00c877e8053001c04582130b8e06fc4b180291f7e08141b38a8880ff030c7c640298052022a00bc007261a08ac6528a6105de005c49481670bc2033201fc007261a019c04583b70166086c05880b7018a08ac6528a61002e0bfc4948e4b1a6a16cc803803f00fe0002062c0070116086c98680b3016202dc03381411f1a447c7c78f91020233f40ba886107a502de003930d02820fd408480b7018605d40b7805102c63c5c7168dc909f63a4a061ccfd01d63e42055c067015502de003930d04560bbc00b8167022d02c6a1c822b1f2d029e08481da80cb022c0328c1a80bf017c045409f84ca022a04ec8ad20f604244ab40998b1e23e204ac1091dd1024e1158f8d1e6e40d41799038811f0024593408b800e022c0018b268117001c58f836b01162c0c08480270a82023c9329038811f001c58181410a16022c084802708361f143ec87cb0ff2150458f836b262215ec530849b0942447c9f889190a6614b40c3811b1f2a028c43d408ba61a001a044cca10202393203ac18f1659019e988800680c340f482981232091014e21c8116807b15fc78a401f84a60944070803302a5004600385fd0875003e87a80068017182400340098006001e0a28009001e0d940798007004e1adc00f40078012002c003810b00222c7a00fc00702d10046997850d0f9e09a43b68663014e03ec8828102801f002400580110456029c00882111ef6001c00780090016004496a8ed90206007c04980c7013a05742fb809f115e195432688c70309007e0048823018e02740ae863d28e201842e14011814e040c004800b0022084c07d401198ee001c0a28944801f050c35e876d0131002607c80070012031406480a701f605140078945023a084c092400f8cc603cc081808f0a1a2222003c00702ca18b407d800b0013004407b80f3018a023c05381330a0a0322003c0c50192001c05380f3011e04cc28280f6800f001c01e862b0012002c07d4009800e00f4315801101f5001e06f852712360024003801f0112009c029800f1106170a007c0a7123605740ab807100ea003c099882303a604d2029c1290a82) (ReplayFast.packedGroup 6 0x2c0c08480b300fe161c2c58b2d0422006c0038ad70c6a004c010c2e52171000e00f80171652157400e8b03021202cc03f8001159a000c2c3858b165a0844131801b0c6a2b5a001c017165200740008acd003e2c0c08488bd016615ec03f87f30ede1e1480882db15ae18c40018074803f005c00080d8803b002c00b8b1f0002025ca168b03159a2c3c59482390a1a17947fb4017811602bc05980e5165a063c0848042802b30f413b8fbe802717942ae81bc802302cc053400d80322722002c0bf1ff9000e5ec92ef050e000c06686730cea19b40a8827c800721545ec92ef050e037c33a88c680030274033800d000a025c00080170022000c009801e80071504002801102b2025c00180010112045c0af84a1001a001404b8017000603cc00a81011a7e1df4a408c86802b41146f185512901004600280970002004408b843b087216e4064817a8023003400280970002005c0088091002a02640bd4015801a0054010801d06b203840614021863219dc04880b9276647b200ac00d01220d7c1ae82df018900460068005012e00040488317031a0d7c1ae811701ee4faa000c005001a02440b181c900020c5c06e80ab06be4e6c85483868003003400281630392025c0288091000202ec1ae933f27360c6405a93b301a21c0404680230c42081a000c011000a025c05480b701da10ec002809700a200340b181c90e020234010800901224fac1af80010076008c1c581750946036c0cb80a305f61264a0780150c96187415c8041012625ac0848966802b000c036865100c20b9403e82cd052a005447980f0803f000c0068091031a0c5c93b90c3004e067c05e401d801a024400e800480230024008401d82be00c2008c00d000a0bbc04893b1003a025c5308052801b001404b8067001a001400f816302b2004401480330112000a008c439087600d40718152801b0024033802d005e00a40068011005700644e64011800a142c0158309006e3efc04a8010806f30f406580a7187500ae58f8b29161e2c9c11c868d00e24cbc12685b0801b00ac006402f805a019c095802f005200ce000821d04720282017c25304a2034406380211dd500b604b800480232db48de8c32801b011c0148acd014e2dda002c03f000a000c04f800f001a035408c8033020e218404685652061003601f800d00a20014007809f00f2000c0778091023200448598013131e034486b80b1208a012c10a8253005e12ac2a681b900020b2c04382c48023046406a809f206200b4008400d801e027c0198002800b003c004803f013e01e40488037201a194449f823d0006410c254803300de048c81b90b300ae263c00280b1045e3cfc81585d3001900de04f803f000600cc0838861011a40dc011812311ed00ce01b8033002605348214037806e03540398d34806f40dc0758d3c805b046481884c12072153401640338232040469e403186be0d6418b80c4805f409c08c902a800f160c03f400583e200dc06880d301d203e4042810701fe00240078655086e013c0588253006605b40b083bf015a00140038031005d00ce07c8033019e013c0a9804502fd013e048809d00f1012e79f81191e7101160198021027500c606a81190aa606dc019802100c62c7c60d813b0062012c02280771ca9012e60d81b7006201147228e3d07720ccc0324045836e016c099947d1bbe467c02740319b4208ec6fe402f805e38046d28ec701fa3ac2017c06b005e3f147208dd701f63fb2017c333005e37b43b08e5e805f0ccc16581b7024612a408182d9058e0c0c03d912f00e2334c0188e48800f00bc0038f331c423a1c79484a9058207040878333058500be06a811900c63d2c7988e831e4a030403d82571e35001604280ff01f203a40f8800500963d747428f271b863d4c031874d021e0b2c02282a7024e00ba025c08501fe041c0258dd51be237846d183330772020c8db80648097001401080f9034e0164031908b0c4e026c037804a80c7047c0318c1a80b3021408381b700b208ec7668eaf236e0ee40414103a0fa396483b90191e9e37a407ec06f01f712a40d3804a815b02b4832906b02464182056c0fb20c602b482f40fb81aa046482e4085801e034c01b8437010903ce2ef80f300e6040400340f9806e034c21a8105010b021407bc0090d9902662dc809909c5009604580ae800f009400340f38226001a00bd135000d005600b80148037005c00d40d9802e0362076c0170ee9039e0f4800681cb053c00340df802e4d0a06dcf6d000d02d605a800681af005c2e840cd802e20e2064c0170681031e00b8864818b005c9a940c3802e172205dc873000d02de00b92548163005c9a340afa20e001a055ca63000d02a600b9108814b43cc003409f8d66001a04ec369000d025e292800681231a4c003408b8d22001a043c01711d1020e00b8bb880ff005c574407d802e0c1203cc6af000d019600b8b4280bf051c003403d8b0200f2002c0070006017c735815500f239740768ca900ca05846ff898f1c3e06d4028800506d24adc723806f00ee38fc15f807b1c62095c0f98097072d01ee2ca8a6080ef001c85980d100ae01dc12985f90d9901e6032911f000e017c2fe8e6a80cb001c001805f1cd605543548e5701b602b46548e5d00a243d499184a280bf000c03285df00be0f8487b864c80bf)) (q (ReplayFast.packedGroup 3 0x27ea002c009000e00144f9400780060014004800116ee316400c800902663efc61d4005805600040018007026600144cc4007800600a4002821b03da086c35d862d0c52004419487630ed61db43e6800700022d9a003c00b0aba1364040823f09da0c1c28580a5012219b45bd8a8b167a21f406b4005800600a42ae85e50436001402e84d909ba137c11c821b0bca1a34184855d0802139c30b93b51cc21d8c03487430ee220041358049236a0ce416782db0b6203d48ac81c103fa12dc43b40038052023c0008003003a005c59480b3159a08e400387f30ffa1e143a382db004209ba003cacd003e005c594855d003a) (q (ReplayFast.packedGroup 2 0x4cc002800d16ee513c3b587cd09da136461d400d8a16003c6324007800e001400080a0800f03940018007001a4cdc31480390099001e007850b01ca000c08480070022004c4ad8133007a0442009c109001e142c00186b50c52044446f915a8023063c001895b0b9a0c240008a26800f042405981e30f52) (ReplayFast.packedGroup 1 0x38025000a317400380050006000404b80e716f1000e003800b00be001401580150005001e004800713e6000400380550006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34590 : (runProg 6 (evenMask 217) (s34590,get4 s34590 0) p34590).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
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
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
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
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4117 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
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
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h63 h64 h76 h84 h90 h102 h104 h107 h110 h120 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u38 := (R u102 Z1924 102)
  have u46 := (R u110 Z2348 110)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
  have u94 := (R u126 (R u110 Z3209 110) 126)
  have u109 := (R u126 (R u110 (R u102 Z2382 102) 110) 126)
  have u112 := (R u126 (R u110 (R u102 Z2388 102) 110) 126)
  have u106 := (R u126 (R u110 (R u102 Z2391 102) 110) 126)
  have u78 := (R u126 (R u110 (R u102 Z2394 102) 110) 126)
  have good : Claims4 f s34590 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3786,(R (R Z7647 u28 28) u104 104),(R u1 Z3 1)⟩,⟨(R u65 Z843 65),(R Z5067 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1732,(R (R (R Z5754 u106 106) u107 107) u112 112),Z1732,Z1732⟩,⟨Z2700,Z7049,Z2700,Z2700⟩⟩,⟨⟨(R Z163 u12 12),(R (R Z4154 u84 84) u107 107),(R Z7810 u104 104),(R Z163 u12 12)⟩,⟨Z1053,(R Z5206 u90 90),Z1053,Z1053⟩,⟨(R Z1866 u104 104),Z6715,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7192 u28 28),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4554 u106 106) u107 107),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u120 Z1224 120),(R (R Z5380 u90 90) u106 106),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2208,(R Z6801 u104 104),Z2208,Z2208⟩,⟨Z3412,Z7341,Z3412,Z3412⟩⟩,⟨⟨(R u76 Z596 76),(R (R Z4950 u78 78) u90 90),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R (R Z1495 u94 94) u125 125),Z5516,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2573,Z6886,Z2573,Z2573⟩,⟨Z3611,Z7511,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3835,Z7716,(R u65 Z22 65)⟩,⟨Z887,(R (R Z5095 u84 84) u112 112),Z887,Z887⟩,⟨Z1773,(R Z5777 u106 106),Z1773,Z1773⟩,⟨(R (R Z2767 u118 118) u125 125),Z7078,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨Z247,(R Z4216 u106 106),(R Z7846 u104 104),Z247⟩,⟨Z1089,(R Z5271 u106 106),Z1089,Z1089⟩,⟨(R u110 (R u102 Z1968 102) 110),(R Z6738 u28 28),(R u110 (R u102 Z1968 102) 110),(R u110 (R u102 Z1968 102) 110)⟩,⟨(R (R Z3097 u28 28) u64 64),Z7218,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4647 u63 63) u109 109) u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1296,(R Z5403 u90 90),Z1296,Z1296⟩,⟨(R Z2267 u12 12),Z6821,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3454,Z7411,Z3454,Z3454⟩⟩,⟨⟨Z653,(R Z4975 u78 78),Z653,Z653⟩,⟨Z1582,(R Z5588 u106 106),Z1582,Z1582⟩,⟨Z2613,Z6910,Z2613,Z2613⟩,⟨Z3645,Z7543,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3875,(R (R Z7749 u28 28) u104 104),(R u1 Z38 1)⟩,⟨Z940,(R (R (R Z5137 u63 63) u84 84) u127 127),Z940,Z940⟩,⟨Z1819,(R (R Z5817 u109 109) u112 112),Z1819,Z1819⟩,⟨(R u120 Z2855 120),Z7103,(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨(R u7 Z312 7),Z4322,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u7 Z1137 7),(R (R Z5317 u90 90) u106 106),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2021 71),Z6755,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3318,Z7265,Z3318,Z3318⟩⟩,⟨⟨Z512,(R (R Z4718 u63 63) u127 127),Z512,Z512⟩,⟨Z1373,(R Z5433 u106 106),Z1373,Z1373⟩,⟨(R (R (R (R Z2448 u107 107) u109 109) u112 112) u127 127),(R Z6846 u28 28),(R (R (R (R Z2448 u107 107) u109 109) u112 112) u127 127),(R (R (R (R Z2448 u107 107) u109 109) u112 112) u127 127)⟩,⟨Z3506,(R Z7452 u28 28),Z3506,Z3506⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5001 u63 63) u78 78) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5623 u107 107),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2648,Z6939,Z2648,Z2648⟩,⟨Z3694,(R Z7578 u28 28),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4064 u78 78),Z7772,(R u65 Z70 65)⟩,⟨Z980,(R (R Z5172 u84 84) u112 112),Z980,Z980⟩,⟨Z1835,(R (R (R Z5849 u63 63) u112 112) u127 127),Z1835,Z1835⟩,⟨(R u57 Z2943 57),Z7155,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4420 u63 63) u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1174 71),(R Z5346 u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2095 57),Z6779,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3353,(R Z7302 u104 104),Z3353,Z3353⟩⟩,⟨⟨(R u76 Z580 76),(R (R Z4921 u78 78) u90 90),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1392,(R (R Z5474 u107 107) u112 112),Z1392,Z1392⟩,⟨(R u57 Z2518 57),Z6865,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3559,Z7483,Z3559,Z3559⟩⟩,⟨⟨Z774,(R (R (R (R Z5035 u63 63) u78 78) u109 109) u127 127),Z774,Z774⟩,⟨(R u65 Z1689 65),(R Z5667 u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2668,(R Z6987 u104 104),Z2668,Z2668⟩,⟨Z3739,Z7603,Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3799,(R Z7690 u28 28),(R u1 Z7 1)⟩,⟨(R u65 Z851 65),(R (R Z5076 u84 84) u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1741,(R (R Z5759 u106 106) u107 107),Z1741,Z1741⟩,⟨(R u120 Z2709 120),(R Z7058 u28 28),(R u120 Z2709 120),(R u120 Z2709 120)⟩⟩,⟨⟨(R u76 Z182 76),(R Z4168 u84 84),Z7820,(R u76 Z182 76)⟩,⟨Z1060,Z5216,Z1060,Z1060⟩,⟨Z1871,Z6722,Z1871,Z1871⟩,⟨(R u57 Z3022 57),Z7199,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z368 71),(R (R (R Z4587 u63 63) u106 106) u127 127),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u57 Z1239 57),(R (R Z5384 u90 90) u107 107),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2213,Z6806,Z2213,Z2213⟩,⟨Z3425,(R Z7359 u28 28),Z3425,Z3425⟩⟩,⟨⟨Z606,(R Z4954 u78 78),Z606,Z606⟩,⟨(R Z1499 u125 125),(R Z5546 u106 106),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2582,Z6890,Z2582,Z2582⟩,⟨Z3615,Z7518,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3854,(R (R Z7736 u28 28) u104 104),(R u65 Z26 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5100 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1789,(R Z5784 u106 106),Z1789,Z1789⟩,⟨(R u62 Z2777 62),Z7082,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R Z270 u38 38),(R Z4255 u90 90),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1103,(R Z5279 u107 107),Z1103,Z1103⟩,⟨(R u7 Z1984 7),(R Z6743 u104 104),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3117,Z7224,Z3117,Z3117⟩⟩,⟨⟨Z436,(R Z4666 u112 112),Z436,Z436⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R (R Z5411 u63 63) u90 90) u127 127),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2310,(R Z6829 u28 28),Z2310,Z2310⟩,⟨Z3470,Z7419,Z3470,Z3470⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z4981 u78 78) u106 106),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1591,Z5596,Z1591,Z1591⟩,⟨Z2623,Z6918,Z2623,Z2623⟩,⟨Z3656,(R Z7557 u104 104),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3879,(R Z7753 u28 28),(R u1 Z42 1)⟩,⟨Z958,(R (R Z5152 u84 84) u106 106),Z958,Z958⟩,⟨Z1823,(R (R (R Z5827 u63 63) u109 109) u127 127),Z1823,Z1823⟩,⟨(R Z2877 u127 127),Z7124,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4342 u112 112),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1145 7),(R Z5322 u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2035,(R Z6759 u104 104),Z2035,Z2035⟩,⟨Z3323,Z7275,Z3323,Z3323⟩⟩,⟨⟨(R Z518 u12 12),(R (R Z4904 u78 78) u84 84),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1377,Z5441,Z1377,Z1377⟩,⟨(R (R (R Z2452 u107 107) u112 112) u127 127),Z6850,(R (R (R Z2452 u107 107) u112 112) u127 127),(R (R (R Z2452 u107 107) u112 112) u127 127)⟩,⟨Z3517,Z7458,Z3517,Z3517⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z5017 u78 78) u106 106),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1649,(R (R (R Z5631 u63 63) u109 109) u127 127),Z1649,Z1649⟩,⟨Z2655,(R Z6949 u28 28),Z2655,Z2655⟩,⟨Z3710,(R Z7588 u28 28),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4108 u78 78),Z7780,(R u7 (R u1 Z89 1) 7)⟩,⟨Z989,(R (R (R Z5182 u63 63) u84 84) u127 127),Z989,Z989⟩,⟨Z1842,(R (R Z5862 u63 63) u127 127),Z1842,Z1842⟩,⟨(R u57 Z2947 57),(R Z7164 u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z334,(R Z4441 u112 112),Z334,Z334⟩,⟨Z1187,(R (R (R Z5351 u63 63) u90 90) u127 127),Z1187,Z1187⟩,⟨Z2151,Z6785,Z2151,Z2151⟩,⟨Z3372,Z7309,Z3372,Z3372⟩⟩,⟨⟨(R u76 Z584 76),(R (R Z4928 u78 78) u107 107),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u76 Z1430 76),(R Z5486 u109 109),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u121 Z2535 121),(R Z6869 u104 104),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3568,(R Z7491 u28 28),Z3568,Z3568⟩⟩,⟨⟨(R Z783 u12 12),(R (R Z5040 u78 78) u112 112),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u65 Z1698 65),(R Z5678 u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2675,Z7012,Z2675,Z2675⟩,⟨Z3759,Z7610,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3817,(R Z7695 u28 28),(R u1 Z14 1)⟩,⟨Z864,(R (R (R Z5081 u84 84) u90 90) u112 112),Z864,Z864⟩,⟨Z1754,(R (R (R (R Z5767 u63 63) u106 106) u109 109) u127 127),Z1754,Z1754⟩,⟨Z2735,Z7068,Z2735,Z2735⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4182 u84 84),Z7827,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1073,Z5233,Z1073,Z1073⟩,⟨Z1897,Z6727,Z1897,Z1897⟩,⟨(R u121 Z3046 121),Z7204,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4614 u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1248 57),(R (R Z5391 u90 90) u109 109),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2245,Z6810,Z2245,Z2245⟩,⟨Z3441,Z7392,Z3441,Z3441⟩⟩,⟨⟨Z621,(R (R Z4959 u78 78) u112 112),Z621,Z621⟩,⟨Z1558,(R Z5557 u107 107),Z1558,Z1558⟩,⟨Z2590,Z6894,Z2590,Z2590⟩,⟨Z3620,(R (R Z7526 u28 28) u104 104),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3861,(R Z7741 u28 28),(R u65 Z30 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5113 u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1797,(R (R (R (R Z5795 u63 63) u107 107) u109 109) u127 127),Z1797,Z1797⟩,⟨Z2825,(R Z7090 u104 104),Z2825,Z2825⟩⟩,⟨⟨(R Z294 u78 78),(R Z4294 u90 90),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z5294 u112 112),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u7 Z1992 7),Z6747,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z3121 u122 122),Z7244,(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨Z450,Z4688,Z450,Z450⟩,⟨Z1355,Z5418,Z1355,Z1355⟩,⟨Z2401,Z6835,Z2401,Z2401⟩,⟨Z3477,Z7437,Z3477,Z3477⟩⟩,⟨⟨Z705,(R Z4986 u78 78),Z705,Z705⟩,⟨(R Z1603 u127 127),(R Z5611 u106 106),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2637,(R Z6922 u28 28),Z2637,Z2637⟩,⟨Z3665,Z7567,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3915,(R (R Z7761 u28 28) u104 104),(R u65 Z62 65)⟩,⟨(R Z967 u84 84),(R (R (R Z5157 u84 84) u107 107) u109 109),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1827,(R (R (R Z5837 u63 63) u109 109) u127 127),Z1827,Z1827⟩,⟨(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128),(R Z7133 u28 28),(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4366 u63 63) u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1158 71),(R Z5335 u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2054 u38 38) u56 56),Z6764,(R (R Z2054 u38 38) u56 56),(R (R Z2054 u38 38) u56 56)⟩,⟨Z3328,Z7287,Z3328,Z3328⟩⟩,⟨⟨Z531,(R (R (R Z4911 u78 78) u84 84) u106 106),Z531,Z531⟩,⟨Z1384,Z5452,Z1384,Z1384⟩,⟨Z2463,Z6854,Z2463,Z2463⟩,⟨Z3524,Z7465,Z3524,Z3524⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5023 u78 78) u107 107),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1657 u128 128),(R (R (R Z5637 u63 63) u112 112) u127 127),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2659,(R Z6961 u28 28),Z2659,Z2659⟩,⟨Z3716,(R (R Z7592 u28 28) u104 104),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z4119 u63 63) u78 78) u127 127),Z7791,(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z996 u28 28),(R Z5193 u90 90),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨Z1852,Z6003,Z1852,Z1852⟩,⟨(R u121 Z2957 121),Z7173,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4474 u106 106),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1205 u56 56),(R Z5358 u90 90),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R Z2161 u46 46),Z6789,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3378,Z7320,Z3378,Z3378⟩⟩,⟨⟨(R u76 Z588 76),(R (R (R Z4936 u63 63) u78 78) u127 127),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1461,(R Z5492 u112 112),Z1461,Z1461⟩,⟨(R u121 Z2544 121),(R Z6876 u104 104),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3574,Z7498,Z3574,Z3574⟩⟩,⟨⟨Z811,(R Z5045 u78 78),Z811,Z811⟩,⟨(R u65 Z1704 65),(R (R (R Z5686 u63 63) u109 109) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2682,(R Z7027 u104 104),Z2682,Z2682⟩,⟨Z3764,(R Z7623 u104 104),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3824,Z7708,(R u1 Z18 1)⟩,⟨Z878,(R (R (R (R Z5087 u63 63) u84 84) u90 90) u127 127),Z878,Z878⟩,⟨Z1766,(R (R Z5772 u106 106) u112 112),Z1766,Z1766⟩,⟨Z2757,Z7073,Z2757,Z2757⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z4188 u63 63) u84 84) u127 127),Z7837,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1079,(R Z5251 u112 112),Z1079,Z1079⟩,⟨(R Z1923 u109 109),Z6733,(R Z1923 u109 109),(R Z1923 u109 109)⟩,⟨Z3071,Z7213,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4622 u109 109) u112 112),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1276 121),(R (R Z5397 u90 90) u112 112),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2253,Z6815,Z2253,Z2253⟩,⟨Z3447,Z7403,Z3447,Z3447⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R (R (R Z4965 u63 63) u78 78) u127 127),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨(R Z1578 u63 63),(R (R Z5576 u63 63) u127 127),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R (R Z2608 u118 118) u122 122),Z6898,(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,⟨Z3637,(R Z7530 u28 28),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3866,(R Z7745 u28 28),(R u65 Z34 65)⟩,⟨Z926,(R (R (R Z5126 u63 63) u84 84) u127 127),Z926,Z926⟩,⟨(R Z1815 u107 107),(R (R (R (R Z5801 u63 63) u107 107) u112 112) u127 127),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R (R Z2850 u56 56) u63 63),(R Z7097 u28 28),(R (R Z2850 u56 56) u63 63),(R (R Z2850 u56 56) u63 63)⟩⟩,⟨⟨(R u7 Z306 7),(R (R (R Z4310 u63 63) u90 90) u127 127),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1128 u94 94) u118 118),(R (R Z5309 u63 63) u127 127),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u7 Z1997 7),Z6751,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7253 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z4706 u63 63) u127 127),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R Z1365 u28 28),(R Z5424 u112 112),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2406,(R Z6842 u28 28),Z2406,Z2406⟩,⟨Z3500,(R Z7446 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4992 u78 78) u106 106),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1614,(R (R (R Z5616 u63 63) u106 106) u127 127),Z1614,Z1614⟩,⟨Z2644,Z6933,Z2644,Z2644⟩,⟨Z3689,(R Z7573 u104 104),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3955,(R Z7765 u28 28),(R u65 Z66 65)⟩,⟨Z973,(R (R (R (R Z5164 u63 63) u84 84) u107 107) u127 127),Z973,Z973⟩,⟨Z1831,(R (R (R Z5842 u63 63) u112 112) u127 127),Z1831,Z1831⟩,⟨(R u57 Z2939 57),Z7148,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z326 71),Z4400,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1167 71),(R Z5340 u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2086 57),Z6771,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3339,Z7295,Z3339,Z3339⟩⟩,⟨⟨(R u76 Z576 76),(R (R Z4916 u78 78) u84 84),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1388,(R Z5468 u106 106),Z1388,Z1388⟩,⟨(R (R Z2480 u46 46) u64 64),Z6860,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3546,Z7472,Z3546,Z3546⟩⟩,⟨⟨(R u71 Z751 71),(R (R (R (R Z5028 u63 63) u78 78) u107 107) u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u1 Z1666 1),(R (R Z5649 u63 63) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2663,(R Z6972 u28 28),Z2663,Z2663⟩,⟨Z3733,(R Z7596 u28 28),Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z141,(R Z4132 u84 84),Z7800,Z141⟩,⟨Z1044,(R (R Z5199 u90 90) u107 107),Z1044,Z1044⟩,⟨Z1859,(R Z6409 u28 28),Z1859,Z1859⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7178 u28 28),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u7 Z342 7),Z4494,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u120 Z1212 120),(R (R (R Z5375 u90 90) u106 106) u112 112),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2198,Z6794,Z2198,Z2198⟩,⟨Z3385,Z7326,Z3385,Z3385⟩⟩,⟨⟨(R u76 Z592 76),(R (R (R Z4944 u78 78) u90 90) u109 109),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1484,(R (R Z5502 u63 63) u127 127),Z1484,Z1484⟩,⟨(R u121 Z2551 121),Z6880,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3591,Z7503,Z3591,Z3591⟩⟩,⟨⟨(R u1 Z825 1),(R Z5052 u78 78),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1715,(R (R Z5697 u63 63) u127 127),Z1715,Z1715⟩,⟨Z2694,Z7037,Z2694,Z2694⟩,⟨Z3780,Z7630,Z3780,Z3780⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3789,(R Z7668 u104 104),(R u1 Z4 1)⟩,⟨(R u65 Z845 65),(R (R (R Z5072 u63 63) u84 84) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1734 u38 38),(R (R Z5755 u106 106) u107 107),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u120 Z2703 120),Z7051,(R u120 Z2703 120),(R u120 Z2703 120)⟩⟩,⟨⟨Z164,(R (R Z4160 u84 84) u109 109),Z7812,Z164⟩,⟨Z1054,(R (R (R Z5207 u63 63) u90 90) u127 127),Z1054,Z1054⟩,⟨(R Z1867 u104 104),Z6716,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z3018,Z7195,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4562 u106 106) u112 112),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u120 Z1228 120),(R (R (R (R Z5381 u63 63) u90 90) u106 106) u127 127),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2209,Z6802,Z2209,Z2209⟩,⟨Z3415,(R Z7354 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R u76 Z597 76),(R (R (R (R Z4951 u63 63) u78 78) u90 90) u127 127),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5522 u106 106),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2576,Z6887,Z2576,Z2576⟩,⟨Z3612,(R Z7512 u28 28),Z3612,Z3612⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3839,(R Z7723 u104 104),(R u65 Z23 65)⟩,⟨Z889,(R Z5096 u84 84),Z889,Z889⟩,⟨Z1782,(R (R (R Z5778 u63 63) u106 106) u127 127),Z1782,Z1782⟩,⟨(R (R Z2769 u118 118) u125 125),Z7079,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨Z261,(R Z4220 u107 107),Z7849,Z261⟩,⟨Z1092,(R Z5273 u106 106),Z1092,Z1092⟩,⟨(R (R (R u102 Z1973 102) u104 104) u118 118),Z6740,(R (R (R u102 Z1973 102) u104 104) u118 118),(R (R (R u102 Z1973 102) u104 104) u118 118)⟩,⟨Z3105,Z7220,Z3105,Z3105⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4648 u63 63) u109 109) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5404 u90 90),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R Z2268 u12 12),Z6822,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z3456,(R Z7413 u28 28),Z3456,Z3456⟩⟩,⟨⟨Z654,(R Z4977 u78 78),Z654,Z654⟩,⟨Z1584,(R Z5589 u107 107),Z1584,Z1584⟩,⟨Z2616,(R Z6912 u104 104),Z2616,Z2616⟩,⟨Z3647,(R Z7547 u104 104),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3876,(R Z7750 u28 28),(R u1 Z39 1)⟩,⟨Z941,(R (R (R Z5148 u84 84) u106 106) u107 107),Z941,Z941⟩,⟨Z1820,(R (R Z5819 u109 109) u112 112),Z1820,Z1820⟩,⟨(R u120 Z2857 120),Z7105,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4330 u106 106),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1139 7),(R (R Z5318 u90 90) u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2022 71),Z6756,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3319,(R Z7267 u104 104),Z3319,Z3319⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z4729 u63 63) u127 127),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1374,(R Z5436 u112 112),Z1374,Z1374⟩,⟨(R (R (R Z2449 u107 107) u109 109) u112 112),(R Z6847 u28 28),(R (R (R Z2449 u107 107) u109 109) u112 112),(R (R (R Z2449 u107 107) u109 109) u112 112)⟩,⟨Z3509,Z7454,Z3509,Z3509⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5012 u78 78) u106 106) u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1637,(R (R (R Z5624 u63 63) u107 107) u127 127),Z1637,Z1637⟩,⟨Z2649,(R Z6941 u104 104),Z2649,Z2649⟩,⟨Z3696,Z7581,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4083 u78 78) u106 106),(R Z7777 u104 104),(R u65 Z71 65)⟩,⟨Z982,(R (R Z5174 u84 84) u112 112),Z982,Z982⟩,⟨Z1836,(R (R (R Z5852 u63 63) u112 112) u127 127),Z1836,Z1836⟩,⟨(R u57 Z2944 57),Z7156,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4431 u106 106),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1175 71),(R Z5347 u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2097 57),Z6780,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3355,Z7304,Z3355,Z3355⟩⟩,⟨⟨(R u76 Z581 76),(R Z4922 u78 78),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1393,(R Z5475 u107 107),Z1393,Z1393⟩,⟨(R u57 Z2522 57),Z6866,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3563,Z7486,Z3563,Z3563⟩⟩,⟨⟨Z778,(R (R Z5036 u78 78) u112 112),Z778,Z778⟩,⟨(R u65 Z1692 65),(R Z5670 u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2669,(R Z6994 u28 28),Z2669,Z2669⟩,⟨Z3741,Z7605,Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3801,(R (R Z7692 u28 28) u104 104),(R u1 Z11 1)⟩,⟨(R u65 Z853 65),(R (R (R Z5078 u84 84) u90 90) u106 106),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u102 Z1744 102),(R (R (R (R Z5760 u63 63) u106 106) u107 107) u127 127),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R Z2716 u84 84),Z7059,(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨(R u76 Z185 76),(R Z4170 u84 84),(R Z7823 u104 104),(R u76 Z185 76)⟩,⟨Z1067,(R (R Z5221 u63 63) u127 127),Z1067,Z1067⟩,⟨(R Z1893 u38 38),Z6723,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u57 Z3032 57),Z7200,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z386 u104 104),(R (R Z4592 u107 107) u109 109),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R u57 Z1242 57),(R (R Z5385 u90 90) u107 107),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2242,Z6807,Z2242,Z2242⟩,⟨Z3427,Z7367,Z3427,Z3427⟩⟩,⟨⟨Z609,(R (R Z4956 u78 78) u106 106),Z609,Z609⟩,⟨Z1553,(R Z5547 u106 106),Z1553,Z1553⟩,⟨Z2584,(R Z6891 u28 28),Z2584,Z2584⟩,⟨Z3616,Z7520,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3858,(R Z7737 u28 28),(R u65 Z27 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R (R Z5101 u63 63) u84 84) u127 127),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1790,(R (R (R Z5785 u63 63) u106 106) u127 127),Z1790,Z1790⟩,⟨(R u62 Z2781 62),Z7084,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R Z271 u38 38),(R Z4266 u90 90),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1105,(R Z5283 u107 107),Z1105,Z1105⟩,⟨(R u7 Z1986 7),Z6744,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z3118 u122 122) u128 128),Z7225,(R (R Z3118 u122 122) u128 128),(R (R Z3118 u122 122) u128 128)⟩⟩,⟨⟨Z440,(R (R (R Z4670 u63 63) u112 112) u127 127),Z440,Z440⟩,⟨Z1341,(R Z5413 u90 90),Z1341,Z1341⟩,⟨(R Z2316 u46 46),Z6831,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3471,Z7421,Z3471,Z3471⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z4982 u78 78) u107 107),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1600,(R (R Z5597 u63 63) u127 127),Z1600,Z1600⟩,⟨Z2632,Z6919,Z2632,Z2632⟩,⟨Z3658,(R Z7559 u104 104),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3881,(R (R Z7754 u28 28) u104 104),(R u1 Z43 1)⟩,⟨Z961,(R (R Z5153 u84 84) u106 106),Z961,Z961⟩,⟨Z1824,(R Z5830 u109 109),Z1824,Z1824⟩,⟨(R u120 Z2911 120),(R Z7129 u28 28),(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨(R u71 Z318 71),Z4348,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1146 7),(R Z5325 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2048,Z6760,Z2048,Z2048⟩,⟨Z3324,(R Z7278 u104 104),Z3324,Z3324⟩⟩,⟨⟨Z519,(R (R (R Z4905 u78 78) u84 84) u90 90),Z519,Z519⟩,⟨Z1378,(R Z5444 u106 106),Z1378,Z1378⟩,⟨(R (R (R Z2453 u107 107) u109 109) u127 127),(R Z6851 u104 104),(R (R (R Z2453 u107 107) u109 109) u127 127),(R (R (R Z2453 u107 107) u109 109) u127 127)⟩,⟨Z3519,Z7461,Z3519,Z3519⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z5019 u78 78) u106 106),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5632 u112 112),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2656,Z6950,Z2656,Z2656⟩,⟨Z3712,(R Z7589 u28 28),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4116 u78 78),(R Z7787 u104 104),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z992 u28 28),(R (R (R Z5186 u63 63) u84 84) u127 127),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z1846,(R (R Z5868 u63 63) u127 127),Z1846,Z1846⟩,⟨(R u57 Z2948 57),(R Z7165 u104 104),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u7 Z335 7),Z4450,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1193,(R (R Z5353 u90 90) u106 106),Z1193,Z1193⟩,⟨(R Z2157 u46 46),Z6786,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3373,Z7311,Z3373,Z3373⟩⟩,⟨⟨(R u76 Z585 76),(R Z4931 u78 78),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u76 Z1439 76),(R (R (R Z5487 u63 63) u109 109) u127 127),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u121 Z2538 121),Z6871,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3569,Z7494,Z3569,Z3569⟩⟩,⟨⟨(R u76 Z790 76),(R (R (R (R Z5041 u63 63) u78 78) u112 112) u127 127),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u65 Z1700 65),(R (R (R Z5679 u63 63) u107 107) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2676,(R Z7017 u104 104),Z2676,Z2676⟩,⟨Z3760,(R Z7613 u104 104),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3818,Z7698,(R u1 Z15 1)⟩,⟨Z875,(R (R Z5083 u84 84) u90 90),Z875,Z875⟩,⟨(R u102 Z1757 102),(R (R Z5768 u106 106) u112 112),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2740,Z7069,Z2740,Z2740⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4184 u84 84),Z7828,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1075,(R (R Z5234 u63 63) u127 127),Z1075,Z1075⟩,⟨(R u102 Z1898 102),Z6728,(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨(R u121 Z3048 121),(R Z7205 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u1 Z396 1),(R (R (R Z4618 u63 63) u107 107) u127 127),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u57 Z1250 57),(R (R Z5392 u90 90) u109 109),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2247,Z6811,Z2247,Z2247⟩,⟨Z3443,Z7398,Z3443,Z3443⟩⟩,⟨⟨Z623,(R Z4961 u78 78),Z623,Z623⟩,⟨Z1559,(R (R (R Z5558 u63 63) u107 107) u127 127),Z1559,Z1559⟩,⟨Z2596,Z6895,Z2596,Z2596⟩,⟨Z3632,(R Z7527 u28 28),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3862,(R Z7742 u28 28),(R u65 Z31 65)⟩,⟨Z919,(R (R (R Z5114 u63 63) u84 84) u127 127),Z919,Z919⟩,⟨Z1803,(R (R Z5796 u107 107) u112 112),Z1803,Z1803⟩,⟨Z2838,Z7091,Z2838,Z2838⟩⟩,⟨⟨(R u7 Z302 7),(R Z4296 u90 90),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z1125 u118 118),(R Z5296 u112 112),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u7 Z1993 7),Z6748,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z3123 u122 122) u128 128),Z7245,(R (R Z3123 u122 122) u128 128),(R (R Z3123 u122 122) u128 128)⟩⟩,⟨⟨Z459,(R (R Z4690 u63 63) u127 127),Z459,Z459⟩,⟨Z1358,Z5419,Z1358,Z1358⟩,⟨Z2402,Z6837,Z2402,Z2402⟩,⟨Z3488,Z7440,Z3488,Z3488⟩⟩,⟨⟨(R u7 Z707 7),(R Z4987 u78 78),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1604 u127 127),(R Z5612 u106 106),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2640,Z6923,Z2640,Z2640⟩,⟨Z3666,(R Z7568 u28 28),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3923,(R (R Z7762 u28 28) u104 104),(R u65 Z63 65)⟩,⟨(R Z968 u84 84),(R (R (R Z5158 u84 84) u107 107) u112 112),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1828,(R Z5838 u112 112),Z1828,Z1828⟩,⟨(R (R u120 (R Z2929 u104 104) 120) u128 128),(R Z7135 u28 28),(R (R u120 (R Z2929 u104 104) 120) u128 128),(R (R u120 (R Z2929 u104 104) 120) u128 128)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4388 u107 107),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1161 71),(R Z5336 u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2055 u56 56),Z6767,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z3331,Z7288,Z3331,Z3331⟩⟩,⟨⟨(R Z545 u107 107),(R (R (R Z4912 u78 78) u84 84) u107 107),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1385,(R (R Z5453 u63 63) u127 127),Z1385,Z1385⟩,⟨Z2472,Z6856,Z2472,Z2472⟩,⟨Z3525,(R Z7469 u104 104),Z3525,Z3525⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z5024 u78 78) u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1658 u94 94) u128 128),Z5641,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2660,Z6962,Z2660,Z2660⟩,⟨Z3719,(R Z7593 u28 28),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z4120 u63 63) u78 78) u127 127),Z7794,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1023,(R Z5194 u90 90),Z1023,Z1023⟩,⟨Z1853,Z6029,Z1853,Z1853⟩,⟨(R u121 Z2961 121),Z7174,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4478 u107 107),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1206 u56 56),(R Z5361 u90 90),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R Z2162 u46 46),Z6790,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3380,(R Z7322 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R u76 Z589 76),(R (R Z4937 u78 78) u90 90),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R Z1469 u30 30),(R (R (R Z5493 u63 63) u112 112) u127 127),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u121 Z2547 121),(R Z6877 u104 104),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3575,Z7499,Z3575,Z3575⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5046 u63 63) u78 78) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1706,(R Z5688 u112 112),Z1706,Z1706⟩,⟨Z2686,(R Z7029 u104 104),Z2686,Z2686⟩,⟨Z3775,(R Z7625 u104 104),Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3825,(R Z7713 u104 104),(R u65 Z19 65)⟩,⟨Z879,(R Z5088 u84 84),Z879,Z879⟩,⟨Z1767,(R (R (R (R Z5773 u63 63) u106 106) u112 112) u127 127),Z1767,Z1767⟩,⟨Z2758,Z7074,Z2758,Z2758⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4192 u90 90),(R Z7843 u104 104),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1082,Z5256,Z1082,Z1082⟩,⟨(R u110 (R u102 Z1955 102) 110),Z6734,(R u110 (R u102 Z1955 102) 110),(R u110 (R u102 Z1955 102) 110)⟩,⟨(R Z3092 u64 64),Z7215,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4636 u109 109),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1277 121),(R (R Z5398 u90 90) u112 112),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2254,Z6816,Z2254,Z2254⟩,⟨Z3449,Z7404,Z3449,Z3449⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R (R Z4969 u78 78) u106 106),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨(R Z1579 u63 63),(R (R Z5580 u63 63) u127 127),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R Z2610 u122 122),Z6899,(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3641,Z7532,Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z35,Z3868,(R Z7746 u28 28),Z35⟩,⟨Z928,(R (R Z5131 u84 84) u112 112),Z928,Z928⟩,⟨(R Z1816 u107 107),(R (R (R Z5806 u63 63) u107 107) u127 127),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R Z2851 u63 63),Z7099,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u7 Z308 7),(R (R (R Z4311 u63 63) u90 90) u127 127),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1129,(R (R Z5312 u63 63) u127 127),Z1129,Z1129⟩,⟨(R u71 Z2016 71),Z6752,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u62 Z3181 62),(R Z7254 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R (R (R Z491 u78 78) u90 90) u106 106),(R (R Z4707 u63 63) u127 127),(R (R (R Z491 u78 78) u90 90) u106 106),(R (R (R Z491 u78 78) u90 90) u106 106)⟩,⟨Z1369,Z5429,Z1369,Z1369⟩,⟨Z2408,(R (R Z6843 u28 28) u104 104),Z2408,Z2408⟩,⟨Z3501,(R Z7447 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4995 u78 78) u112 112),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5618 u107 107) u112 112),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2645,Z6934,Z2645,Z2645⟩,⟨Z3690,Z7575,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4052 u78 78) u84 84),(R Z7766 u28 28),(R u65 Z67 65)⟩,⟨Z974,(R (R Z5168 u84 84) u109 109),Z974,Z974⟩,⟨Z1832,(R Z5845 u112 112),Z1832,Z1832⟩,⟨(R u57 Z2940 57),Z7152,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z327 71),Z4408,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1169 71),(R (R Z5342 u90 90) u106 106),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2089 57),Z6772,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3341,(R Z7297 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u76 Z577 76),(R (R Z4917 u78 78) u84 84),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1389,(R Z5469 u106 106),Z1389,Z1389⟩,⟨Z2507,Z6861,Z2507,Z2507⟩,⟨Z3547,(R Z7474 u104 104),Z3547,Z3547⟩⟩,⟨⟨Z754,(R (R Z5030 u78 78) u109 109),Z754,Z754⟩,⟨(R u1 Z1668 1),(R (R Z5652 u63 63) u127 127),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2664,(R Z6982 u28 28),Z2664,Z2664⟩,⟨Z3735,Z7598,Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z157,(R Z4142 u84 84),Z7801,Z157⟩,⟨Z1046,(R (R Z5201 u90 90) u112 112),Z1046,Z1046⟩,⟨Z1860,(R Z6411 u28 28),Z1860,Z1860⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7179,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z343 7),Z4508,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u120 Z1217 120),(R (R Z5376 u90 90) u106 106),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2202,Z6795,Z2202,Z2202⟩,⟨Z3386,Z7329,Z3386,Z3386⟩⟩,⟨⟨(R u76 Z593 76),(R (R (R Z4945 u78 78) u90 90) u112 112),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1485,(R (R Z5505 u63 63) u127 127),Z1485,Z1485⟩,⟨Z2560,Z6881,Z2560,Z2560⟩,⟨Z3595,Z7505,Z3595,Z3595⟩⟩,⟨⟨(R u1 Z827 1),(R (R (R Z5053 u63 63) u78 78) u127 127),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1720,(R (R Z5701 u63 63) u127 127),Z1720,Z1720⟩,⟨Z2695,Z7039,Z2695,Z2695⟩,⟨Z3782,(R Z7633 u28 28),Z3782,Z3782⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3792,Z7682,(R u1 Z5 1)⟩,⟨(R u65 Z847 65),(R (R Z5074 u84 84) u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1735 u38 38),(R (R Z5756 u106 106) u107 107),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u120 Z2704 120),Z7055,(R u120 Z2704 120),(R u120 Z2704 120)⟩⟩,⟨⟨(R Z165 u12 12),(R (R Z4162 u84 84) u112 112),Z7813,(R Z165 u12 12)⟩,⟨Z1056,(R Z5212 u106 106),Z1056,Z1056⟩,⟨(R Z1869 u104 104),Z6719,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u57 Z3020 57),(R Z7197 u104 104),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4570 u106 106),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1229 u84 84),(R (R (R Z5382 u90 90) u107 107) u109 109),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2210,Z6803,Z2210,Z2210⟩,⟨Z3422,(R Z7355 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u76 Z598 76),(R Z4952 u78 78),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R (R Z1497 u94 94) u125 125),Z5530,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2579,Z6888,Z2579,Z2579⟩,⟨Z3613,Z7513,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3840,Z7727,(R u65 Z24 65)⟩,⟨Z897,(R Z5097 u84 84),Z897,Z897⟩,⟨Z1787,(R Z5781 u106 106),Z1787,Z1787⟩,⟨(R (R Z2770 u118 118) u125 125),Z7080,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨Z268,Z4248,Z268,Z268⟩,⟨Z1095,(R Z5275 u106 106),Z1095,Z1095⟩,⟨Z1977,Z6741,Z1977,Z1977⟩,⟨Z3106,(R Z7222 u104 104),Z3106,Z3106⟩⟩,⟨⟨(R u65 Z430 65),(R Z4650 u112 112),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5406 u90 90),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u76 Z2288 76),(R Z6824 u104 104),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3458,Z7416,Z3458,Z3458⟩⟩,⟨⟨Z657,(R (R (R Z4978 u63 63) u78 78) u127 127),Z657,Z657⟩,⟨Z1585,(R Z5591 u112 112),Z1585,Z1585⟩,⟨Z2619,Z6913,Z2619,Z2619⟩,⟨Z3649,Z7548,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3877,(R Z7751 u28 28),(R u1 Z40 1)⟩,⟨Z942,(R (R (R Z5150 u84 84) u106 106) u112 112),Z942,Z942⟩,⟨Z1821,(R (R (R (R Z5822 u63 63) u109 109) u112 112) u127 127),Z1821,Z1821⟩,⟨(R u120 Z2858 120),Z7121,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4334 u107 107),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1141 7),(R (R Z5319 u90 90) u109 109),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2023 71),Z6757,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3321,(R Z7273 u104 104),Z3321,Z3321⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z4730 u63 63) u127 127),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1375,Z5437,Z1375,Z1375⟩,⟨(R (R (R (R Z2450 u107 107) u109 109) u112 112) u127 127),Z6848,(R (R (R (R Z2450 u107 107) u109 109) u112 112) u127 127),(R (R (R (R Z2450 u107 107) u109 109) u112 112) u127 127)⟩,⟨Z3512,(R Z7456 u104 104),Z3512,Z3512⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z5015 u78 78) u106 106),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1638,(R Z5626 u109 109),Z1638,Z1638⟩,⟨Z2651,Z6944,Z2651,Z2651⟩,⟨Z3707,Z7584,Z3707,Z3707⟩⟩⟩,⟨⟨⟨Z87,(R (R Z4094 u78 78) u112 112),Z7778,Z87⟩,⟨Z983,(R (R Z5176 u84 84) u112 112),Z983,Z983⟩,⟨Z1837,(R (R Z5856 u63 63) u127 127),Z1837,Z1837⟩,⟨(R u57 Z2945 57),Z7157,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4434 u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1182,(R Z5348 u90 90),Z1182,Z1182⟩,⟨(R (R (R Z2131 u106 106) u107 107) u109 109),Z6781,(R (R (R Z2131 u106 106) u107 107) u109 109),(R (R (R Z2131 u106 106) u107 107) u109 109)⟩,⟨Z3357,Z7307,Z3357,Z3357⟩⟩,⟨⟨(R u76 Z582 76),(R Z4923 u78 78),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u76 Z1426 76),(R Z5479 u107 107),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u57 Z2524 57),Z6867,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3564,Z7489,Z3564,Z3564⟩⟩,⟨⟨(R Z779 u12 12),(R (R Z5037 u78 78) u112 112),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u65 Z1694 65),(R (R (R Z5671 u63 63) u106 106) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2670,(R (R Z6996 u28 28) u104 104),Z2670,Z2670⟩,⟨Z3754,(R Z7607 u104 104),Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3805,(R Z7693 u28 28),(R u1 Z12 1)⟩,⟨(R u65 Z854 65),(R (R (R Z5079 u84 84) u90 90) u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u102 Z1750 102),(R (R Z5762 u106 106) u109 109),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2719,Z7061,Z2719,Z2719⟩⟩,⟨⟨(R Z190 u84 84),(R Z4172 u84 84),(R Z7824 u104 104),(R Z190 u84 84)⟩,⟨Z1070,(R Z5225 u106 106),Z1070,Z1070⟩,⟨(R Z1894 u38 38),Z6724,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u57 Z3033 57),Z7202,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z387,(R (R Z4594 u107 107) u112 112),Z387,Z387⟩,⟨(R u57 Z1244 57),(R (R Z5388 u90 90) u107 107),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2243,(R Z6808 u28 28),Z2243,Z2243⟩,⟨Z3428,Z7370,Z3428,Z3428⟩⟩,⟨⟨Z615,(R (R Z4957 u78 78) u107 107),Z615,Z615⟩,⟨Z1554,(R Z5549 u106 106),Z1554,Z1554⟩,⟨Z2586,Z6892,Z2586,Z2586⟩,⟨Z3618,(R Z7523 u28 28),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3859,(R Z7738 u28 28),(R u65 Z28 65)⟩,⟨(R Z913 u84 84),(R Z5102 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1791,(R (R (R Z5788 u63 63) u106 106) u127 127),Z1791,Z1791⟩,⟨(R u62 Z2790 62),(R Z7085 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u102 Z289 102),(R (R Z4278 u90 90) u107 107),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1108,(R (R (R Z5291 u63 63) u109 109) u127 127),Z1108,Z1108⟩,⟨(R u7 Z1987 7),Z6745,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z3119 u122 122) u128 128),Z7241,(R (R Z3119 u122 122) u128 128),(R (R Z3119 u122 122) u128 128)⟩⟩,⟨⟨Z446,(R (R (R Z4672 u63 63) u112 112) u127 127),Z446,Z446⟩,⟨Z1352,(R (R (R Z5414 u63 63) u90 90) u127 127),Z1352,Z1352⟩,⟨(R Z2318 u46 46),Z6832,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3472,Z7427,Z3472,Z3472⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4983 u78 78) u109 109),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1601 u127 127),(R (R Z5608 u106 106) u107 107),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2634,Z6920,Z2634,Z2634⟩,⟨Z3661,Z7561,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3899 u78 78),(R (R Z7759 u28 28) u104 104),(R u1 Z44 1)⟩,⟨(R Z964 u84 84),(R (R Z5155 u84 84) u106 106),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1825,(R (R (R Z5831 u63 63) u109 109) u127 127),Z1825,Z1825⟩,⟨(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128),(R Z7130 u28 28),(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u71 Z319 71),Z4350,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1148 7),(R (R (R Z5326 u63 63) u90 90) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2052 u38 38),Z6761,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨Z3326,(R Z7283 u104 104),Z3326,Z3326⟩⟩,⟨⟨(R u76 Z522 76),(R (R Z4907 u78 78) u84 84),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1379,(R Z5447 u112 112),Z1379,Z1379⟩,⟨Z2459,Z6852,Z2459,Z2459⟩,⟨Z3521,(R Z7463 u104 104),Z3521,Z3521⟩⟩,⟨⟨(R u71 Z740 71),(R (R (R (R Z5020 u63 63) u78 78) u106 106) u127 127),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z5633 u112 112),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2657,(R Z6954 u104 104),Z2657,Z2657⟩,⟨Z3713,(R Z7590 u28 28),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4117 u63 63) u78 78) u127 127),(R Z7788 u104 104),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z994 u28 28),(R (R (R Z5189 u63 63) u84 84) u127 127),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨Z1847,(R (R Z5871 u63 63) u127 127),Z1847,Z1847⟩,⟨(R u121 Z2955 121),Z7167,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z336 7),Z4464,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1199,(R (R Z5354 u90 90) u107 107),Z1199,Z1199⟩,⟨(R Z2159 u46 46),Z6787,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3375,Z7313,Z3375,Z3375⟩⟩,⟨⟨(R u76 Z586 76),(R Z4932 u78 78),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5488 u112 112),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u121 Z2541 121),(R Z6874 u104 104),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3570,(R Z7496 u104 104),Z3570,Z3570⟩⟩,⟨⟨(R u76 Z801 76),(R Z5042 u78 78),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u65 Z1701 65),(R (R Z5680 u109 109) u112 112),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2680,Z7018,Z2680,Z2680⟩,⟨Z3762,Z7614,Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3821,Z7705,(R u1 Z16 1)⟩,⟨Z876,(R (R Z5084 u84 84) u90 90),Z876,Z876⟩,⟨(R Z1762 u106 106),(R (R Z5769 u106 106) u112 112),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2741,Z7070,Z2741,Z2741⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4186 u63 63) u84 84) u127 127),Z7830,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1076,(R (R Z5246 u63 63) u127 127),Z1076,Z1076⟩,⟨(R u102 Z1900 102),Z6731,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u121 Z3059 121),Z7208,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4619 u63 63) u107 107) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1256,(R (R Z5393 u90 90) u109 109),Z1256,Z1256⟩,⟨Z2248,(R Z6813 u104 104),Z2248,Z2248⟩,⟨Z3445,Z7399,Z3445,Z3445⟩⟩,⟨⟨Z625,(R Z4962 u78 78),Z625,Z625⟩,⟨Z1574,(R (R (R Z5565 u63 63) u109 109) u127 127),Z1574,Z1574⟩,⟨Z2602,(R Z6896 u104 104),Z2602,Z2602⟩,⟨Z3633,(R Z7528 u28 28),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3863,(R (R Z7743 u28 28) u104 104),(R u65 Z32 65)⟩,⟨Z922,(R (R Z5118 u84 84) u107 107),Z922,Z922⟩,⟨(R Z1813 u107 107),(R (R Z5798 u107 107) u112 112),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R Z2848 u56 56),Z7093,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4308 u90 90),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1126 u94 94) u118 118),(R (R (R Z5297 u63 63) u112 112) u127 127),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u7 Z1995 7),Z6749,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7250 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z460,(R (R Z4692 u63 63) u127 127),Z460,Z460⟩,⟨(R Z1363 u28 28),(R Z5421 u106 106),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2403,(R Z6840 u28 28),Z2403,Z2403⟩,⟨Z3496,(R Z7444 u28 28),Z3496,Z3496⟩⟩,⟨⟨(R u7 Z710 7),(R Z4989 u78 78),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1605 u127 127),(R Z5613 u106 106),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2642,Z6925,Z2642,Z2642⟩,⟨Z3668,Z7569,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3939 u107 107),(R Z7763 u28 28),(R u65 Z64 65)⟩,⟨Z969,(R (R Z5159 u84 84) u107 107),Z969,Z969⟩,⟨Z1829,(R Z5839 u112 112),Z1829,Z1829⟩,⟨(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128),Z7145,(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4392 u109 109),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1163 71),(R Z5338 u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2056 u38 38) u56 56),(R Z6769 u28 28),(R (R Z2056 u38 38) u56 56),(R (R Z2056 u38 38) u56 56)⟩,⟨Z3333,Z7290,Z3333,Z3333⟩⟩,⟨⟨(R u76 Z573 76),(R (R (R Z4914 u78 78) u84 84) u112 112),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1386,(R (R Z5464 u106 106) u107 107),Z1386,Z1386⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6858 u104 104),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3534,Z7470,Z3534,Z3534⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z5025 u78 78) u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1659,(R (R Z5642 u63 63) u127 127),Z1659,Z1659⟩,⟨Z2661,(R Z6966 u104 104),Z2661,Z2661⟩,⟨Z3722,(R Z7594 u28 28),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4128 u84 84) u90 90),(R Z7798 u104 104),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1030,(R Z5196 u90 90),Z1030,Z1030⟩,⟨Z1854,Z6031,Z1854,Z1854⟩,⟨(R u121 Z2962 121),Z7175,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4486 u112 112),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1207 u56 56),(R (R (R Z5362 u63 63) u90 90) u127 127),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2194,Z6791,Z2194,Z2194⟩,⟨Z3382,Z7323,Z3382,Z3382⟩⟩,⟨⟨(R u76 Z590 76),(R (R (R Z4942 u78 78) u90 90) u106 106),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R Z1470 u30 30),Z5494,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u121 Z2548 121),Z6878,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3579,Z7501,Z3579,Z3579⟩⟩,⟨⟨(R u1 Z817 1),(R Z5047 u78 78),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1712,(R Z5691 u112 112),Z1712,Z1712⟩,⟨(R Z2689 u56 56),Z7031,(R Z2689 u56 56),(R Z2689 u56 56)⟩,⟨Z3776,Z7627,Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3830,Z7714,(R u65 Z20 65)⟩,⟨Z882,(R (R Z5092 u84 84) u106 106),Z882,Z882⟩,⟨Z1770,(R Z5774 u106 106),Z1770,Z1770⟩,⟨Z2761,Z7075,Z2761,Z2761⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4196,(R Z7844 u104 104),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1083,(R (R Z5257 u63 63) u127 127),Z1083,Z1083⟩,⟨(R u102 Z1957 102),Z6735,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R (R Z3093 u28 28) u64 64),Z7216,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4645 u63 63) u109 109) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1279 121),(R (R Z5399 u90 90) u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2256,Z6818,Z2256,Z2256⟩,⟨Z3451,(R Z7406 u104 104),Z3451,Z3451⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z4973 u78 78),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1580,(R (R Z5583 u63 63) u127 127),Z1580,Z1580⟩,⟨(R (R Z2611 u118 118) u122 122),Z6900,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,⟨Z3642,Z7537,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3873,(R Z7747 u28 28),(R u1 Z36 1)⟩,⟨Z935,(R Z5133 u84 84),Z935,Z935⟩,⟨(R Z1817 u107 107),(R (R (R Z5810 u63 63) u107 107) u127 127),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u120 Z2852 120),Z7100,(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨(R u7 Z309 7),(R (R (R Z4312 u63 63) u90 90) u127 127),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1132 7),(R Z5313 u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2018 71),Z6753,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R Z7255 u28 28),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨Z493,(R (R Z4708 u63 63) u127 127),Z493,Z493⟩,⟨Z1370,(R (R Z5430 u63 63) u127 127),Z1370,Z1370⟩,⟨Z2412,(R Z6844 u28 28),Z2412,Z2412⟩,⟨Z3503,(R (R Z7448 u28 28) u104 104),Z3503,Z3503⟩⟩,⟨⟨(R u7 Z719 7),(R Z4997 u78 78),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5619 u107 107),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2646,(R Z6936 u28 28),Z2646,Z2646⟩,⟨Z3691,Z7576,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4056 u78 78),Z7769,(R u65 Z68 65)⟩,⟨Z976,(R (R Z5170 u84 84) u109 109),Z976,Z976⟩,⟨Z1833,(R (R (R Z5846 u63 63) u112 112) u127 127),Z1833,Z1833⟩,⟨(R u57 Z2941 57),(R Z7153 u104 104),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z328 71),Z4416,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1171 71),(R (R Z5343 u90 90) u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2091 57),(R Z6774 u104 104),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3351,Z7298,Z3351,Z3351⟩⟩,⟨⟨(R u76 Z578 76),(R (R Z4919 u78 78) u84 84),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1390,(R Z5471 u106 106),Z1390,Z1390⟩,⟨(R u57 Z2509 57),Z6862,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3550,(R Z7479 u104 104),Z3550,Z3550⟩⟩,⟨⟨Z758,(R (R Z5031 u78 78) u109 109),Z758,Z758⟩,⟨(R u1 Z1669 1),(R (R Z5663 u106 106) u107 107),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2665,Z6983,Z2665,Z2665⟩,⟨Z3737,Z7599,Z3737,Z3737⟩⟩⟩,⟨⟨⟨Z160,(R Z4144 u84 84),(R Z7808 u104 104),Z160⟩,⟨Z1049,(R Z5202 u90 90),Z1049,Z1049⟩,⟨Z1864,Z6713,Z1864,Z1864⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7183 u104 104),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4510 u63 63) u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1222,(R (R Z5377 u90 90) u106 106),Z1222,Z1222⟩,⟨Z2204,(R Z6796 u28 28),Z2204,Z2204⟩,⟨Z3388,Z7332,Z3388,Z3388⟩⟩,⟨⟨(R u76 Z594 76),(R (R Z4946 u78 78) u90 90),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1487,(R (R Z5508 u63 63) u127 127),Z1487,Z1487⟩,⟨Z2566,Z6884,Z2566,Z2566⟩,⟨Z3609,Z7506,Z3609,Z3609⟩⟩,⟨⟨Z833,(R (R (R Z5056 u63 63) u78 78) u127 127),Z833,Z833⟩,⟨Z1726,(R (R Z5704 u63 63) u127 127),Z1726,Z1726⟩,⟨(R u120 Z2697 120),Z7046,(R u120 Z2697 120),(R u120 Z2697 120)⟩,⟨Z3783,Z7636,Z3783,Z3783⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3795,(R Z7689 u28 28),(R u1 Z6 1)⟩,⟨(R u65 Z849 65),(R (R Z5075 u84 84) u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1737 u38 38),(R (R Z5757 u106 106) u107 107),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2706,Z7056,Z2706,Z2706⟩⟩,⟨⟨(R Z166 u12 12),(R Z4166 u84 84),(R Z7818 u104 104),(R Z166 u12 12)⟩,⟨Z1058,(R Z5213 u107 107),Z1058,Z1058⟩,⟨(R Z1870 u104 104),(R Z6721 u28 28),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u57 Z3021 57),Z7198,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R Z4586 u63 63) u106 106) u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1235,(R (R (R Z5383 u90 90) u107 107) u112 112),Z1235,Z1235⟩,⟨Z2212,Z6804,Z2212,Z2212⟩,⟨Z3424,(R (R Z7357 u28 28) u104 104),Z3424,Z3424⟩⟩,⟨⟨Z599,(R Z4953 u78 78),Z599,Z599⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z5531 u63 63) u127 127),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2581,Z6889,Z2581,Z2581⟩,⟨Z3614,Z7515,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3841,(R Z7734 u28 28),(R u65 Z25 65)⟩,⟨Z909,(R Z5098 u84 84),Z909,Z909⟩,⟨Z1788,(R (R (R Z5782 u63 63) u106 106) u127 127),Z1788,Z1788⟩,⟨(R Z2771 u125 125),Z7081,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R Z269 u38 38),(R Z4253 u90 90),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R Z1098 u30 30),(R (R (R Z5276 u63 63) u106 106) u127 127),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u7 Z1981 7),Z6742,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3107,Z7223,Z3107,Z3107⟩⟩,⟨⟨(R u65 Z431 65),(R Z4654 u112 112),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1312 u28 28),(R (R (R Z5407 u63 63) u90 90) u127 127),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R (R (R Z2289 u106 106) u107 107) u112 112),Z6826,(R (R (R Z2289 u106 106) u107 107) u112 112),(R (R (R Z2289 u106 106) u107 107) u112 112)⟩,⟨Z3469,(R Z7418 u104 104),Z3469,Z3469⟩⟩,⟨⟨Z663,(R Z4979 u78 78),Z663,Z663⟩,⟨Z1590,Z5593,Z1590,Z1590⟩,⟨Z2620,Z6915,Z2620,Z2620⟩,⟨Z3651,Z7550,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3878,(R Z7752 u28 28),(R u1 Z41 1)⟩,⟨Z943,(R (R Z5151 u84 84) u106 106),Z943,Z943⟩,⟨Z1822,(R Z5826 u109 109),Z1822,Z1822⟩,⟨Z2863,(R Z7123 u104 104),Z2863,Z2863⟩⟩,⟨⟨(R u7 Z316 7),(R Z4340 u109 109),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1143 7),(R (R Z5320 u90 90) u112 112),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2024 u104 104),Z6758,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z3322,Z7274,Z3322,Z3322⟩⟩,⟨⟨(R Z517 u12 12),(R (R Z4732 u63 63) u127 127),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1376,Z5438,Z1376,Z1376⟩,⟨(R (R (R Z2451 u109 109) u112 112) u127 127),Z6849,(R (R (R Z2451 u109 109) u112 112) u127 127),(R (R (R Z2451 u109 109) u112 112) u127 127)⟩,⟨Z3515,Z7457,Z3515,Z3515⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z5016 u78 78) u106 106),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1640,(R Z5630 u109 109),Z1640,Z1640⟩,⟨Z2652,Z6947,Z2652,Z2652⟩,⟨Z3708,Z7586,Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z88,(R Z4100 u78 78),Z7779,Z88⟩,⟨Z986,(R (R (R (R Z5177 u63 63) u84 84) u112 112) u127 127),Z986,Z986⟩,⟨Z1838,(R (R Z5859 u63 63) u127 127),Z1838,Z1838⟩,⟨(R u57 Z2946 57),(R Z7163 u104 104),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4440 u109 109),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1183,(R Z5350 u90 90),Z1183,Z1183⟩,⟨Z2145,(R Z6783 u28 28),Z2145,Z2145⟩,⟨Z3359,Z7308,Z3359,Z3359⟩⟩,⟨⟨(R u76 Z583 76),(R (R Z4927 u78 78) u106 106),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1427,(R (R (R Z5480 u63 63) u107 107) u127 127),Z1427,Z1427⟩,⟨(R u57 Z2525 57),Z6868,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3566,Z7490,Z3566,Z3566⟩⟩,⟨⟨(R Z780 u12 12),(R (R Z5038 u78 78) u112 112),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u65 Z1695 65),(R (R Z5673 u107 107) u112 112),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2674,Z7007,Z2674,Z2674⟩,⟨Z3756,Z7608,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3806,(R Z7694 u28 28),(R u1 Z13 1)⟩,⟨(R u65 Z856 65),(R (R (R Z5080 u84 84) u90 90) u109 109),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u102 Z1751 102),(R (R Z5766 u106 106) u109 109),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨Z2731,(R Z7063 u104 104),Z2731,Z2731⟩⟩,⟨⟨Z194,(R Z4176 u84 84),(R Z7825 u104 104),Z194⟩,⟨Z1072,Z5229,Z1072,Z1072⟩,⟨(R Z1895 u38 38),(R Z6726 u104 104),(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨(R u57 Z3034 57),Z7203,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4602 u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1245 57),(R (R (R (R Z5389 u63 63) u90 90) u107 107) u127 127),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2244,Z6809,Z2244,Z2244⟩,⟨Z3430,(R Z7378 u104 104),Z3430,Z3430⟩⟩,⟨⟨Z620,(R (R Z4958 u78 78) u109 109),Z620,Z620⟩,⟨Z1555,(R (R (R Z5550 u63 63) u106 106) u127 127),Z1555,Z1555⟩,⟨Z2589,Z6893,Z2589,Z2589⟩,⟨Z3619,(R Z7524 u28 28),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3860,(R Z7739 u28 28),(R u65 Z29 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5106 u84 84) u107 107),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1794,(R (R Z5794 u107 107) u109 109),Z1794,Z1794⟩,⟨(R (R Z2795 u38 38) u56 56),Z7088,(R (R Z2795 u38 38) u56 56),(R (R Z2795 u38 38) u56 56)⟩⟩,⟨⟨(R u102 Z292 102),(R Z4292 u90 90),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1114,(R Z5292 u112 112),Z1114,Z1114⟩,⟨(R u7 Z1990 7),Z6746,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z3120 u122 122) u128 128),(R Z7243 u104 104),(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨Z447,Z4676,Z447,Z447⟩,⟨Z1353,(R (R (R Z5417 u63 63) u90 90) u127 127),Z1353,Z1353⟩,⟨(R Z2320 u46 46),(R Z6834 u104 104),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3473,(R Z7434 u28 28),Z3473,Z3473⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4985 u78 78),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R Z1602 u127 127),(R (R Z5610 u106 106) u112 112),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2635,Z6921,Z2635,Z2635⟩,⟨Z3663,Z7564,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3903 u84 84),(R (R Z7760 u28 28) u104 104),(R u1 Z45 1)⟩,⟨(R Z966 u84 84),(R (R (R (R Z5156 u63 63) u84 84) u106 106) u127 127),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1826,(R (R (R Z5834 u63 63) u109 109) u127 127),Z1826,Z1826⟩,⟨(R (R u120 (R Z2926 u118 118) 120) u128 128),(R (R Z7132 u28 28) u104 104),(R (R u120 (R Z2926 u118 118) 120) u128 128),(R (R u120 (R Z2926 u118 118) 120) u128 128)⟩⟩,⟨⟨(R u71 Z320 71),Z4356,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1149 7),(R Z5327 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2053 u38 38) u56 56),Z6762,(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨Z3327,(R Z7285 u104 104),Z3327,Z3327⟩⟩,⟨⟨(R u76 Z525 76),(R (R Z4908 u78 78) u84 84),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1381,Z5449,Z1381,Z1381⟩,⟨Z2461,Z6853,Z2461,Z2461⟩,⟨Z3522,Z7464,Z3522,Z3522⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z5022 u78 78) u107 107) u112 112),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5636 u112 112),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2658,Z6959,Z2658,Z2658⟩,⟨Z3715,(R Z7591 u28 28),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4118 u63 63) u78 78) u127 127),(R Z7789 u104 104),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z995 u28 28),(R (R (R Z5192 u63 63) u84 84) u127 127),(R Z995 u28 28),(R Z995 u28 28)⟩,⟨Z1848,Z6001,Z1848,Z1848⟩,⟨(R u121 Z2956 121),Z7170,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4466 u63 63) u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1203,(R Z5357 u90 90),Z1203,Z1203⟩,⟨Z2160,(R Z6788 u104 104),Z2160,Z2160⟩,⟨Z3376,Z7318,Z3376,Z3376⟩⟩,⟨⟨(R u76 Z587 76),(R Z4933 u78 78),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1447,(R Z5489 u112 112),Z1447,Z1447⟩,⟨(R u121 Z2542 121),(R Z6875 u104 104),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3572,Z7497,Z3572,Z3572⟩⟩,⟨⟨(R (R Z808 u78 78) u112 112),(R Z5043 u78 78),(R (R Z808 u78 78) u112 112),(R (R Z808 u78 78) u112 112)⟩,⟨(R u65 Z1703 65),(R Z5685 u109 109),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2681,Z7020,Z2681,Z2681⟩,⟨Z3763,Z7616,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3823,(R Z7707 u104 104),(R u1 Z17 1)⟩,⟨Z877,(R (R Z5086 u84 84) u90 90),Z877,Z877⟩,⟨Z1765,(R (R Z5770 u106 106) u112 112),Z1765,Z1765⟩,⟨Z2744,(R Z7072 u28 28),Z2744,Z2744⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4187 u63 63) u84 84) u127 127),(R Z7834 u104 104),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1077,(R Z5248 u106 106),Z1077,Z1077⟩,⟨(R u102 Z1903 102),Z6732,(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R (R Z3069 u107 107) u127 127),(R Z7210 u104 104),(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4620 u63 63) u107 107) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1274 121),(R (R (R (R Z5396 u63 63) u90 90) u109 109) u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2250,Z6814,Z2250,Z2250⟩,⟨Z3446,(R Z7401 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R Z646 u78 78),(R Z4964 u78 78),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R Z1577 u63 63),(R (R (R Z5571 u63 63) u112 112) u127 127),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R (R Z2607 u118 118) u122 122),Z6897,(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩,⟨Z3635,(R Z7529 u28 28),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3864,(R Z7744 u28 28),(R u65 Z33 65)⟩,⟨Z924,(R Z5125 u84 84),Z924,Z924⟩,⟨Z1814,(R (R Z5800 u107 107) u112 112),Z1814,Z1814⟩,⟨(R (R Z2849 u56 56) u63 63),Z7096,(R (R Z2849 u56 56) u63 63),(R (R Z2849 u56 56) u63 63)⟩⟩,⟨⟨(R u7 Z305 7),(R (R (R Z4309 u63 63) u90 90) u127 127),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R Z1127 u94 94) u118 118),(R (R Z5302 u63 63) u127 127),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u7 Z1996 7),Z6750,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R (R Z7252 u28 28) u104 104),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R Z461 u12 12),Z4704,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R Z1364 u28 28),(R Z5423 u109 109),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2405,(R Z6841 u28 28),Z2405,Z2405⟩,⟨Z3498,(R Z7445 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R Z4990 u63 63) u78 78) u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1606,(R Z5615 u106 106),Z1606,Z1606⟩,⟨Z2643,(R Z6927 u104 104),Z2643,Z2643⟩,⟨Z3670,Z7572,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3947 u112 112),(R Z7764 u28 28),(R u65 Z65 65)⟩,⟨Z971,(R (R Z5163 u84 84) u107 107),Z971,Z971⟩,⟨Z1830,(R Z5841 u112 112),Z1830,Z1830⟩,⟨(R u57 Z2938 57),(R Z7147 u104 104),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4396 u112 112),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1165 71),(R (R (R Z5339 u63 63) u90 90) u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2083,Z6770,Z2083,Z2083⟩,⟨Z3337,Z7294,Z3337,Z3337⟩⟩,⟨⟨(R u76 Z574 76),(R (R Z4915 u78 78) u84 84),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1387,(R (R Z5466 u106 106) u112 112),Z1387,Z1387⟩,⟨(R (R Z2477 u46 46) u64 64),Z6859,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3545,Z7471,Z3545,Z3545⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z5027 u78 78) u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u1 Z1663 1),(R (R Z5646 u63 63) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2662,Z6967,Z2662,Z2662⟩,⟨Z3729,(R Z7595 u28 28),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4131 u84 84),Z7799,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1032,(R (R Z5198 u90 90) u106 106),Z1032,Z1032⟩,⟨Z1858,(R Z6363 u28 28),Z1858,Z1858⟩,⟨(R u121 Z2963 121),Z7176,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z341 7),Z4490,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1210,(R (R (R Z5373 u90 90) u106 106) u107 107),Z1210,Z1210⟩,⟨Z2196,Z6793,Z2196,Z2196⟩,⟨Z3384,Z7325,Z3384,Z3384⟩⟩,⟨⟨(R u76 Z591 76),(R (R (R Z4943 u78 78) u90 90) u107 107),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R Z1472 u30 30),(R (R Z5498 u63 63) u127 127),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u121 Z2550 121),Z6879,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3589,(R Z7502 u28 28),Z3589,Z3589⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5050 u63 63) u78 78) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1714,(R (R (R Z5692 u63 63) u112 112) u127 127),Z1714,Z1714⟩,⟨(R u120 Z2693 120),Z7034,(R u120 Z2693 120),(R u120 Z2693 120)⟩,⟨Z3778,Z7628,Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3833,Z7715,(R u65 Z21 65)⟩,⟨Z883,(R (R Z5093 u84 84) u107 107),Z883,Z883⟩,⟨Z1771,(R Z5775 u106 106),Z1771,Z1771⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z7077 u104 104),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4200,(R Z7845 u104 104),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1088,(R (R Z5270 u106 106) u112 112),Z1088,Z1088⟩,⟨(R u110 (R u102 Z1959 102) 110),Z6737,(R u110 (R u102 Z1959 102) 110),(R u110 (R u102 Z1959 102) 110)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7217 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4646 u63 63) u109 109) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1280 121),(R (R (R (R Z5402 u63 63) u90 90) u112 112) u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2259,Z6820,Z2259,Z2259⟩,⟨Z3452,Z7409,Z3452,Z3452⟩⟩,⟨⟨(R Z651 u109 109),(R Z4974 u78 78),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1581,(R (R Z5586 u63 63) u127 127),Z1581,Z1581⟩,⟨(R (R Z2612 u118 118) u122 122),Z6901,(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩,⟨Z3644,(R Z7541 u104 104),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3874,(R Z7748 u28 28),(R u1 Z37 1)⟩,⟨Z938,(R Z5136 u84 84),Z938,Z938⟩,⟨Z1818,(R (R (R Z5816 u63 63) u107 107) u127 127),Z1818,Z1818⟩,⟨(R u120 Z2854 120),(R Z7102 u104 104),(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨(R u7 Z310 7),Z4316,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u7 Z1135 7),(R Z5314 u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2019 71),(R Z6754 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3317,Z7262,Z3317,Z3317⟩⟩,⟨⟨Z506,Z4716,Z506,Z506⟩,⟨Z1372,Z5431,Z1372,Z1372⟩,⟨(R Z2426 u63 63),(R Z6845 u28 28),(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3505,(R Z7449 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R u7 Z720 7),(R Z5000 u78 78),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5620 u107 107),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2647,Z6937,Z2647,Z2647⟩,⟨Z3692,Z7577,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4060 u78 78) u90 90),(R Z7771 u104 104),(R u65 Z69 65)⟩,⟨Z977,(R (R (R (R Z5171 u63 63) u84 84) u109 109) u127 127),Z977,Z977⟩,⟨Z1834,(R Z5848 u112 112),Z1834,Z1834⟩,⟨(R u57 Z2942 57),Z7154,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4418 u63 63) u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1172 71),(R (R Z5344 u90 90) u109 109),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2093 57),Z6776,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3352,Z7300,Z3352,Z3352⟩⟩,⟨⟨(R u76 Z579 76),(R (R (R (R Z4920 u63 63) u78 78) u84 84) u127 127),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1391,(R (R (R Z5472 u63 63) u106 106) u127 127),Z1391,Z1391⟩,⟨(R u57 Z2512 57),(R Z6864 u104 104),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3551,(R Z7481 u104 104),Z3551,Z3551⟩⟩,⟨⟨Z768,(R (R Z5032 u78 78) u109 109),Z768,Z768⟩,⟨(R u1 Z1672 1),(R (R Z5665 u106 106) u112 112),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2666,Z6985,Z2666,Z2666⟩,⟨Z3738,Z7602,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4150 u84 84) u106 106),(R Z7809 u104 104),(R Z162 u12 12)⟩,⟨Z1051,(R Z5203 u90 90),Z1051,Z1051⟩,⟨(R Z1865 u104 104),Z6714,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7185,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4512 u63 63) u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u120 Z1223 120),(R (R Z5378 u90 90) u106 106),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2207,Z6799,Z2207,Z2207⟩,⟨Z3390,Z7334,Z3390,Z3390⟩⟩,⟨⟨(R u76 Z595 76),(R (R Z4947 u78 78) u90 90),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1490,Z5509,Z1490,Z1490⟩,⟨Z2572,Z6885,Z2572,Z2572⟩,⟨Z3610,Z7510,Z3610,Z3610⟩⟩,⟨⟨(R u65 Z840 65),(R Z5059 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1728,(R (R Z5707 u63 63) u127 127),Z1728,Z1728⟩,⟨(R u120 Z2698 120),(R Z7048 u104 104),(R u120 Z2698 120),(R u120 Z2698 120)⟩,⟨Z3784,(R Z7645 u28 28),Z3784,Z3784⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34590 ok34590)
