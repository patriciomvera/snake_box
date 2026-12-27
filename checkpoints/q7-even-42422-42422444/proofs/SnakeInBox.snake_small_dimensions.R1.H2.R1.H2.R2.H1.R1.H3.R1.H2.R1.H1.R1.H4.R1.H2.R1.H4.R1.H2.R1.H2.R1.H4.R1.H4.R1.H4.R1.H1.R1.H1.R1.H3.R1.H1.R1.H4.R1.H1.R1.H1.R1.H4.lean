import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s23092 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 119860995612756) (lf 155653) (lf 155653)) (node (lf 123705863954589) (lf 8855464086054305038408) (lf 123705863954589) (lf 123705863954589)) (node (lf 117111747289283) (lf 738671709728833556) (lf 117111747289283) (lf 117111747289283)) (lf 1648379043718479918)) (node (node (lf 1155085) (lf 7822284261949826400280) (lf 1155085) (lf 1155085)) (node (lf 101166882275492) (lf 108860778528776) (lf 101166882275492) (lf 101166882275492)) (node (lf 44535388921869) (lf 7305793443383040573466) (lf 44535388921869) (lf 44535388921869)) (lf 3211535)) (node (node (lf 14161191059) (lf 116558702215196) (lf 14161191059) (lf 14161191059)) (node (lf 132504104607919) (lf 6124994647185017716744) (lf 132504104607919) (lf 132504104607919)) (node (lf 1744981) (lf 999907981276201030) (lf 1744981) (lf 1744981)) (lf 3342663)) (node (node (lf 87421711769747) (lf 8486457135990288580660) (lf 87421711769747) (lf 87421711769747)) (node (lf 12550758555) (lf 7674737322161552801800) (lf 12550758555) (lf 12550758555)) (lf 15101206689) (lf 1026904284635267083))) (node (node (node (lf 1597575) (lf 1117015861950873696) (lf 1597575) (lf 1597575)) (node (lf 11208532131) (lf 15705145420) (lf 11208532131) (lf 11208532131)) (node (lf 8412670172895966150788) (lf 7453376399873705295892) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1657386792259289136)) (node (node (lf 647185) (lf 123155503644696) (lf 647185) (lf 647185)) (node (lf 1053944579064422562) (lf 130851279847436) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 6375989323) (lf 891813892027105312) (lf 6375989323) (lf 6375989323)) (lf 3162395)) (node (node (lf 99516071190675) (lf 98967589650476) (lf 99516071190675) (lf 99516071190675)) (node (lf 12550824083) (lf 6125039683181291503624) (lf 12550824083) (lf 12550824083)) (node (lf 2023623) (lf 936856481612562500) (lf 2023623) (lf 2023623)) (lf 3318163)) (node (node (lf 18143888236557) (lf 116560447045686) (lf 18143888236557) (lf 18143888236557)) (node (lf 1564735) (lf 7231817308207136849932) (lf 1564735) (lf 1564735)) (lf 195719848296484) (lf 1026906483658555403))) (node (node (node (lf 13221568645) (lf 6641530511643681980440) (lf 13221568645) (lf 13221568645)) (node (lf 15369281699) (lf 15302606948) (lf 15369281699) (lf 15369281699)) (node (lf 57729796874311) (lf 720658410730946582) (lf 57729796874311) (lf 57729796874311)) (lf 16712130743)) (node (node (lf 1695903) (lf 6715425576528734748700) (lf 1695903) (lf 1695903)) (node (lf 11879686285) (lf 13959495760) (lf 11879686285) (lf 11879686285)) (node (lf 62127843434569) (lf 792723701350400036) (lf 62127843434569) (lf 62127843434569)) (lf 3309863)) (node (node (lf 30238650343447) (lf 1053965469650518060) (lf 30238650343447) (lf 30238650343447)) (node (lf 1499191) (lf 7010510420318724866056) (lf 1499191) (lf 1499191)) (lf 16711950549) (lf 3482023)) (node (node (lf 1302559) (lf 15705260218) (lf 1302559) (lf 1302559)) (node (lf 175926223028256) (lf 7453250294686092181516) (lf 175926223028256) (lf 175926223028256)) (lf 135805726941351) (lf 954862086109429812))) (node (node (node (lf 1630343) (lf 837768496938385432) (lf 1630343) (lf 1630343)) (node (lf 15503515811) (lf 15705342052) (lf 15503515811) (lf 15503515811)) (node (lf 936859236700815496) (lf 7674737329858134196246) (lf 936859236700815496) (lf 936859236700815496)) (lf 3260675)) (node (node (lf 11879456909) (lf 119859250954268) (lf 11879456909) (lf 11879456909)) (node (lf 16040468655) (lf 5534689829625983565832) (lf 16040468655) (lf 16040468655)) (node (lf 132506252353737) (lf 7453376411968333201450) (lf 132506252353737) (lf 132506252353737)) (lf 3506485)) (node (node (lf 18143619768329) (lf 128655344173108) (lf 18143619768329) (lf 18143619768329)) (node (lf 12416639157) (lf 891813890416492552) (lf 12416639157) (lf 12416639157)) (lf 123710025195679) (lf 116557292929035)) (node (node (lf 12819095707) (lf 14631305280) (lf 12819095707) (lf 12819095707)) (node (lf 14161584323) (lf 8191029990041315360788) (lf 14161584323) (lf 14161584323)) (lf 62129454227529) (lf 900825487650652224)))) (node (node (node (node (lf 286731) (lf 1080980466318344203) (lf 286731) (lf 286731)) (node (lf 123705863938193) (lf 9150620998433449492552) (lf 123705863938193) (lf 123705863938193)) (node (lf 125907840344261) (lf 7305676346494193844244) (lf 125907840344261) (lf 125907840344261)) (lf 132507192058063)) (node (node (lf 81000833945388945089052676) (lf 105563317338136) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 101166882259080) (lf 84671790792716) (lf 101166882259080) (lf 101166882259080)) (node (lf 114912724082885) (lf 6125057710773940551712) (lf 114912724082885) (lf 114912724082885)) (lf 3178773)) (node (node (lf 12013756563) (lf 9150593952646429409308) (lf 12013756563) (lf 12013756563)) (node (lf 16174817457) (lf 7305586267904576503816) (lf 16174817457) (lf 16174817457)) (node (lf 186922681532436) (lf 130854232637544) (lf 186922681532436) (lf 186922681532436)) (lf 3195211)) (node (node (lf 120409073885339) (lf 14631206964) (lf 120409073885339) (lf 120409073885339)) (node (lf 855786745484361882) (lf 7674755336560062316552) (lf 855786745484361882) (lf 855786745484361882)) (lf 15369789635) (lf 10201653272))) (node (node (node (lf 873787397950718084) (lf 1117018060974129252) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 11476983971) (lf 123159530176596) (lf 11476983971) (lf 11476983971)) (node (lf 98531217785703672605851654) (lf 8781541973183208931348) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 132507124760752)) (node (node (lf 385055) (lf 126454038577176) (lf 385055) (lf 385055)) (node (lf 24741897609229) (lf 108861583835156) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449862223) (lf 101165808025632) (lf 7449862223) (lf 7449862223)) (lf 3391773)) (node (node (lf 117108525703317) (lf 12483657772) (lf 117108525703317) (lf 117108525703317)) (node (lf 20669964308) (lf 7231844327605877866504) (lf 20669964308) (lf 20669964308)) (node (lf 1108007568218308758) (lf 8191291226307494019142) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 3514795)) (node (node (lf 1279039888305635348) (lf 119859653853248) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1432179319744348190) (lf 6493974566855176880140) (lf 1432179319744348190) (lf 1432179319744348190)) (lf 15369781412) (lf 10469212171))) (node (node (node (lf 11074183301) (lf 8412417942723020161048) (lf 11074183301) (lf 11074183301)) (node (lf 15369412773) (lf 16107913328) (lf 15369412773) (lf 15369412773)) (node (lf 44535120437257) (lf 7453250300183650320406) (lf 44535120437257) (lf 44535120437257)) (lf 2039929)) (node (node (lf 1140957193) (lf 7822230220953321111580) (lf 1140957193) (lf 1140957193)) (node (lf 3288719403) (lf 5903588682303826657288) (lf 3288719403) (lf 3288719403)) (node (lf 53331750363153) (lf 936838889426518052) (lf 53331750363153) (lf 53331750363153)) (lf 3440941)) (node (node (lf 10256632915856606773254) (lf 126455380754476) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 105015777091763) (lf 7674593206973476683784) (lf 105015777091763) (lf 105015777091763)) (lf 1117015867118911640) (lf 3424633)) (node (node (lf 6375612447) (lf 128658162794596) (lf 6375612447) (lf 6375612447)) (node (lf 106115691389089) (lf 891813890684928012) (lf 106115691389089) (lf 106115691389089)) (lf 1108016365720846502) (lf 1035926879402246196))) (node (node (node (lf 9740205143287027277830) (lf 8412526029114077249560) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 127005875364007) (lf 1080992568865325158) (lf 127005875364007) (lf 127005875364007)) (node (lf 129206509478091) (lf 999881587628425238) (lf 129206509478091) (lf 129206509478091)) (lf 3482023)) (node (node (lf 14026940553) (lf 8412580074508629049372) (lf 14026940553) (lf 14026940553)) (node (lf 12819226791) (lf 6272559592575707807752) (lf 12819226791) (lf 12819226791)) (node (lf 8265082710607389065360) (lf 7674755355251759988778) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 3309887)) (node (node (lf 1261025489527668744) (lf 8265006135112823734324) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 136902151184567) (lf 101164197412872) (lf 136902151184567) (lf 136902151184567)) (lf 14967070879) (lf 774702707851493400)) (node (node (lf 14966841503) (lf 8486529200181396406336) (lf 14966841503) (lf 14966841503)) (node (lf 14161633475) (lf 693635713455046676) (lf 14161633475) (lf 14161633475)) (lf 13282196226605860044872) (lf 12885426187)))) (node (node (node (node (lf 548899) (lf 125358956118027) (lf 548899) (lf 548899)) (node (lf 8264866511433774596240) (lf 131954818023496) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 125908377247941) (lf 792714905257377812) (lf 125908377247941) (lf 125908377247941)) (lf 1080995317913796814)) (node (node (lf 112711552868493) (lf 8412670144302153367576) (lf 112711552868493) (lf 112711552868493)) (node (lf 129205167038635) (lf 93467883945996) (lf 129205167038635) (lf 129205167038635)) (node (lf 114362968260804) (lf 7231871362397781671968) (lf 114362968260804) (lf 114362968260804)) (lf 3227927)) (node (node (lf 29139004465171) (lf 125354795368476) (lf 29139004465171) (lf 29139004465171)) (node (lf 12282405043) (lf 675614717875765256) (lf 12282405043) (lf 12282405043)) (node (lf 14295802005) (lf 909831585313407038) (lf 14295802005) (lf 14295802005)) (lf 3178833)) (node (node (lf 120409073868947) (lf 8855464075059188760628) (lf 120409073868947) (lf 120409073868947)) (node (lf 1532061) (lf 1071931485487693832) (lf 1532061) (lf 1532061)) (lf 15504007331) (lf 102265050595339))) (node (node (node (lf 2483101701) (lf 15436144742) (lf 2483101701) (lf 2483101701)) (node (lf 15235113123) (lf 125358553464916) (lf 15235113123) (lf 15235113123)) (node (lf 15503794375) (lf 1071938082557460500) (lf 15503794375) (lf 15503794375)) (lf 2023635)) (node (node (lf 1187975) (lf 136349643374616) (lf 1187975) (lf 1187975)) (node (lf 1351106279510409228) (lf 107762877497376) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 16040730831) (lf 8191237162221244547104) (lf 16040730831) (lf 16040730831)) (lf 3244321)) (node (node (lf 117110136348821) (lf 1053947877464211500) (lf 117110136348821) (lf 117110136348821)) (node (lf 12148170917) (lf 8191075019440519381000) (lf 12148170917) (lf 12148170917)) (node (lf 1745049) (lf 999913473465630800) (lf 1745049) (lf 1745049)) (lf 3506533)) (node (node (lf 88521223397517) (lf 1080973874214862920) (lf 88521223397517) (lf 88521223397517)) (node (lf 105015911309471) (lf 8191075021639542636556) (lf 105015911309471) (lf 105015911309471)) (lf 61029942616135) (lf 119858310512651))) (node (node (node (lf 1105927) (lf 9150287705672744402968) (lf 1105927) (lf 1105927)) (node (lf 30239724199971) (lf 126458870415456) (lf 30239724199971) (lf 30239724199971)) (node (lf 114912455614661) (lf 936849887629803542) (lf 114912455614661) (lf 114912455614661)) (lf 25233924200)) (node (node (lf 2214731785) (lf 1053941279320604700) (lf 2214731785) (lf 2214731785)) (node (lf 4228243499) (lf 828739306377019400) (lf 4228243499) (lf 4228243499)) (node (lf 123709085573325) (lf 882796793409601574) (lf 123709085573325) (lf 123709085573325)) (lf 3211569)) (node (node (lf 12282175639) (lf 7084369478396991160372) (lf 12282175639) (lf 12282175639)) (node (lf 105015642841255) (lf 7453250292487068925960) (lf 105015642841255) (lf 105015642841255)) (lf 122060489244874) (lf 3539321)) (node (node (lf 4228112407) (lf 1080990366889279590) (lf 4228112407) (lf 4228112407)) (node (lf 106115288670369) (lf 7305766414088694906892) (lf 106115288670369) (lf 106115288670369)) (lf 9076870067985174806694) (lf 12080021515))) (node (node (node (lf 10268844169) (lf 98966247473176) (lf 10268844169) (lf 10268844169)) (node (lf 12416589991) (lf 136354877866086) (lf 12416589991) (lf 12416589991)) (node (lf 129207314800843) (lf 720660609754202138) (lf 129207314800843) (lf 129207314800843)) (lf 3227913)) (node (node (lf 7674638256168252833928) (lf 7822320292945868685340) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 35737416622125) (lf 7305577260705321746440) (lf 35737416622125) (lf 35737416622125)) (node (lf 14698586323) (lf 7674737344151785357360) (lf 14698586323) (lf 14698586323)) (lf 3506497)) (node (node (lf 10805780629) (lf 7822320306140008218676) (lf 10805780629) (lf 10805780629)) (node (lf 12416622745) (lf 855758702970912776) (lf 12416622745) (lf 12416622745)) (lf 193520556818512) (lf 864774700399067160)) (node (node (lf 53330676293661) (lf 126456722931776) (lf 53330676293661) (lf 53330676293661)) (node (lf 42336097181763) (lf 7231844334202947633172) (lf 42336097181763) (lf 42336097181763)) (lf 129207851638955) (lf 1026930675263766600)))) (node (node (node (node (lf 1335429) (lf 1785991) (lf 1335429) (lf 1335429)) (node (lf 8265006124671490523280) (lf 123158993305676) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 8412670172896167502018) (lf 7305766418486741418004) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 1076488969238724782)) (node (node (lf 918828891648401540) (lf 116558433779736) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 837765199746654370) (lf 108861046964236) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 5436465227) (lf 7453250305681208459296) (lf 5436465227) (lf 5436465227)) (lf 3408153)) (node (node (lf 46732801187861) (lf 131951865233436) (lf 46732801187861) (lf 46732801187861)) (node (lf 12550856883) (lf 7305604282303086018568) (lf 12550856883) (lf 12550856883)) (node (lf 1728663) (lf 8191246189211708604484) (lf 1728663) (lf 1728663)) (lf 3424597)) (node (node (lf 981886983818403986) (lf 131953475846196) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1482925) (lf 828744804203675660) (lf 1482925) (lf 1482925)) (lf 1876069) (lf 954848891969896476))) (node (node (node (lf 4630683653) (lf 16107044875) (lf 4630683653) (lf 4630683653)) (node (lf 55528894341157) (lf 15705210964) (lf 55528894341157) (lf 55528894341157)) (node (lf 1646665) (lf 828750302432985110) (lf 1646665) (lf 1646665)) (lf 1728691)) (node (node (lf 1302663) (lf 981879287236100124) (lf 1302663) (lf 1302663)) (node (lf 95119232770189) (lf 11140923430) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040714439) (lf 909815092638990368) (lf 16040714439) (lf 16040714439)) (lf 3162407)) (node (node (lf 7822230220957885309074) (lf 8265096202707324796972) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12416622741) (lf 7453223270889304653832) (lf 12416622741) (lf 12416622741)) (lf 2040009) (lf 3211631)) (node (node (lf 10537361549) (lf 13691732044) (lf 10537361549) (lf 10537361549)) (node (lf 860289795624386718) (lf 6494019602851450667020) (lf 860289795624386718) (lf 860289795624386718)) (lf 131407143526599) (lf 11543085067))) (node (node (node (lf 581639) (lf 7822194189957278826520) (lf 581639) (lf 581639)) (node (lf 10847144907794593103878) (lf 1053968771943546980) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14027399365) (lf 7305793441184017317910) (lf 14027399365) (lf 14027399365)) (lf 3187075)) (node (node (lf 5436088337) (lf 1053942378832248860) (lf 5436088337) (lf 5436088337)) (node (lf 7449600047) (lf 7674476113383164837896) (lf 7449600047) (lf 7449600047)) (node (lf 132505178579145) (lf 8781541983078813581350) (lf 132505178579145) (lf 132505178579145)) (lf 3375413)) (node (node (lf 6715326495144419672198) (lf 918836590645182516) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 9076653869361651925142) (lf 7453277314084833198088) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1826911) (lf 3383707)) (node (node (lf 10805829783) (lf 16644522104) (lf 10805829783) (lf 10805829783)) (node (lf 5033730115) (lf 909804097522712588) (lf 5033730115) (lf 5033730115)) (lf 66528037642343) (lf 14631256075))) (node (node (node (lf 106507) (lf 954865385785163800) (lf 106507) (lf 106507)) (node (lf 11879620745) (lf 76974940848136) (lf 11879620745) (lf 11879620745)) (node (lf 1053962173398221003) (lf 7453250302382673575962) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 3178765)) (node (node (lf 1812127763) (lf 8412670146501176623132) (lf 1812127763) (lf 1812127763)) (node (lf 11215908654132681342992) (lf 666607518621007880) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1728707) (lf 891820490707484740) (lf 1728707) (lf 1728707)) (lf 3211591)) (node (node (lf 1269787) (lf 8855355988668131672116) (lf 1269787) (lf 1269787)) (node (lf 16711622809) (lf 8191237149027105013768) (lf 16711622809) (lf 16711622809)) (lf 193520556703776) (lf 119856969080856)) (node (node (lf 87045020344130017658339344) (lf 116561655005256) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 55531042054213) (lf 720657311219318804) (lf 55531042054213) (lf 55531042054213)) (lf 129207784521898) (lf 13422362635))))) (node (node (node (node (node (lf 286725) (lf 1008922873824018516) (lf 286725) (lf 286725)) (node (lf 106113677910169) (lf 9150611991234194735176) (lf 106113677910169) (lf 106113677910169)) (node (lf 125907840311491) (lf 7305658332095684329492) (lf 125907840311491) (lf 125907840311491)) (lf 132507192090855)) (node (node (lf 42333143965709) (lf 8412580072309605793816) (lf 42333143965709) (lf 42333143965709)) (node (lf 96768164659336) (lf 114358336749576) (lf 96768164659336) (lf 96768164659336)) (node (lf 44535388872717) (lf 7453376403172240179226) (lf 44535388872717) (lf 44535388872717)) (lf 3244303)) (node (node (lf 10403111059) (lf 14631010332) (lf 10403111059) (lf 10403111059)) (node (lf 12953460909) (lf 6493929528659879837704) (lf 12953460909) (lf 12953460909)) (node (lf 22817710148) (lf 108864000032838) (lf 22817710148) (lf 22817710148)) (lf 3408201)) (node (node (lf 120407194837147) (lf 1053958873117524020) (lf 120407194837147) (lf 120407194837147)) (node (lf 105015911276715) (lf 8191246156226359771144) (lf 105015911276715) (lf 105015911276715)) (lf 123709957996704) (lf 1035911486239457304))) (node (node (node (lf 1335443) (lf 15033491552) (lf 1335443) (lf 1335443)) (node (lf 11476967587) (lf 131955086458956) (lf 11476967587) (lf 11476967587)) (node (lf 8412670172896167501956) (lf 7674737328758622568468) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 132507191877809)) (node (node (lf 253963) (lf 8855464059666025971736) (lf 253963) (lf 253963)) (node (lf 1417261) (lf 87970862596116) (lf 1417261) (lf 1417261)) (node (lf 7449731147) (lf 909828290536620064) (lf 7449731147) (lf 7449731147)) (lf 3195163)) (node (node (lf 117108525670547) (lf 119859251085356) (lf 117108525670547) (lf 117108525670547)) (node (lf 6863008549520194945170) (lf 6272613635771236352008) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1630359) (lf 999906876395864132) (lf 1630359) (lf 1630359)) (lf 3408225)) (node (node (lf 15944730714125) (lf 125356540198966) (lf 15944730714125) (lf 15944730714125)) (node (lf 35738356211759) (lf 7305604284502109274124) (lf 35738356211759) (lf 35738356211759)) (lf 1603338648727093284) (lf 1035913685262712860))) (node (node (node (lf 10000375941) (lf 837755302798655512) (lf 10000375941) (lf 10000375941)) (node (lf 125905692565667) (lf 128658297274470) (lf 125905692565667) (lf 125905692565667)) (node (lf 44535120453641) (lf 7305649325995941199894) (lf 44535120453641) (lf 44535120453641)) (lf 2023655)) (node (node (lf 1695919) (lf 837768497206820892) (lf 1695919) (lf 1695919)) (node (lf 11611185293) (lf 5460866824533992112136) (lf 11611185293) (lf 11611185293)) (node (lf 53331750395977) (lf 7674737337554715590692) (lf 53331750395977) (lf 53331750395977)) (lf 3162411)) (node (node (lf 84022336846697872777953286) (lf 123156845821996) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 34638307581975) (lf 7231871349203642138632) (lf 34638307581975) (lf 34638307581975)) (lf 15101239449) (lf 3252619)) (node (node (lf 2214846491) (lf 1786042) (lf 2214846491) (lf 2214846491)) (node (lf 175926222913568) (lf 7674611223571009454092) (lf 175926222913568) (lf 175926222913568)) (lf 131407143297191) (lf 954862082686615563))) (node (node (node (lf 9739988966106397196292) (lf 7084360455804573614104) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12282355879) (lf 9150666049822886068324) (lf 12282355879) (lf 12282355879)) (node (lf 12175202411205714526218) (lf 8191246163922941165590) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 3293443)) (node (node (lf 14026940557) (lf 1116994972639232028) (lf 14026940557) (lf 14026940557)) (node (lf 11745452199) (lf 5682263782215928414216) (lf 11745452199) (lf 11745452199)) (node (lf 132505178546321) (lf 7674737340853250474026) (lf 132505178546321) (lf 132505178546321)) (lf 3522869)) (node (node (lf 18143619751945) (lf 1116994974249844788) (lf 18143619751945) (lf 18143619751945)) (node (lf 101717107974297) (lf 909828288926007304) (lf 101717107974297) (lf 101717107974297)) (lf 15101321423) (lf 123154362793995)) (node (node (lf 14966579355) (lf 8412724209487914467392) (lf 14966579355) (lf 14966579355)) (node (lf 15235326147) (lf 675621314945531924) (lf 15235326147) (lf 15235326147)) (lf 66527500738633) (lf 954868683179196480)))) (node (node (node (node (lf 548875) (lf 1117009264881107028) (lf 548875) (lf 548875)) (node (lf 123708011454621) (lf 126457259802696) (lf 123708011454621) (lf 123708011454621)) (node (lf 112713432342661) (lf 828759098391920660) (lf 112713432342661) (lf 112713432342661)) (lf 132507192058031)) (node (node (lf 81000834017446539126980612) (lf 7822320290746845429784) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1400875) (lf 87970325725196) (lf 1400875) (lf 1400875)) (node (lf 114912724082829) (lf 7305649331493499338784) (lf 114912724082829) (lf 114912724082829)) (lf 3195157)) (node (node (lf 14161240211) (lf 123155772080156) (lf 14161240211) (lf 14161240211)) (node (lf 16174686353) (lf 7453160220494521352200) (lf 16174686353) (lf 16174686353)) (node (lf 186922681532436) (lf 7305793463174249873470) (lf 186922681532436) (lf 186922681532436)) (lf 3260747)) (node (node (lf 102815008776339) (lf 8412724202890844700724) (lf 102815008776339) (lf 102815008776339)) (node (lf 1581243) (lf 909801898499457032) (lf 1581243) (lf 1581243)) (lf 15369789603) (lf 774704900767711243))) (node (node (node (lf 1089541) (lf 15301640203) (lf 1089541) (lf 1089541)) (node (lf 12013854883) (lf 8486529211176512684116) (lf 12013854883) (lf 12013854883)) (node (lf 12027736546106405347334) (lf 909808495569223700) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 132507124760752)) (node (node (lf 647199) (lf 1080992563630833688) (lf 647199) (lf 647199)) (node (lf 26941055082509) (lf 114359276273686) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027448523) (lf 855771897110446112) (lf 14027448523) (lf 14027448523)) (lf 3440925)) (node (node (lf 99516071190661) (lf 7822284272944942678060) (lf 99516071190661) (lf 99516071190661)) (node (lf 169328347742228) (lf 7305631303900850290696) (lf 169328347742228) (lf 169328347742228)) (node (lf 1843413) (lf 936857581124190278) (lf 1843413) (lf 1843413)) (lf 3539297)) (node (node (lf 1279039888305635340) (lf 1035933479894564928) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 106115691372719) (lf 7231844329804901122060) (lf 106115691372719) (lf 106115691372719)) (lf 125909249589412) (lf 810742494416699403))) (node (node (node (lf 13221666949) (lf 8486204919017992585240) (lf 13221666949) (lf 13221666949)) (node (lf 15369281669) (lf 16644784248) (lf 15369281669) (lf 15369281669)) (node (lf 57729259970569) (lf 7305703369191469744150) (lf 57729259970569) (lf 57729259970569)) (lf 25233924200)) (node (node (lf 2214731789) (lf 8264952078723155656732) (lf 2214731789) (lf 2214731789)) (node (lf 3288719399) (lf 6124949611188743929864) (lf 3288719399) (lf 3288719399)) (node (lf 101553310987325458780586000) (lf 7305676356389798494246) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3457325)) (node (node (lf 100615582834835) (lf 15704883244) (lf 100615582834835) (lf 100615582834835)) (node (lf 101717107957911) (lf 747672311913824264) (lf 101717107957911) (lf 101717107957911)) (lf 122610245066955) (lf 3449251)) (node (node (lf 2080595991) (lf 1080989267377651812) (lf 2080595991) (lf 2080595991)) (node (lf 12953526449) (lf 909828289194442764) (lf 12953526449) (lf 12953526449)) (lf 1071983720075411622) (lf 1080962874132037643))) (node (node (node (lf 9731907717) (lf 8486313005409049673752) (lf 9731907717) (lf 9731907717)) (node (lf 8486322024707295297670) (lf 15705358438) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 120410282221763) (lf 7231844337501482516506) (lf 120410282221763) (lf 120410282221763)) (lf 3514795)) (node (node (lf 11879587985) (lf 1053947876390469660) (lf 11879587985) (lf 11879587985)) (node (lf 16040452263) (lf 828743704423596040) (lf 16040452263) (lf 16040452263)) (node (lf 8855446076609906933904) (lf 909828291610361904) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 3350935)) (node (node (lf 84122774184073) (lf 8855301945472603127860) (lf 84122774184073) (lf 84122774184073)) (node (lf 12416639129) (lf 7231979435594699227144) (lf 12416639129) (lf 12416639129)) (lf 1008928926708908190) (lf 810731504870522904)) (node (node (lf 1318945) (lf 1053967670015983680) (lf 1318945) (lf 1318945)) (node (lf 15235375299) (lf 6125039689778361270292) (lf 15235375299) (lf 15235375299)) (lf 131407411962059) (lf 918844284206678088)))) (node (node (node (node (lf 77978150488493595035746308) (lf 131956025982987) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8265006124671624773784) (lf 136352864600136) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 117111747289221) (lf 891813891221798932) (lf 117111747289221) (lf 117111747289221)) (lf 1080995317913796782)) (node (node (lf 112710479093893) (lf 8486457120597125791768) (lf 112710479093893) (lf 112710479093893)) (node (lf 102816082649251) (lf 12349177868) (lf 102816082649251) (lf 102816082649251)) (node (lf 114362968260748) (lf 7305658338692754096160) (lf 114362968260748) (lf 114362968260748)) (lf 3277079)) (node (node (lf 29139004497941) (lf 1053968767111708700) (lf 29139004497941) (lf 29139004497941)) (node (lf 12550840499) (lf 8781325793804024987656) (lf 12550840499) (lf 12550840499)) (node (lf 117112082825364) (lf 936853183077679166) (lf 117112082825364) (lf 117112082825364)) (lf 3244369)) (node (node (lf 837756402579759250) (lf 125356405981236) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1581237) (lf 7305577262904345001996) (lf 1581237) (lf 1581237)) (lf 15772442819) (lf 900805696441352220))) (node (node (node (lf 4630585349) (lf 15435874315) (lf 4630585349) (lf 4630585349)) (node (lf 8338730055520019054755) (lf 1053968770869805140) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15503777987) (lf 828747003898052630) (lf 15503777987) (lf 15503777987)) (lf 2023603)) (node (node (lf 1302673) (lf 6641602571436743295004) (lf 1302673) (lf 1302673)) (node (lf 97318390292645) (lf 108862389141536) (lf 97318390292645) (lf 97318390292645)) (node (lf 13893198023) (lf 882793494874718240) (lf 13893198023) (lf 13893198023)) (lf 3277089)) (node (node (lf 117110136283269) (lf 105564659515436) (lf 117110136283269) (lf 117110136283269)) (node (lf 12148170901) (lf 720650714149552136) (lf 12148170901) (lf 12148170901)) (lf 1843401) (lf 3539301)) (node (node (lf 10805813403) (lf 13423296584) (lf 10805813403) (lf 10805813403)) (node (lf 7084410014100092207262) (lf 720652913172807692) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 61029942616103) (lf 1008900883591462956))) (node (node (node (lf 73735) (lf 85772107743256) (lf 73735) (lf 73735)) (node (lf 56628540137507) (lf 15705309280) (lf 56628540137507) (lf 56628540137507)) (node (lf 13490512069) (lf 999900282413105174) (lf 13490512069) (lf 13490512069)) (lf 16712130745)) (node (node (lf 3288473609) (lf 8855247889082935050268) (lf 3288473609) (lf 3288473609)) (node (lf 7449468971) (lf 7231754255613330292744) (lf 7449468971) (lf 7449468971)) (node (lf 132505178595533) (lf 7453376409769309945894) (lf 132505178595533) (lf 132505178595533)) (lf 3244337)) (node (node (lf 100615985488019) (lf 8264961099116549947444) (lf 100615985488019) (lf 100615985488019)) (node (lf 135802505322663) (lf 7674611221371986198536) (lf 135802505322663) (lf 135802505322663)) (lf 122060489244826) (lf 3187075)) (node (node (lf 6375596055) (lf 15436562534) (lf 6375596055) (lf 6375596055)) (node (lf 869299194036617376) (lf 882782499758440460) (lf 869299194036617376) (lf 869299194036617376)) (lf 62129454243941) (lf 1035927978913873974))) (node (node (node (lf 13490069641) (lf 7084369463003828371480) (lf 13490069641) (lf 13490069641)) (node (lf 11879637129) (lf 16108044400) (lf 11879637129) (lf 11879637129)) (node (lf 129207314768067) (lf 7305649328194964455450) (lf 129207314768067) (lf 129207314768067)) (lf 3260681)) (node (node (lf 1204243) (lf 109961632350236) (lf 1204243) (lf 1204243)) (node (lf 62126769446959) (lf 7453151213295266594824) (lf 62126769446959) (lf 62126769446959)) (node (lf 14295916739) (lf 891809490222497840) (lf 14295916739) (lf 14295916739)) (lf 3522881)) (node (node (lf 12416393365) (lf 8855337974269622157364) (lf 12416393365) (lf 12416393365)) (node (lf 16711622837) (lf 7305793433487435923464) (lf 16711622837) (lf 16711622837)) (lf 193520556818464) (lf 900803497418096664)) (node (node (lf 53328528744465) (lf 15705047104) (lf 53328528744465) (lf 53328528744465)) (node (lf 55530505150531) (lf 7305631310497920057364) (lf 55530505150531) (lf 55530505150531)) (lf 130857656139978) (lf 1117002667811340360)))) (node (node (node (node (lf 1597573) (lf 1026943869403299936) (lf 1597573) (lf 1597573)) (node (lf 1335331) (lf 125358016593996) (lf 1335331) (lf 1335331)) (node (lf 7822338331541218279556) (lf 855765300040679444) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 1974385)) (node (node (lf 918828892453732493) (lf 14630977560) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1053937981860438178) (lf 114358605185036) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 5436465223) (lf 765699904562872352) (lf 5436465223) (lf 5436465223)) (lf 3424537)) (node (node (lf 83417800140907063963435012) (lf 136349911810076) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12282388643) (lf 7453178234893030866952) (lf 12282388643) (lf 12282388643)) (node (lf 1827015) (lf 891820485338775620) (lf 1827015) (lf 1827015)) (lf 3490133)) (node (node (lf 981886983952621714) (lf 136351522422836) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1482909) (lf 7305586270103599759372) (lf 1482909) (lf 1482909)) (lf 57731139018789) (lf 954848888546885643))) (node (node (node (lf 9463472261) (lf 16644104312) (lf 9463472261) (lf 9463472261)) (node (lf 55528894275589) (lf 131955623329876) (lf 55528894275589) (lf 55528894275589)) (node (lf 44535120453701) (lf 7305631311597431685142) (lf 44535120453701) (lf 44535120453701)) (lf 135255098540210)) (node (node (lf 1433735) (lf 8264916049926136627228) (lf 1433735) (lf 1433735)) (node (lf 11611234445) (lf 11812012080) (lf 11611234445) (lf 11611234445)) (node (lf 16040845519) (lf 936836690403262496) (lf 16040845519) (lf 16040845519)) (lf 3211559)) (node (node (lf 7822230218758660702340) (lf 116559775957036) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 101716973625493) (lf 738665112659066888) (lf 101716973625493) (lf 101716973625493)) (lf 1646745) (lf 3285391)) (node (node (lf 10805813389) (lf 1008922877246570580) (lf 10805813389) (lf 10805813389)) (node (lf 1581121) (lf 828755799320117260) (lf 1581121) (lf 1581121)) (lf 131407143526567) (lf 102266661404683))) (node (node (node (lf 1122439) (lf 8264916047727113371672) (lf 1122439) (lf 1122439)) (node (lf 10847144912193109417990) (lf 8855473108646722584676) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 114912455598217) (lf 7674728322658879438870) (lf 114912455598217) (lf 114912455598217)) (lf 3195139)) (node (node (lf 5436219409) (lf 100066027552796) (lf 5436219409) (lf 5436219409)) (node (lf 11879702699) (lf 8190984947447971807240) (lf 11879702699) (lf 11879702699)) (node (lf 132506252353741) (lf 936839988938145830) (lf 132506252353741) (lf 132506252353741)) (lf 3391797)) (node (node (lf 1253401) (lf 954865387664212020) (lf 1253401) (lf 1253401)) (node (lf 9076626847213796245654) (lf 792708308187611144) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 192420910841886) (lf 83571943604235)) (node (node (lf 12819112095) (lf 109964048269376) (lf 12819112095) (lf 12819112095)) (node (lf 5033746499) (lf 6124994653782087483412) (lf 5033746499) (lf 5033746499)) (lf 62129454243913) (lf 125356808634379))) (node (node (node (lf 221195) (lf 119859250921496) (lf 221195) (lf 221195)) (node (lf 12416491657) (lf 81372987424776) (lf 12416491657) (lf 12416491657)) (node (lf 1053962173263995074) (lf 891813891624452122) (lf 1053962173263995074) (lf 1053962173263995074)) (lf 3195149)) (node (node (lf 10134659219) (lf 8486457122796149047324) (lf 10134659219) (lf 10134659219)) (node (lf 11216124826914795126800) (lf 5682272789415183171592) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1728659) (lf 936856486981271620) (lf 1728659) (lf 1728659)) (lf 3227975)) (node (node (lf 10404098780955983101962) (lf 112162266251316) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 9150449853405433594008) (lf 882780300735184904) (lf 9150449853405433594008) (lf 9150449853405433594008)) (lf 15101321425) (lf 1008889888475185176)) (node (node (lf 87046200935750735069642768) (lf 14631370824) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 55531042086981) (lf 6272631656766815633428) (lf 55531042086981) (lf 55531042086981)) (lf 1957999) (lf 954875280248963148))))) (node (node (node (node (node (lf 548869) (lf 1026937272333533268) (lf 548869) (lf 548869)) (node (lf 88521223381137) (lf 125357748158536) (lf 88521223381137) (lf 88521223381137)) (node (lf 125908377182403) (lf 747678908983590932) (lf 125908377182403) (lf 125908377182403)) (lf 132507192090831)) (node (node (lf 42334217805837) (lf 1053947876122034200) (lf 42334217805837) (lf 42334217805837)) (node (lf 101166211170440) (lf 9127657480) (lf 101166211170440) (lf 101166211170440)) (node (lf 1495237412451287052) (lf 7674737332057157451802) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 3260687)) (node (node (lf 12013723795) (lf 8412724189696705167388) (lf 12013723795) (lf 12013723795)) (node (lf 16174686381) (lf 828744803935240200) (lf 16174686381) (lf 16174686381)) (node (lf 22817710100) (lf 111063023288394) (lf 22817710100) (lf 22817710100)) (lf 3424585)) (node (node (lf 102814874558611) (lf 8855392017465150701620) (lf 102814874558611) (lf 102814874558611)) (node (lf 105015911211163) (lf 891787499989942280) (lf 105015911211163) (lf 105015911211163)) (lf 15504023779) (lf 128653061193739))) (node (node (node (lf 1597587) (lf 15033171979) (lf 1597587) (lf 1597587)) (node (lf 12013838499) (lf 136353133035596) (lf 12013838499) (lf 12013838499)) (node (lf 56629748359235) (lf 8191246162823429537812) (lf 56629748359235) (lf 56629748359235)) (lf 16175186128)) (node (node (lf 385035) (lf 125354526933016) (lf 385035) (lf 385035)) (node (lf 26941055131685) (lf 12349243412) (lf 26941055131685) (lf 26941055131685)) (node (lf 6375989319) (lf 936849888300892192) (lf 6375989319) (lf 6375989319)) (lf 3244315)) (node (node (lf 117110136283283) (lf 128655344107564) (lf 117110136283283) (lf 117110136283283)) (node (lf 1482805) (lf 828750301493461000) (lf 1482805) (lf 1482805)) (node (lf 2023575) (lf 1071964470836527172) (lf 2023575) (lf 2023575)) (lf 3440993)) (node (node (lf 18143888187405) (lf 900825491073204288) (lf 18143888187405) (lf 18143888187405)) (node (lf 35738356211743) (lf 7453178237092054122508) (lf 35738356211743) (lf 35738356211743)) (lf 125909316706469) (lf 1080949679992307723))) (node (node (node (lf 11074117765) (lf 7084252369413516525592) (lf 11074117765) (lf 11074117765)) (node (lf 15369347237) (lf 15436824678) (lf 15369347237) (lf 15369347237)) (node (lf 57729259986953) (lf 7305658333195195957270) (lf 57729259986953) (lf 57729259986953)) (lf 16577781943)) (node (node (lf 927837191354318982) (lf 7084360458003596869660) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 792728653582860428) (lf 5534653800828964536328) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 62128917192781) (lf 8191246171619522560036) (lf 62128917192781) (lf 62128917192781)) (lf 3195179)) (node (node (lf 10256524826167014998022) (lf 125355869110316) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 170428463505446) (lf 7305658325498614562824) (lf 170428463505446) (lf 170428463505446)) (lf 16711852233) (lf 3375481)) (node (node (lf 2214846487) (lf 15033909344) (lf 2214846487) (lf 2214846487)) (node (lf 12953575609) (lf 765688909446594572) (lf 12953575609) (lf 12953575609)) (lf 135805189808295) (lf 119858848129076))) (node (node (node (lf 79791760533807327459983364) (lf 7379508360984463310872) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 15503581351) (lf 131956697071716) (lf 15503581351) (lf 15503581351)) (node (lf 113813212455107) (lf 891795196571336726) (lf 113813212455107) (lf 113813212455107)) (lf 3318163)) (node (node (lf 10805715081) (lf 12483526684) (lf 10805715081) (lf 10805715081)) (node (lf 12819226795) (lf 5903624711100845686792) (lf 12819226795) (lf 12819226795)) (node (lf 132506252353681) (lf 891806191687614506) (lf 132506252353681) (lf 132506252353681)) (lf 3359031)) (node (node (lf 1261025489527685140) (lf 12483723316) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 12953526455) (lf 936849886690279432) (lf 12953526455) (lf 12953526455)) (lf 15101321375) (lf 126452897726475)) (node (node (lf 12819095703) (lf 9150593972437638709312) (lf 12819095703) (lf 12819095703)) (node (lf 13624729795) (lf 7231817312605183361044) (lf 13624729795) (lf 13624729795)) (lf 66528037642313) (lf 1035933476472012864)))) (node (node (node (node (lf 286739) (lf 14228185172) (lf 286739) (lf 286739)) (node (lf 123708011454617) (lf 15705112648) (lf 123708011454617) (lf 123708011454617)) (node (lf 125908377215173) (lf 7231916391796985692180) (lf 125908377215173) (lf 125908377215173)) (lf 131407411994831)) (node (node (lf 112709673787525) (lf 109961363914776) (lf 112709673787525) (lf 112709673787525)) (node (lf 10994466657705893576714) (lf 90169349013516) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 112713566560397) (lf 7674584212968361459744) (lf 112713566560397) (lf 112713566560397)) (lf 3162391)) (node (node (lf 7748434236364146507923) (lf 8486529180390187106332) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 132504104607889) (lf 7674521149379438624776) (lf 132504104607889) (lf 132504104607889)) (node (lf 14295916741) (lf 7674737351848366751806) (lf 14295916741) (lf 14295916741)) (lf 3293515)) (node (node (lf 120407194820755) (lf 123157382692916) (lf 120407194820755) (lf 120407194820755)) (node (lf 1532085) (lf 936823496263729160) (lf 1532085) (lf 1532085)) (lf 15772475619) (lf 810733703893778460))) (node (node (node (lf 872488965) (lf 128658296594534) (lf 872488965) (lf 872488965)) (node (lf 15235080355) (lf 1053967671358160980) (lf 15235080355) (lf 15235080355)) (node (lf 12027736546106338197510) (lf 936830093333495828) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 16174940336)) (node (node (lf 647215) (lf 15704719384) (lf 647215) (lf 647215)) (node (lf 1351106279510458380) (lf 108861986488346) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 14027448519) (lf 7305793446681575456800) (lf 14027448519) (lf 14027448519)) (lf 3490077)) (node (node (lf 117110136316053) (lf 981890283426283564) (lf 117110136316053) (lf 117110136316053)) (node (lf 169328347742228) (lf 7453205256490795139080) (lf 169328347742228) (lf 169328347742228)) (node (lf 1745097) (lf 999907975907491910) (lf 1745097) (lf 1745097)) (lf 3391845)) (node (node (lf 1279038238836817932) (lf 12886425664) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 106115691372703) (lf 7305631306099873546252) (lf 106115691372703) (lf 106115691372703)) (lf 15369535652) (lf 102266124468235))) (node (node (node (lf 13221798021) (lf 1053928084912439320) (lf 13221798021) (lf 13221798021)) (node (lf 8412526040113556504708) (lf 125359358771296) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729796874249) (lf 882806692101259286) (lf 57729796874249) (lf 57729796874249)) (lf 25233924200)) (node (node (lf 3288473613) (lf 8412526031313100505116) (lf 3288473613) (lf 3288473613)) (node (lf 4228259887) (lf 6272523563778688778248) (lf 4228259887) (lf 4228259887)) (node (lf 101553901283135817486237712) (lf 101166210678822) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 3522861)) (node (node (lf 10268893331) (lf 131952938975276) (lf 10268893331) (lf 10268893331)) (node (lf 135802505339063) (lf 7231889363602151653384) (lf 135802505339063) (lf 135802505339063)) (lf 122610245001371) (lf 3473785)) (node (node (lf 4228112411) (lf 15302344804) (lf 4228112411) (lf 4228112411)) (node (lf 12953526433) (lf 999900281742016524) (lf 12953526433) (lf 12953526433)) (lf 1108012517094375590) (lf 1116991672695062580))) (node (node (node (lf 10268778629) (lf 1053941279052169240) (lf 10268778629) (lf 10268778629)) (node (lf 11879637157) (lf 9150666050922397696102) (lf 11879637157) (lf 11879637157)) (node (lf 129206375243971) (lf 7305631313796454940698) (lf 129206375243971) (lf 129206375243971)) (lf 3178761)) (node (node (lf 14027071633) (lf 9150449837458353291292) (lf 14027071633) (lf 14027071633)) (node (lf 16040583343) (lf 7010429355525432049672) (lf 16040583343) (lf 16040583343)) (node (lf 8855446076609772716176) (lf 101166881767472) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 3408193)) (node (node (lf 88520954929289) (lf 105565196386356) (lf 88520954929289) (lf 88520954929289)) (node (lf 16711622839) (lf 7305766411889671651336) (lf 16711622839) (lf 16711622839)) (lf 1843297) (lf 819738704125280280)) (node (node (lf 35736342732825) (lf 125357211287616) (lf 35736342732825) (lf 35736342732825)) (node (lf 8338874188302428700867) (lf 6493974571253223391252) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 131407411962027) (lf 954873081225707592)))) (node (node (node (node (lf 1106053) (lf 136354072682616) (lf 1106053) (lf 1106053)) (node (lf 8265006124671624773776) (lf 116561923440716) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 125907840311429) (lf 936849887495585812) (lf 125907840311429) (lf 125907840311429)) (lf 1080995317913600174)) (node (node (lf 774704907479523460) (lf 1053958871238475800) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 129205167055019) (lf 104463000387596) (lf 129205167055019) (lf 129205167055019)) (node (lf 112713499443340) (lf 7674593220167616217120) (lf 112713499443340) (lf 112713499443340)) (lf 3293463)) (node (node (lf 46731190542357) (lf 126454307012636) (lf 46731190542357) (lf 46731190542357)) (node (lf 12148170915) (lf 5903651732698609958920) (lf 12148170915) (lf 12148170915)) (node (lf 1827027) (lf 7453376426261984362564) (lf 1827027) (lf 1827027)) (lf 3342673)) (node (node (lf 981871590655615122) (lf 126455917625396) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1581229) (lf 666609717644263436) (lf 1581229) (lf 1581229)) (lf 15772442787) (lf 918820094950866972))) (node (node (node (lf 1409392645) (lf 1917063) (lf 1409392645) (lf 1409392645)) (node (lf 1351717) (lf 126458065109076) (lf 1351717) (lf 1351717)) (node (lf 15503843527) (lf 7305604289999667413014) (lf 15503843527) (lf 15503843527)) (lf 1859795)) (node (node (lf 1433745) (lf 7084324429206577840156) (lf 1433745) (lf 1433745)) (node (lf 97318390292621) (lf 114359947362336) (lf 97318390292621) (lf 97318390292621)) (node (lf 14966972619) (lf 7674737335355692335136) (lf 14966972619) (lf 14966972619)) (lf 3178789)) (node (node (lf 6641530511650192507012) (lf 109962706092076) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 99517816152213) (lf 7231862342004387381256) (lf 99517816152213) (lf 99517816152213)) (lf 2040033) (lf 3178857)) (node (node (lf 86322065875085) (lf 1080976073238118476) (lf 86322065875085) (lf 86322065875085)) (node (lf 864796144299262110) (lf 738667311682322444) (lf 864796144299262110) (lf 864796144299262110)) (lf 57731273252903) (lf 128654403534855))) (node (node (node (lf 188423) (lf 6641602569237720039448) (lf 188423) (lf 188423)) (node (lf 56628540203047) (lf 131956428636256) (lf 56628540203047) (lf 56628540203047)) (node (lf 14027399367) (lf 101165136936982) (lf 14027399367) (lf 14027399367)) (lf 16712122552)) (node (node (lf 5435957257) (lf 98966515908636) (lf 5435957257) (lf 5435957257)) (node (lf 4228243495) (lf 7305541231908302716936) (lf 4228243495) (lf 4228243495)) (node (lf 132505178595529) (lf 7674737338654227218470) (lf 132505178595529) (lf 132505178595529)) (lf 3260721)) (node (node (lf 12282159251) (lf 8855256909476329340980) (lf 12282159251) (lf 12282159251)) (node (lf 7010591510958326464662) (lf 7231916385199915925512) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 122060489179290) (lf 3219847)) (node (node (lf 6375858207) (lf 1917114) (lf 6375858207) (lf 6375858207)) (node (lf 1597507) (lf 7674737324360576057356) (lf 1597507) (lf 1597507)) (lf 66527500755045) (lf 116560715481099))) (node (node (node (lf 13490135177) (lf 100065759117336) (lf 13490135177) (lf 13490135177)) (node (lf 12416508041) (lf 16644915320) (lf 12416508041) (lf 12416508041)) (node (lf 981897982156300482) (lf 7305658335394219212826) (lf 981897982156300482) (lf 981897982156300482)) (lf 3293449)) (node (node (lf 1543675923) (lf 981896879422406684) (lf 1543675923) (lf 1543675923)) (node (lf 35737416605713) (lf 7674512142180183867400) (lf 35737416605713) (lf 35737416605713)) (node (lf 14295916691) (lf 909823888732012592) (lf 14295916691) (lf 14295916691)) (lf 3547567)) (node (node (lf 12416458905) (lf 109963242962996) (lf 12416458905) (lf 12416458905)) (node (lf 12953526425) (lf 7453367386077380771848) (lf 12953526425) (lf 12953526425)) (lf 1585320401457250336) (lf 918817895927611416)) (node (node (lf 53330676293657) (lf 136352327729216) (lf 53330676293657) (lf 53330676293657)) (node (lf 46734412161093) (lf 7674566191972782178324) (lf 46734412161093) (lf 46734412161093)) (lf 130857656139946) (lf 13422362631)))) (node (node (node (node (lf 1204359) (lf 1026943867054456843) (lf 1204359) (lf 1204359)) (node (lf 2617548835) (lf 1053968770332934220) (lf 2617548835) (lf 2617548835)) (node (lf 8412634141899923931268) (lf 7305793440084505690132) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1657386792662138960)) (node (node (lf 918828892453707908) (lf 8412724187497681911832) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1053944579064430763) (lf 122055186694156) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 6376005711) (lf 792721502327144480) (lf 6376005711) (lf 6376005711)) (lf 3490073)) (node (node (lf 83418980732527781374738436) (lf 7527082324569524437036) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12282388627) (lf 7674539163777948139528) (lf 12282388627) (lf 12282388627)) (node (lf 2023647) (lf 8781541999571487998020) (lf 2023647) (lf 2023647)) (lf 3539285)) (node (node (lf 1286173) (lf 12483739702) (lf 1286173) (lf 1286173)) (node (lf 1417373) (lf 675616916899020812) (lf 1417373) (lf 1417373)) (lf 195720049893444) (lf 119857236639755))) (node (node (node (lf 10000343173) (lf 16643981323) (lf 10000343173) (lf 10000343173)) (node (lf 10773348927598900822020) (lf 136353669906516) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 57729259987013) (lf 7674566193072293806102) (lf 57729259987013) (lf 57729259987013)) (lf 16712130791)) (node (node (lf 1695879) (lf 1053936881274028060) (lf 1695879) (lf 1695879)) (node (lf 11879686309) (lf 1507432) (lf 11879686309) (lf 11879686309)) (node (lf 1712209) (lf 7305658340891777351716) (lf 1712209) (lf 1712209)) (lf 3227943)) (node (node (lf 7822230220957683957892) (lf 1008926174841929772) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12148056213) (lf 6494001586253917896712) (lf 12148056213) (lf 12148056213)) (lf 2039961) (lf 3309935)) (node (node (lf 10537312397) (lf 14228602964) (lf 10537312397) (lf 10537312397)) (node (lf 35738356162593) (lf 7010528436916257636364) (lf 35738356162593) (lf 35738356162593)) (lf 127008828350631) (lf 900818890580885556))) (node (node (node (lf 1237127) (lf 1053936881005592600) (lf 1237127) (lf 1237127)) (node (lf 88859811120685952352403462) (lf 9150621013826612281444) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13490495625) (lf 8191237156723686408214) (lf 13490495625) (lf 13490495625)) (lf 3227907)) (node (node (lf 9731940489) (lf 864793393506025500) (lf 9731940489) (lf 9731940489)) (node (lf 11879702695) (lf 630578721601978376) (lf 11879702695) (lf 11879702695)) (node (lf 123709085556881) (lf 792726999885283370) (lf 123709085556881) (lf 123709085556881)) (lf 3424565)) (node (node (lf 18143619768341) (lf 119859251150900) (lf 18143619768341) (lf 18143619768341)) (node (lf 9076653869361651826838) (lf 855785093397463048) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 15101321435) (lf 85770966892555)) (node (node (lf 14966595743) (lf 112163071557696) (lf 14966595743) (lf 14966595743)) (node (lf 13356277955) (lf 828744804740546580) (lf 13356277955) (lf 13356277955)) (lf 66527500755017) (lf 1523719))) (node (node (node (lf 352267) (lf 1035930179077980184) (lf 352267) (lf 352267)) (node (lf 12416589961) (lf 87970057289736) (lf 12416589961) (lf 12416589961)) (node (lf 1053962173398212802) (lf 909828290133966874) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 3244301)) (node (node (lf 10403094675) (lf 1053958871506911260) (lf 10403094675) (lf 10403094675)) (node (lf 12953460911) (lf 5903633718300100444168) (lf 12953460911) (lf 12953460911)) (node (lf 14698569923) (lf 107764488405060) (lf 14698569923) (lf 14698569923)) (lf 3260743)) (node (node (lf 10404098780955983101962) (lf 8265096207105371308084) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 12819325083) (lf 8781532959386884407304) (lf 12819325083) (lf 12819325083)) (lf 15101321377) (lf 1008889885857349643)) (node (node (lf 87046201075363972919787536) (lf 123158724870216) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 55530505150469) (lf 6493992585651732906004) (lf 55530505150469) (lf 55530505150469)) (lf 62129856897071) (lf 954875276826345483))))) (node (node (node (node (node (lf 155659) (lf 1035944471588290644) (lf 155659) (lf 155659)) (node (lf 106113677893785) (lf 8855473093253559795784) (lf 106113677893785) (lf 106113677893785)) (node (lf 117111747322053) (lf 6494019607249497178132) (lf 117111747322053) (lf 117111747322053)) (lf 132507192090799)) (node (node (lf 80999653353768227677749252) (lf 9150449835259330035736) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 101166882275464) (lf 81373255860236) (lf 101166882275464) (lf 101166882275464)) (node (lf 1495239061920055308) (lf 936833391868379162) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 3293455)) (node (node (lf 14161207443) (lf 1053965468576776220) (lf 14161207443) (lf 14161207443)) (node (lf 12953460881) (lf 7231799291609604079624) (lf 12953460881) (lf 12953460881)) (node (lf 186922681532436) (lf 114361558171728) (lf 186922681532436) (lf 186922681532436)) (lf 3162443)) (node (node (lf 120407060603027) (lf 116560312827956) (lf 120407060603027) (lf 120407060603027)) (node (lf 102816351084699) (lf 8781541966586139164680) (lf 102816351084699) (lf 102816351084699)) (lf 15772459235) (lf 1116976279532273688))) (node (node (node (lf 1597603) (lf 1035953267681312868) (lf 1597603) (lf 1597603)) (node (lf 15235063971) (lf 14631469140) (lf 15235063971) (lf 15235063971)) (node (lf 12027628456416746422278) (lf 891794097059708948) (lf 12027628456416746422278) (lf 12027628456416746422278)) (lf 16175186096)) (node (node (lf 647179) (lf 1053968766843273240) (lf 647179) (lf 647179)) (node (lf 26941055131661) (lf 107762072190996) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449731143) (lf 999900283084193824) (lf 7449731143) (lf 7449731143)) (lf 3277083)) (node (node (lf 86321931657349) (lf 1116994973712973868) (lf 86321931657349) (lf 86321931657349)) (node (lf 20669964324) (lf 7010483398720960593928) (lf 20669964324) (lf 20669964324)) (node (lf 14161600663) (lf 909835983359918150) (lf 14161600663) (lf 14161600663)) (lf 3490145)) (node (node (lf 10477894764999764770828) (lf 954868686601748544) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 11732417495893667069982) (lf 6272613637970259607564) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 15369781444) (lf 1116978478555529244))) (node (node (node (lf 13221601413) (lf 7379400274593406222360) (lf 13221601413) (lf 13221601413)) (node (lf 12148056197) (lf 1917146) (lf 12148056197) (lf 12148056197)) (node (lf 57729796874309) (lf 7305676347593705472022) (lf 57729796874309) (lf 57729796874309)) (lf 2023607)) (node (node (lf 1187857) (lf 7379508363183486566428) (lf 1187857) (lf 1187857)) (node (lf 1433647) (lf 5682227753418909384712) (lf 1433647) (lf 1433647)) (node (lf 62128917192777) (lf 891802893152731172) (lf 62128917192777) (lf 62128917192777)) (lf 3391789)) (node (node (lf 10256632915856673923078) (lf 1053968768185450540) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 170427993604118) (lf 7453232278088559411208) (lf 170427993604118) (lf 170427993604118)) (lf 14295834777) (lf 3408249)) (node (node (lf 4228128799) (lf 1035953271103864932) (lf 4228128799) (lf 4228128799)) (node (lf 12953575601) (lf 792710507210866700) (lf 12953575601) (lf 12953575601)) (lf 1108016365720846534) (lf 119858847449099))) (node (node (node (lf 9740205138888510980100) (lf 8264952076524132401176) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 15503646887) (lf 136354743648356) (lf 15503646887) (lf 15503646887)) (node (lf 120410416455883) (lf 936831192845123606) (lf 120410416455883) (lf 120410416455883)) (lf 3449251)) (node (node (lf 11879456905) (lf 7822284264148849655836) (lf 11879456905) (lf 11879456905)) (node (lf 16040452267) (lf 6124985639985762959368) (lf 16040452267) (lf 16040452267)) (node (lf 8855446076609906966728) (lf 8781541985277836836906) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 3244351)) (node (node (lf 1261025489527685128) (lf 7822284277342989189172) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 106115288719513) (lf 999900281473581064) (lf 106115288719513) (lf 106115288719513)) (lf 14967070927) (lf 702645113813434392)) (node (node (lf 14966579351) (lf 123158187999296) (lf 14966579351) (lf 14966579351)) (node (lf 15235342531) (lf 7305604288900155785236) (lf 15235342531) (lf 15235342531)) (lf 13282160193960349040712) (lf 12886007872)))) (node (node (node (node (lf 548883) (lf 14227767307) (lf 548883) (lf 548883)) (node (lf 7084274890716363292816) (lf 9150666034429723279432) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 125907571875973) (lf 7305703368091958116372) (lf 125907571875973) (lf 125907571875973)) (lf 131407411994799)) (node (node (lf 112710479126669) (lf 981896879153971224) (lf 112710479126669) (lf 112710479126669)) (node (lf 1342097980609806346) (lf 91268860657676) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 114912724033677) (lf 738678306798600224) (lf 114912724033677) (lf 114912724033677)) (lf 3211543)) (node (node (lf 1220629) (lf 1053967667600064540) (lf 1220629) (lf 1220629)) (node (lf 8855301943827497320592) (lf 8191029983444245594120) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 14295916693) (lf 891817186803892286) (lf 14295916693) (lf 14295916693)) (lf 3391821)) (node (node (lf 120409073901723) (lf 8486529193584326639668) (lf 120409073901723) (lf 120409073901723)) (node (lf 1532077) (lf 999873891047030792) (lf 1532077) (lf 1532077)) (lf 15504007363) (lf 819740903148535836))) (node (node (node (lf 1409359877) (lf 1117019160485757030) (lf 1409359877) (lf 1409359877)) (node (lf 12013887651) (lf 8855464092651374805076) (lf 12013887651) (lf 12013887651)) (node (lf 127007486189767) (lf 999880488116797460) (lf 127007486189767) (lf 127007486189767)) (lf 2023651)) (node (node (lf 81605370723245044590002182) (lf 131951596797976) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1351104630041640972) (lf 12349341728) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 14966989007) (lf 7674728328156437577760) (lf 14966989007) (lf 14966989007)) (lf 3211553)) (node (node (lf 117108525670533) (lf 8265006130714777223212) (lf 117108525670533) (lf 117108525670533)) (node (lf 12416622771) (lf 7674566185375712411656) (lf 12416622771) (lf 12416622771)) (node (lf 2040021) (lf 1071965570348154950) (lf 2040021) (lf 2040021)) (lf 3457381)) (node (node (lf 1279039888305586188) (lf 918844287629230152) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 105015911309487) (lf 7674566187574735667212) (lf 105015911309487) (lf 105015911309487)) (lf 1892455) (lf 954857684640038923))) (node (node (node (lf 7231862348606289805445) (lf 8855139800492854706200) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1368103) (lf 1053968771675111520) (lf 1368103) (lf 1368103)) (node (lf 12101532530700077006856) (lf 891813891356016662) (lf 12101532530700077006856) (lf 12101532530700077006856)) (lf 3080313)) (node (node (lf 5435957261) (lf 8486313007608072929308) (lf 5435957261) (lf 5435957261)) (node (lf 3154468903) (lf 6493884492663606050824) (lf 3154468903) (lf 3154468903)) (node (lf 101553901350691461298454544) (lf 7305793449980110340134) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 3178801)) (node (node (lf 100615985504407) (lf 136350985551916) (lf 100615985504407) (lf 100615985504407)) (node (lf 135802102669463) (lf 7305676339897124077576) (lf 135802102669463) (lf 135802102669463)) (lf 120410684874907) (lf 3506553)) (node (node (lf 6375596059) (lf 128658297012326) (lf 6375596059) (lf 6375596059)) (node (lf 12953460897) (lf 101164465848332) (lf 12953460897) (lf 12953460897)) (lf 1108016365720617126) (lf 12080701492))) (node (node (node (lf 13490004101) (lf 8855247886883911794712) (lf 13490004101) (lf 13490004101)) (node (lf 12416508069) (lf 131956831289446) (lf 12416508069) (lf 12416508069)) (node (lf 129207314784459) (lf 7674566195271317061658) (lf 129207314784459) (lf 129207314784459)) (lf 3211529)) (node (node (lf 14027202705) (lf 105563585773596) (lf 14027202705) (lf 14027202705)) (node (lf 1450033) (lf 7231790284410349322248) (lf 1450033) (lf 1450033)) (node (lf 1745107) (lf 882802290967740464) (lf 1745107) (lf 1745107)) (lf 3440961)) (node (node (lf 12416393367) (lf 7527172400960118521908) (lf 12416393367) (lf 12416393367)) (node (lf 12953526453) (lf 7674701293364533772296) (lf 12953526453) (lf 12953526453)) (lf 53332689952801) (lf 102264783036440)) (node (node (lf 53328528777241) (lf 1053968769527627840) (lf 53328528777241) (lf 53328528777241)) (node (lf 1613893) (lf 828750302298767380) (lf 1613893) (lf 1613893)) (lf 131407411765419) (lf 1008916276754251848)))) (node (node (node (node (lf 1204357) (lf 1785863) (lf 1204357) (lf 1204357)) (node (lf 8265006124671624741008) (lf 14631403596) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 125908377182341) (lf 101165002719252) (lf 125908377182341) (lf 125908377182341)) (lf 1080995317645164718)) (node (node (lf 918820095555379332) (lf 8855392002071987912728) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 129205167022243) (lf 107761535320076) (lf 129205167022243) (lf 129205167022243)) (node (lf 114362968211596) (lf 747685506053357600) (lf 114362968211596) (lf 114362968211596)) (lf 3326231)) (node (node (lf 46732801155093) (lf 15704752156) (lf 46732801155093) (lf 46732801155093)) (node (lf 12148170899) (lf 828747002958528520) (lf 12148170899) (lf 12148170899)) (node (lf 1728711) (lf 7674737355146901635140) (lf 1728711) (lf 1728711)) (lf 3391829)) (node (node (lf 981886983952629915) (lf 15704948788) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1581213) (lf 6272568601973985820684) (lf 1581213) (lf 1581213)) (lf 8634112179769926238370) (lf 918820090991050763))) (node (node (node (lf 4630618117) (lf 1916939) (lf 4630618117) (lf 4630618117)) (node (lf 55528894275619) (lf 1080992567657365588) (lf 55528894275619) (lf 55528894275619)) (node (lf 8486430125394151096454) (lf 6125039690877872898070) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1859763)) (node (node (lf 1695889) (lf 7822194192156302082076) (lf 1695889) (lf 1695889)) (node (lf 11611234469) (lf 10738270240) (lf 11611234469) (lf 11611234469)) (node (lf 16040714443) (lf 891800694129475616) (lf 16040714443) (lf 16040714443)) (lf 3195173)) (node (node (lf 7822122132367603810436) (lf 112161729380396) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12416622757) (lf 7305649318299359805448) (lf 12416622757) (lf 12416622757)) (lf 1843353) (lf 3342697)) (node (node (lf 10537361557) (lf 1117004870257147980) (lf 10537361557) (lf 10537361557)) (node (lf 864796144030826654) (lf 7305658327697637818380) (lf 864796144030826654) (lf 864796144030826654)) (lf 61029808136231) (lf 1116987274648551468))) (node (node (node (lf 319495) (lf 7084324427007554584600) (lf 319495) (lf 319495)) (node (lf 10846928735012479320070) (lf 136354475212896) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 114912455614601) (lf 7305766419586253045782) (lf 114912455614601) (lf 114912455614601)) (lf 3162371)) (node (node (lf 3288604689) (lf 7084369465202851627036) (lf 3288604689) (lf 3288604689)) (node (lf 7449468967) (lf 7453115184498247565320) (lf 7449468967) (lf 7449468967)) (node (lf 132506252353743) (lf 891803992664358950) (lf 132506252353743) (lf 132506252353743)) (lf 3309873)) (node (node (lf 12282224791) (lf 864793395116638260) (lf 12282224791) (lf 12282224791)) (node (lf 9076653869361651925158) (lf 7305703361494888349704) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 120410617757850) (lf 3416479)) (node (node (lf 10805829787) (lf 16107651184) (lf 10805829787) (lf 10805829787)) (node (lf 4765294659) (lf 891789699013197836) (lf 4765294659) (lf 4765294659)) (lf 57731273498697) (lf 14631256071))) (node (node (node (lf 7379382255801213173892) (lf 864793393237590040) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 12416589989) (lf 136355548954736) (lf 12416589989) (lf 12416589989)) (node (lf 1053955576194228418) (lf 7305676349792728727578) (lf 1053955576194228418) (lf 1053955576194228418)) (lf 3326217)) (node (node (lf 1812111379) (lf 112160655638556) (lf 1812111379) (lf 1812111379)) (node (lf 62126769446957) (lf 8191020976244990836744) (lf 62126769446957) (lf 62126769446957)) (node (lf 1794259) (lf 909831590682116158) (lf 1794259) (lf 1794259)) (lf 3162439)) (node (node (lf 6789122479188201341064) (lf 981896881033019444) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 16711688377) (lf 7674728314962298044424) (lf 16711688377) (lf 16711688377)) (lf 1585320401457250336) (lf 954846692946640920)) (node (node (lf 53330676293649) (lf 112163608428616) (lf 53330676293649) (lf 53330676293649)) (node (lf 55530505183301) (lf 8191075026037589147668) (lf 55530505183301) (lf 55530505183301)) (lf 130857655943338) (lf 13422878792)))) (node (node (node (node (lf 1335431) (lf 1035951068658057312) (lf 1335431) (lf 1335431)) (node (lf 2886000675) (lf 126457528238156) (lf 2886000675) (lf 2886000675)) (node (lf 8412670170696942895236) (lf 882786897804951572) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1657386792662138928)) (node (node (lf 139275) (lf 9150593950447406153752) (lf 139275) (lf 139275)) (node (lf 1053944578930204834) (lf 9396092940) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 5302214727) (lf 882806692772347936) (lf 5302214727) (lf 5302214727)) (lf 3522841)) (node (node (lf 86321931657363) (lf 7822230229749414133804) (lf 86321931657363) (lf 86321931657363)) (node (lf 12550824099) (lf 693629116385280008) (lf 12550824099) (lf 12550824099)) (node (lf 1826967) (lf 8191291225207982391364) (lf 1826967) (lf 1826967)) (lf 3277151)) (node (node (lf 18143888236565) (lf 7822284278442500816950) (lf 18143888236565) (lf 18143888236565)) (node (lf 864793395117523100) (lf 6272586616372495335436) (lf 864793395117523100) (lf 864793395117523100)) (lf 195720049893412) (lf 1008892087498440732))) (node (node (node (lf 11074084997) (lf 6346382606463792283672) (lf 11074084997) (lf 11074084997)) (node (lf 12148056227) (lf 15034171488) (lf 12148056227) (lf 12148056227)) (node (lf 40136939708425) (lf 8191075027137100775446) (lf 40136939708425) (lf 40136939708425)) (lf 2040055)) (node (node (lf 1433759) (lf 94568469331996) (lf 1433759) (lf 1433759)) (node (lf 97318390243469) (lf 114362363281476) (lf 97318390243469) (lf 97318390243469)) (node (lf 53331750412361) (lf 765702103586127908) (lf 53331750412361) (lf 53331750412361)) (lf 3260711)) (node (node (lf 7822230220957885309060) (lf 14631141420) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 828761849185206420) (lf 828753600028393480) (lf 828761849185206420) (lf 828761849185206420)) (lf 15101239497) (lf 3457393)) (node (node (lf 720662262378037388) (lf 123159933567072) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 175926223028272) (lf 7305676342096147333132) (lf 175926223028272) (lf 175926223028272)) (lf 135805726941383) (lf 918833285130780683))) (node (node (node (lf 1368199) (lf 94568200896536) (lf 1368199) (lf 1368199)) (node (lf 12282290339) (lf 126459138850916) (lf 12282290339) (lf 12282290339)) (node (lf 14027399305) (lf 882787997316579350) (lf 14027399305) (lf 14027399305)) (lf 3252619)) (node (node (lf 10805715085) (lf 954865386053599260) (lf 10805715085) (lf 10805715085)) (node (lf 12819243183) (lf 8781280757807751200776) (lf 12819243183) (lf 12819243183)) (node (lf 132505178579089) (lf 101166479114282) (lf 132505178579089) (lf 132505178579089)) (lf 3473717)) (node (node (lf 13745439023113) (lf 1008908583192756276) (lf 13745439023113) (lf 13745439023113)) (node (lf 9076653868811560468630) (lf 882806691161735176) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 123710025195727) (lf 100064618266635)) (node (node (lf 10671579287) (lf 116561118134336) (lf 10671579287) (lf 10671579287)) (node (lf 13624713411) (lf 7305586274501646270484) (lf 13624713411) (lf 13624713411)) (lf 66528037642341) (lf 1523723))) (node (node (node (lf 614411) (lf 12483493912) (lf 614411) (lf 614411)) (node (lf 828759099600830600) (lf 12349145096) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1679437) (lf 999900282681540634) (lf 1679437) (lf 1679437)) (lf 3162383)) (node (node (lf 12013707411) (lf 8855392004271011168284) (lf 12013707411) (lf 12013707411)) (node (lf 16174686383) (lf 6051207670890045292552) (lf 16174686383) (lf 16174686383)) (node (lf 14698569875) (lf 936857586492899398) (lf 14698569875) (lf 14698569875)) (lf 3293511)) (node (node (lf 1270031589404983306) (lf 8412670159695316156468) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 12550824107) (lf 7453376393276635529224) (lf 12550824107) (lf 12550824107)) (lf 123710025113761) (lf 1026904286984699928)) (node (node (lf 88521357631641) (lf 8486529204579442917448) (lf 88521357631641) (lf 88521357631641)) (node (lf 125907571876035) (lf 828752501322055700) (lf 125907571876035) (lf 125907571876035)) (lf 13503521126143398363182) (lf 1026932874287022156))))))
set_option maxRecDepth 524288 in
private def p23092 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x35226fbc605018937d6026841a9bbb079402e8ddc9be70d043844df183f6022433d86ae9bdf360420f4d4985da35226f6c5870bf137ae2c685cc9b6736cc0fd4de986820eca6f3c3dd08353796013841c91fb23f40a244cd8e0e1332352c1450d4a05f26f1c225049919c633880668d8712e41ee8436851f19b4361828e9bc303ec0ac4ddf89c218b26ebc4d90c59372602280df058606ec04a4da18ce2018a6cfc0e3091e02626cbc0631b2719b434687289b23366c0a24d859b0a018a6c7c6f3078136061f183e10c75073e0e787068eaf018c6c28d8e8eab0bb41db47538cda1a340a2474b81da13a235fc6bf1aa205221aec64706bd0d561aa863306b91d0e07c81488e83015c6c0473d80ae365a32cc0cb1b25016602c86588e7707146c8471185aa1c4239bc4a11b411cbe0e28dd68e5307146e4406780a6019a031c05300c50196029806484af015c12b408b80f2022a0bec07b02f905fe03d817e88530164214408780f2021a213c059084d10b602c842c88570164215425d80ae097212dc05704b5052602a8148828b01540a2414780aa051a0a1c0550285118e03f8462811301e4044428f80fa0a3a382c74b0e091a6e3a5869a8e1f1d5c38746c78eae1b1a354c7570d5119763a1865c8e0f1d4c6cf46578ea6195a37ac7530e0d1bce37a86f28dc71bd437146cd8dea1b3234fc6f50d3d1c9e39487268e371ca438d46ad8e521ab2390c7410e5d1bae37587368e2b1bac38a471f8e421cf235bc73b0e3d1ace39d86b28cb71d5432d46638eaa1ada009c6630025198633080128cbb1974009465b8cb6004a32bc65700251c2602b87089b1f03e402a8d8e82f7070c0bd433580920cd2135c05f04d510de030843682b301740ac407780b601da699c05f1a6537761768d8a82f701ec07b819f02f5376e2c980288d971d043654dad81a636b26ecc533042d36fe0ee857d042135fe2b586e989ee155a373c7210dd11af616a8057039a0e9c6bf86bd0e861b9a350c7530d411b060098dbf0d81375e07a815d0285108601284208d8b1b141474d418082350212cc05704b11a1602d8dd6815f1a140574dd78a6e14cc03b42fd85fa03126eac2ff0189374e37b866c9ba30dac1ab4dcf8ab214a26cbcd97015d1c261678d7e8df31be437dc7550e111a0e16d80c48cff02bc33f86830ea61d0c33686fb1b9e109a388c1cd00f61c426e7c00500cd37361a1800c8e2303e41a1865e899b1c442664db7859e36da6e5c4df0189372602981610289367e33f80ae9b03360412c4d8780a6361a369c6710da501a602980689b0f00c4031400d80a6367c39086c104ae00340018d869b3f014c33a86951b3d365e6cb825a8d4b366c3524dc783ca0d5a6e2c2e10c311c0637587008d031a040574dc385c218926e0c8d1078536a6338867c9307078416fc2df07690a3603e828c91fb366c35842bf81c20afc6d448d18e921bba436c89510da260c08a88d0912b2254089811711f9225644a8119109936fe39086628cd719ac38d4dbd89da15ca3a4c74b0e911a1e34380ae8e2f1d5c38b4dbb82ba0ca26dcc5d51a71362e25880c481bb12ec2b5403b81ba00ea362c0af1b161b12361c7530d8536de0578d971afd36d63a186bc9b671ac4338c7430ce136b602b8dac8cbf015432f4db181da160410b4daf864e1a4636d864c8cbf02bc341865f0d2205226d6c02f00c519ee3aa867a8d9f1b3c17d4dab81c636a602280949b4f1d543624d979b2e1af26c9c1c303421ae605780890cfe1d4c33c4665819a0aac17d403b8076025232cc6b90d821964332866d0dfe364a6d2c683015d364e6c980669b471d0c37d4da187b610b26cfc0630002050a368c67b0eaa1b426cec4ab018936666cc80ae9b2b36540574d9b8e861a426ccc6911b2f1d0c3414d958d0a35440a146d78cca1b5a6c9c00508511a363a9868c9b23015401880d102c235f603180af1afa19b2353c73b0d4d363e0e5814285d30ba41ad4d8d8ea61ae2351c7550d451bde3a986f69b171d54340470b8d4e1cec3854d89815e1a0c32f869102891a4e349873b0d7d361e0a180631b0b1a343a9866c8d171d543454d838cca1b026c0c6c1015e19943434d7f843e095a367c0af0d9e35f63a9867e9af7010c04a473f816602d41dc46698cd21cfa6bcc62d096218626bbc22b045a18ea335c66b0e9d35d60f785729ae705441ad4d718616189a36dc7470ccf1d5c36d43bf8e92199c37783be9adf0894014475983ea0f02372c7590dc935b638b87570e4535ae0f883c08dbb1b741e086670ddd1c66355874b0e311a76335869c9ad31aac6b3c74b0db90c0618683010189359611882e70535358e17282989ac30b8c14d4d5f88de12426aec64b1ab715c4276c7490e961c92273c4e7016e13b26acc017004a106a15bc223056e0a6219ac33501fe04d26a2c3e51a89355e25983e508f9355605980b70ad5354e0308643086d354639d86929a9f02f40144225844a089c31d4d4d896a11f26a5c6250c5a0b846a4c4bb0189086605880b90429084e10c80b30425351e075830e9a8b12cc23a4d43849216b269fc3df1a7d1146256806108a20f7421b4d4180b603a422d80769a7f122425584749a7b0b9c14e4d3b84520a6269cc64d0b3e34de3a3872d8eae1cb227ac4f309ea00a269ac2f70c4134ce11482e304d5) (q (ReplayFast.packedGroup 6 0x2c9235fc01d002a30fa35ec6bd02c2058c5ee46bd97de057c61c45e99e06056c29c8b3117ee14bc28e806100ba1af42f4816302be30ec62084450fda045c1b987bc8bd33c0c29c80bd1662147429780b102b62fdc77e8c3d0d7a13ac30d864906ee018402f86bf17e62fac5fc84450fda1fbc2bb87230e561f842da85e90e2e1bcc375850b078619dc70c46bf82b601745f08f008d7b056c77e8bf700c2017c02d8021002a1afc5728af915ce2bc42da86bd1e0210f4577841f1dee1f940fa881e8d7b017402d8ae100be2b9c05d80b9003a007c1dd839507160e5c1e2829903262bb45748ae306861af235fc6bf07260e5c3c646bf82b62fdc05d80b900c2017c02e805b003e1f8c5908b3316562bf42da80f506e61e341ce839105320ed45918b27059e087c0e883430d7e09723f1c15b00c2017c02e805b004200543f18f0102ba045c08a8b0116122c442da843d160e107c77b8f098f920e6c3d14c3d80ba016c1bb8c3d165e2c340ae8af49dfb007400a8339027530f60ad805d003a005477e8c3d02be3c145fa4efd82b6018402e81611dfa3c02783c15f18a12cc62978b3097ef02e40588217072e0842598c63f0caa14e4781815b003a00547848bf7166230fe09b839b02752fde1bb815b003a005461f8f0517ed30fe030805d18d2318c61f84451e012fde0af816117ed2cc602e805b161e3c1c5984f0982b602e40588377042d3c1e0ae8af69e0b0dcc09d4f038a7a1e225edc06100be01740b0816317b62f7c2da8be29e031fbc3b981f50fc12f860b0816317c611145f04eff81ea362277ecc61088a319a76fc78d1dbd200e18c835e8fc71ddc40181f50fc53bee030805d00b6313c5b0816119413be602f805d06220d6a77bc06100be3bd62c285cc9de719cc37e8443084e00140324ef18bde17c42e343a7838e0e9a389c2cb0e81016602c82588ce3087416b82588997132c33887129ddf12e421b4eed891a1c7e1ef84748e1b03dc0d1817c8bff118c2ff871f0e193bae1c880948e87072c3a14ee981be06c404a4ee7859e0972772c4671c1d1a960e580f9033e05743524ee3882e01242d54ee1836e04fa4bfc4b70bd60fac23b489192fe2244424811711f122460898119112125fe43488cd022a25fa76fc7670eee04643b5478d9dbe1e3408b87989dbf045408987c09ccf399c3a34edd89de3b6e323863a8a0f141c76cc71d1daf1b8c1954ed589ee154421185289da70fdc2f1859c8e433b4c390859e8db71b6c1954ed38dbe0caa768c3f91ccd3b3e1bb8654856f161c6f682b70be53b3623784949d9716142d34e6d8b52169c0268e6c9d930ffc20780288843005c2104ec7808e0272735ce6b0e653b16333832a9d8710c42e64ec18ab215d275fc07505113af666f8bcf054e33b275dc63f0ca93ae616787069d6f18f432a4eb584720caa759c3fb0b393ac6184862c9d5f180c3134ead822e3aa2755c1191d530ca4753c6e31d4b1d443274e419c8215ca751c11306513a862828e9f86521b8c38e4e9d9c8a141274dc66b0a093a6602380989d2f08bc118863a9d2b39c41ce80969d27015c10e86569d23128c1ed85b708593a3e2098e3308e93a3607581dd01890ace16d82b304460a6269bc03f00ed281e2f185df140d28062ec85dd0baa28023ffc5a30fe334dc32647eb8fe21fac1fc87fe8fe30fec1fa87f09d17187c744c6690e99384670884269ba7126c2218dd308553a1e024813a9d0b170c1354e83839603e40be4e819b4219f273fc6a302fd362602a8d88851b087c1464e7d809a00a26ccc58f0c8a18ea368c08b0da20bea211c4b308452f865f0851b17bd051e0e28d99028d39ee1c28d629cf339042b84e778a5614cc20d46ef9ace1bba73ac72d0b3d04fe07e8192827304fc00b81389ce71aa439142b785ce0ada211c3e5086d106620c801b084539c607180989cdf011c2468e6d87be106a735c6e3064d39a62378dea9ccf1cb42ce448587f61212732c4f10a25398e20885129cc3054472fc6470a51397632383589cb70c243134e598c6a16a42d3804d07c2106a72bc311067d395620885aa9ca7191c0a883589ca315642a94e4f8b0e17ca726c46f0aa1392e2bc8e4989da193a723c40d0b4d391638d874f0c9d0b9617283b49c871d1c3274e418e4638fe38b85049c7b07d42bc4e3b87de167271cc58b0b1200a271bc4f10aa138d60c48e3389ee154a718c64f11a20f02717c20904020312716c2f7055938ae08c81ac9c530a442fa4e278b0e16a2712c2230535388671086aa9c4701ec03c81ab83e206aa710c7490c9d1bfe25784e50189002602b86ff1b46360c6d2800904b1387e03f84a30e0d3876023809688f311e423e83df092d15fe076857e885310a46e9cdd300cd386e0d28086874f0b341de83a69c3300cc069844b00cd385e2c685f29c2b0b341de86871c271b9c1d34e119ba60192707c56709ee1542706c1df0206064a705c63b044a00a42c4824c9c1307441a181429bd713dc2ae85509bb7064c0cb810b0aa11b1625286c48e13185c6f586148b7f16546ed45b98b7216fc31d4693868603d438486930285381e0ba82169c0b360420d44ad895a10da701c62f0ca93806336849d0e0d37fe0f381589bfb161c2d34df38d2a360c3844db59b6a37ca6fdc0c309d115fe2bf82149bf307340be4d4983d2) (ReplayFast.packedGroup 6 0x2f4058805f00ba29ec221843f088a30b460f8c17180a2f8c617857b0ec613ac274847f0912123c6158b95093e3c7c01680c9103e16dc618862318220b2c6be481b83422eb23f2c1a10ecd1ae640f8f1110351a6e02d856d0d4a1ae4598869b15ea1f9402d805f15ce2bdc0308af10872008400a85310a3a2be421e85b515de107c77b8d5c800f1bf46d18d511b4a001c0a247e5887202f405884e908fe016c2a48e6309de144c2448af300b6017c573806115e22be478f85b5104e20ba34dc56d16621ae43528439017a02c4030805f00b62e4434d8b8116c213ac78181730a923b145c38f2b0b961e0c0fa87e49be7017c030805b168a017458480bb003a005400f8339026a0dec1c8839d036e0d0414c8b19169e37cc3a14b8780b6018405e856d016210e45c084eb02e61524781805f00c2016c5a28b851e5616cc5c34ec5803a00541c9839702692e4635c86a508722cc405e80b10d363c947918b911e5e13ac2d88f270b6e3b122d8c5fb00c2017c2d885cb0f0607d472d87e49e5f1a9435c8f251e462e4421c8b3100be016c5a485b71e063cb47624b9188722cc405e80b100b62e442758f031e5d2e4621c8b3100b63c0c2a48b7d17223cbe5c68f2d887a2dda5c8cb311e552df65c8843d16f93cae05e80bb00be016c00e8015003e188c19c8135073a20a43238283049a3bdc2d385870c313c9e02f805b16953b162fd8b310d4a018402f85cb1d893c8e35c805b1e453c9635c805b02e63c8e5b4843900b61ae4352805f167e008400a843d0b6a2d7c288841f1e22357673c88068d37016c2bb87250e921a6c0b48d5d1e43193c3c34d5d82e605c45924c4d8b0a16a2413c5dd0bc6209a554c05b050520b616a8dcc8d732aa44168d5d0d7210e4598805d1e0605cc790843f1e4a3132790c06100ba31945fb8f23196d1ae603084391662017422584451e563c0c0b98d1918b214740b08ef70d713576554882d0d4a10e47908d5d08963c9c795cb3100c23c0c0b98f2997ee32b2793c44b08722cc4030805d1e0605cc62c81610f0e17743c14d5d80c201746328b3102e62fdc65b81611aba1e1a790caa9105a10e4598805d087e11146268f2102e63c965fb8cb31e4705843c44f21955220b421c8b311e053b166ae882e989b3c0c62f4aa9905a1a9421c80bd0162017c554843f088a30b46028c1f09d613a4244848f0c3611fc6158b9500fe127c1ed802d01923c7c7628c4d18613b1602e8be300be3014598862318220b2c7628d7d97b63c2c5fc4bdb80a22f6c0e28d7c9d8b017c02d882f0506194411a83370e8e3b143e44f1f87b6127c2d786f908591ae63c385e30efd173e03f8061184e01745ef805f180601442fd82d70b66128c2e58e5b1c0e1f945f981f1038a1ae22e5c5cf0c5e172a554c0611551381e05c80b11c0d20b6030882d1e3b304c77dc445182d313616b85b70bfd20b6416817108722cc40308f1c905b10e4598805d105a056c77d843f0a9214446268161193d20b621c8b3100c220b478ec5490a223c6e78d844b087e340a78dccf9088a33f2786ccff087e33ea416c6a5087214c478684451a0e10e405e80b109d213ac222843f00be016c010801519fa107c2448f11050a333414385a50c4617cc4168d089e2f06f404a4f0d817a02c4030805d19fe313c65084e901a22a0463d80f90e5235443398063005a00cc5e4848f19f12a0605c801d002a06dc770838d02791a96030805b0d4a2a045b08c6d889a340a5d6c02d1d0202225d1cba318da068c5d64ba3834a067c5d14a819502112435284391662018402e8f0d02b63c5c5fb8f0318b23c660b08cac9e2f3c34540844d0d4a018402e8f1702be319278bc6a5150211340308c269e27399c3284f0d95021a942648f0d1e261134030805d18ca309c0ba802f01ea365c65b4f1582f630d2789c449089a1a942618439166201843c387750ca21d1c396859d1e261dfa731c4ef1cc53c4e68d84110a913c463218ef69e1f11bc2f94f0d82e61e220a3c34305aa051a540c0610d4a016c54047ef843a1c4a352c443088212fc2618439166202f405c805b0fde2da4786854902b61a92786cb310fde016c22084430a6210ec5bd843917ba3c0c57c80bd01722fdc591815d0d4b15ac220844300b62cc421c843b16f63c0c57c8bdd0fde1a945918f0b82ea2fda781c1730a221522352c1c501ea1a940a28b1f0d1e153437d8f01171520b62db882c8df31be42314f0187b6118a77ec0b9003a06541c8819a9c3302ec05c83c5076d20a619c839702520dea3dbc7b70f9a08e44144ae58e8e199c1934ae38686365253dc05b14f52b0e58a8ae5158606845714b159c322b240d18b149c3306940cf8ac69adb08e42d14b318fc617a478185390a5e1fdc05c80b102b6085c00e801516622c8c5ee815d17de04ec1b98c3d80c2016c5b0844116d12fbe030805b15f211045784be19ada142a214c011000610a25eec06100ba016c588844116112cc6030805d089a110c6328161196d2c8e030805b166611045954aed8fda04643c946eb80ba016c3754ae98cda1bdc21343698c820da432a47ef80c2016c3f78d2d089a2e0a3f7c44308822e3a3f1c63f1d9d1f86735859e8da71b4c17d45e980ba016c781815b0a5e2fdc2f486bf0dd71af43758aeb00ba016c3c6c15d16091bae02e86bd00b6))) (q (ReplayFast.packedGroup 6 0x1742a48ec50a1e1dc429481f10c8e1d9c098837a90031db422584490b9e30923f2c1610f8b36cc031477f89421f123b6c5cf094201843b687799a2e113468d476d80c212842e78cf9183a05cc02e8c590ef21db40b08f288edb018468d817300be333c02e8c59017602e400e80150efe1e1c3298ecf06e60db409a876d0686342c1c883b28ef3018425085cf19f230740b9805d18b2007400a8581195a05843bc877f0f0e1504782477f8bba178c3c18ecb0efd1de625085cf00c2346a2e7c5cf088a10fc2508775087e12843f285810ef2058455847e58ef2056c222843f094201743f2816118bd1f965fb8cb28f8b018478d47798942018478d84a1087e11143bc8173183d1de60b884a1087e110c222877503a612943bc8d210eb6018402f805119a22e3c67786230b9620646924779894210fc2218445017a02c421c877909d634823bcc5350a561e1c5c387768eeb017462f473d86821cf22e7c443087e2afc250c439017a02c401080150942173c20d85110eea110c222873718591dd602d84390042005420d8511017a02c45f78af50e6f39dc27446f980ba016c0e481d315f9173e0b885cf0872144400e80150f8a05cc09d833b0042107c2ac85b30b51173e23f8171094212943e28559017602e4058805f00a21dd437c877903a61cdc2228c2d180a122424784db0b0230ac5ca8bf900fe03240b085cf171e051c5f48c1118360df41e5830f073a376a3bcc05b00ba2b842228be28df31dd40b884a108721cdc222873708fe129405e80b100be01740288c2d180a2f8c244848f09d6074c6158b9500fe0f6c01680c90df210b47488c310c4630441658b8f17b6056c5fb8bf88e6f016c23f84a500be014457a8ae709122bcc1ed873715f11dd6250805b0886110457c44a180c2016c250877518462e445784775985e1f122d9c06100ba18d4317852889431f140b884390b6630bc030805b0b0215b405c80b100ba008400e801515e22f7c5f981d302c2128474a841b1726150c2a087e50eea1de43b38193010a0e3c3b4477980b60184578805d17be0584068805f180602ec00f819d07220e741cb839b03f60a641bd86b11b6a3022250c05b00c22bc402e8bdf02c203440e9856d0ab202e423f8489091e136c6108b9300fe128401685cf17ce1de46ed819d1be11de602d806115e2034402e8bdf00be300c05d80b100a20e2c1c7837d061e306460783431c29173e0b0881a8b6710e403087c502e2156405e80b100ba13a42448c2f17be30840e984a10b6614342a8853100c201745ef805b15e22fdc5f981610ef116ce02d8061017a02c42748c2f15e2123c5c98489184201745ef8021002a107c2d986531dee0de45fb8ed517e63bf40b087e48b67016c0308af1019200b403c805d17be017c60180bd016213a423f84eb00a215240ad8f11171e303c3118c27185216cc2e7881e8f8b10e41f7817100c2008400a8c5b18ba106c20f848918aa304c540805b0ab2017c2aa8801050a08d4124850b1db21f1262acc5b087231740b88c5500b6008400a841b09122d8c23f8b6907b6016c02f8b3f094a014439bc5b50df21cda37dc6fb08c531560b884a518b610e4010801518ba106c2478489017a02c402f805d00a2111477d8d0518aa33345e7807f03a6032463684eb195e33b45c7815b18fd32be02f8ccd00ba315401080150836122468280510c46342435f82d71d22056c0034c6d8a6e1afa62ec05b00c2144478e8aea98b7016c62d8c5d195e2d9262ecc5b0886016c53f4c5b80b601845b08c6d19fd30fe31c86330a5119ae3358502982f07c42bc481b81a2206a5c7c0d305961c1c6c4866d0002018a5bbcda91b0d2d9e00e801507320e7409a482d905a335a554c1d11b9920662db8782900b2c643fdc38f03251ae602f8aa88d3702c400a8f168d231a441944171982e1ae4030805b02e21a6c2bd8b67170605cc5c7843d18fe2de234dc6b902e21a6c40c805b0ff610ec402817316d12d3605d805b003a005400f83390d7e04d4288839d07220a645a6480580b631fc5bd47fb8d3605c402d86b910322e323f5c7eb0ff60fdc402481980b6110421e8b77185e2d9234dc81902e2016c0308c170aba2e0a0b8cc170d721a6c0b8852b087e112c22483ef00c230fc2bd8d2c987f018402e801d002a3c346948c6102e615f409d8137196a0cec0ce80d102c2071461f8cc282e3305c35c869b00c205c42bd8c5b02e6317467f8caf888a341a62ec061088631b262dc6b9182e2f3629586be82e32f3462d844318ba05c463fc5110d7d05c60b98171194d317668f85811961316e0308d191a0230be28881730d7d2f36617806100ba007400a80d1179a34646808c630a2205cc0e2813b026e0cec0ce8c3f19892f36617843908861114698852b1a4603440108015083611fc24786bf02e62a0463f881b179930fe6d98d86985f007400a815b185e144461f4c2f80c2017461784431a3231642be8f18985f30bc68f8c5b0afa05846574c2f8af6160462e816119612d7e5b4843d16bd2e1e5c38650984b018469548038c8e200a60bc69b104529ee33383288d73018402d8a7b15e21ae46118b91889a309a5c3c7470e2e142a35cca7b0d361ae23f2c06117ce2fcc0df87e517252bde27785128d7301846128c270af62cc441085dd0bc61ae253dc69b0872) (q (ReplayFast.packedGroup 6 0xa6467182cf1b9a00346f48d0c851b071406887e4838f00dc030805d189e31845cd84a1038d06e605c80b1003a00540dc87fb0129071e05d806100ba007c0d2879f07220e7414c87b3188e0a9c1548c4b04ee310a0a4c0bb0172018402e8149038a070c0e38c4f186a315c1e2837d076905ee74081bc829305ec21c80bd01620524274847f023600dc0b180d1005e018402e80630cda19bc346867b037a0b045cd417b817a02c421c814909d613a408d803702c6034401780610176017400a801f091e122c031866d0cde1a340bd82c31dd60a641468c59058303d4394428d805e018402f805d00a2112c66b8c651a4e339407a850e82f7034403080bb0162014400a801f0d720c143118eeb053205ec14682c11c3e34542258d26858334742258d2e851b0b5c1678ce682f7018402f805d188a334c6658cbd19b201fc16984a30e75052608d803702c6034401781491b421ac20a4c56d023600dc0b180d10172018402f805d003a07ec0ce81a502922edc5d18b9b03260df41c08bd10d262efa0a4c19d0162005404b848f091602c40ce8015012a067c0b180d1005e02e4030805f00ba014400e82bb05860e3c0c98c8318e631dc6408c75186a0f646c380f5041619ba08dc06100b600dc05d80b1002a2d840a48b2b02360a345c0817b0196035c56a8b5707960b0474a84db061d05ee2b6805b00c20174584815d02f50a362b6805b00c20174584815d01b205ea08dc05b00c20174584803716c2052459581c501ea05740a28d9b0d621a5436b8d510d1e10e408d8b8101b212840fd819d034a0a3456a44a18ade1a92146c0d900b6018402e8b09038a03d40ae81450d2a1b5c6a8805f168a02c40288015012a0a8c1468b4f09420ad426384c116ae1d8c16580ae851b016c030805d1612071407a815d028a1a3c6d3805f168a0b3c146411b80b6018459580bd016213a4275861b023616c401a803915aa123c5b945b188fe19ec02d806100ba2c2407a805f168a01440de8ad5091e2dcc24584a116fe2d3c287c3d9041512860588015012a0a8c02f806100b62d1415a8b570596035c17d41bd834a06f208dc47f0d1619ec02d806100ba2c24595815d01ea017c5a280bb00a2005400f819d073a07cc56a848f09162dcc5bf803907b2046c105807f0cc20c945a7821d05362cdc6fe824c841701f410f865a83e700d40dec0cb01110526030805b00ba2c2407a81bd1c0e0eec02d806100ba2c241e48b6d03a2017c5a283d116ae0b2c1a181491c261a520dec06100b605d42c0805d161215f45c181d3037a2e0424e80f50942082c1cd837b068207ca250c17500be018402d8b4500ba2c2405c80b1003a36fc107821117060f441e4858103a62d5c5b68b810596036c1a1849d0e22197c58c875f1006064a12bc0b9003a06cc1be819283e7017c030805b168a02ec05c80b100a2007c1e6820f03760e441ce8ad5053201e40678db7169d06f602d8061170215f45c1849d00be2d1421c80bb017202c40288021002a007c2a085cf083611fc1e6820f033a06ec1c8839d15aa0a6403c8035019e02245a78eb90cf105ee02d806100ba2c240e280f500be2d1405d80b900a206f40fd86b10d5e366c351872f1c120d045b683c507660df40bd8b18837b018402d81a515aa02e4058806100b6007400a819d033e201404a4171834a37c209ec5a7026318d4289403780c2016c0b884a1026204f434d81bd006e2bc40b986bf1d8a14bc6f94037887202f405884eb00c2017c02e805b094a00dc5778b43160e2dec0b9850f03a616d4594800916aa188c2e58b7d0b62207a004c5b50596035c004842d0016004438940378872129405e80b109d211fc275805f00ba016c028801d002a0f5c21e8af9162205cc28781d316662d2c0f9862316b60b2c19c8257026a2b740db8079006e196458f41f380c2017c02d85cb16fa014416b85b7103e1e0c3b2842d1b4607cc6d246bb95ee15220dec1310942018402d81bc8d37128409885cf80c2016c1f885cf16e50fc63f58770827b04c4250806100b604f41f88b73165616042e7cb81088e2e121f8c05b07e22ca42c087eb16f50fc602d843d07e2160459943f1887a10ec02d8b8c827b04c4250806100b604f40decb5f16c104f62e781310942018402d81bd16e62bc40b9806100b604f456a825796ce1a6a09ec05b00c205cc02e8b090176014400f8079019600dc19c86bf16ce04f42a0819d072206dc414829916320d045a780f9059e087c12b86bb0cf6196c1f880889003018402f86430b9906f60b884a1026206f42e747eb88823cb23bfc4390fd51dc6541876d88762dea39ec43d162106f625281c90eda016c2da843d15de05cc19c813d0d7e2d340de83970a8201f41678ad306f6032c39e476d80b62be40b98bcc8b9f04c4250806100be016c5a28b43087a2d2a098c76d0066112c2e781710172018402e8801026215b42c0877101a2072440c8c13189e1dfc09e838d07323b8434d87e518f606845e4413d803a005409e854302691dfe02e8061189e03443bf481981a215b4030805d003a00546138c6502e60ce409a877f833a1f923b8c061196d04c63b6844b0b9e0184098877f184e32dc287c17317ed04c621c876d0896173c250817100c23c6c0308c270ab2018402e817318ca0584098852f0d7d04c60b9877b00c2) (ReplayFast.packedGroup 6 0x15b40d284a309d1082e006808905f610940e3806302ea056c01b80f500be016c028820b04b2127c1698b4316522d545b582cb038a035c57142d380b610f4599843d00b62d6c21e80f500be016c1698b41059a095a169c0d7038a03d402d8051059636541a18b7084b3016c2db420b801a022417d8425038e018c0ba815b006e03d402f805b00a2007c12c8b2d168e2dd45ac81c507ae00e406b83b30d4619ec32d820b043a2d4459c86591cf60b4c58d465985460ae470d8ad684b3018c006808905f6071c01b80bb0172127c1e2865904b202c400a838f1dd51966212817502b603d421c80bd0162017c02d849509d2150c32c8b4316aa0b2c5948257838a095a32cc495078a17a41b5828c8bd3043c02d8b15037e1e641fa87948587074c16145b796ea10f45c5442580f601e403e80bb0172016c00e801f084a2b1c566838105320e740c9442580f601fc058805b002a06e474a848b16350ece347814485f702242e7425986d60eca0e3c08900c6003401b85cf00b6070c3118b7d00be01842e5837900b603d402f8051060a09dc1b885ad038e2d2c5bd8b3b0b6e0f5c01c821d0eca1b0433841c780b610f441387b71669070e21c80bd016214dc27540a980b62ca421e8b328113018c0ba800d087e111412c81c70112046c6594089838e0034222806302ea017c64b81c7001a00dc017806301ea0224222817502b62ecc0548277191d02260e3825900c605d40068037084a022406480d31751022621c808b08fe05d40ad80f5017a02c42f48dad0cda1a340e1808905f62ec430d857b09d5022e05e80b1004200542748543083502266d6866f0cf600bc044808a8bd3111464e42fb888a36b416586750dae0bec5d98089854603d46d6866d0d1a3824337867b088a00bc00f8089054e068c6388cab1cf6326a212c1c7001a111421f806302ea32ca0e3c03702b6071a0fdc1c501ea10946cd86b103f606945e945b181a2046c6c284258386348a12cc00d006e018c0ba815b038e110c2228cba8153087403c80c91b0e19b43468d8d1d26051421280a904b1071e07a81c68adf1c9c2bc44a389162b4a161c2cb04af035c6c441cb8e4e1bc2031c037021e018c375815b00b6003402e81cb160a110c2518f068397016c031803702be056c08786eb0946095a031c05b00c6072c12bcc3d16c908662a1820e8397003402d81cb00c62d7a0e5c03700b601740318b0501ea017c59f800d00a2046c56882c308fe12245b1849f07b6050c59286fb0d1e382410c8b5d0396095c58b421980c6016c01b805d04322c120a1c03500f203d40e281bd019619f433c8d9b0cba1c1c128814287b307140de83c99b2219f2161c439017a02c401080150e6d046e0588015091e3a52031c00d087202f405880610886111403180c901a23c6c6838bcf1952123c2c084e880c700dc0178063001a11142218439017a02c4030866d0dea3c6c683811b0b0213a423f84891a0a127c780411b823600dc02e866d0d1a00342218ca518a2071410cc0f50289046e02d8037021e01740bb84390cde19ec0068443005e02f4058821909d21dec23f848f0586046c2ac85e91ab63c82161cc39037a2e6210cc6730d6600dc02e856d0af6046c61c8c53039207ec0d2819f173206e4619411b806e19b434680f50236329c0e1c1d30289046e0e18036801b018408d82c31e36046c01b805d00c20b0c627815f001a00bc21c80bd017202c400e8d03089a33fc2c084e908fe123c5e480c900c619bc33d8089033a068c10c8c7b0716064a161c03702360034260817507b2018402f82c302be03d43ad856f0792381c2be85b1089a33546788d291b5a074c3a945b182be018402f805119ae34ac6798d2d059603546d681d31c0115be161806100be15bc66b8d2b19e6343c16580d5155115be030805f089a33546788d0d0596034c55442c380c20174161450f85ee0f0a260c175094716045fb44a18ef211242258d2a890309dc2d443d987b20f4403080bb017202c402e801f02ea381c107858107220e7414c8277094211346308cc317aa120467144a180c201746328cc719ca2f5c240c15f05521da21ecc3d1017202c40ba81bb041d003600682cf80c22aca161cc61089a31920a4c0f502910b062b684a0838f03440178d96838703d46c941499b2636b2006c149023600dc03080b100be017400a81c70b0600340e1819d033e0f6422482c1174631d46408097012a123415d82c3190631dc639807f093230d4167873a87b301845ea81b91909070e08d803702c6071c0a485830ada0344017806100ba0b0403186730d6607ec0e281c318690b062ae8efc801b05240e38583023600dc0b1810f087202e4010801d002a02040d282c1072206fc0cd854d0926003422483d90836150c3b743d9834a058c06880611a2a12045d6400d80c201740068c60858314dc3b341c78292071c08d803702c60344017806100ba018c33686a10582318464282d3833e3a0a160c11b006e058c068802f00c619b4350806100ba128478a80d1005e01840e287e5033e2ab20e3c11b00c206e40e38bd5089a2f5a146c0bb01720df41d941c7806e06940dc81c7038a046c0b180d1005e02e4030805f003a0a342508cd5001a064c1c0837d19c634341678dcc801b017c0308cd5038a058c06880bb0172007c1c8839d072e)))) (q (q (ReplayFast.packedGroup 6 0x1d1c32544a383de220a231c2e70c5110a608c8506884b00243c943f180121fb21edc11903521c6428541a983e206a21e4c11907910f660fa884087970b9c31343c983e215e473981a8878b04641dfce9f0a150ece06a84ca874f0354779434981aa374a0fdc63703f505f625e817c866f11143f541bd8baa281a08ec1e3023900e60708038806b00d40de42fb8ba6167a171c2eb1d090b5e0f4875485a7038c74a42c383ba15fa160c5ed1ac90ad61718d3a851b0f7c28942598312155212bcd690651094611c82ae845306240b8421f80fa01e411c820b855e1b246b3832683f70e241c78d6483f318dc2e641f38c423a24328405981a601620e4c63906b5071e071809a80b310a402c41c5897607a42b541c3843e3b9a0dcc5df0bb2271a0d8c5e10bb6179452e417d888612820bdc5d30bc2177c504416b940628044ff40fb807a03ec0b5813682e313c42a9413f83c604fa0a4c5910051051e1148d60823b12d42a6856a8237164c23685f281eb190c2e340ab844209aa045c6110186184a031cc0b15d609e45ff4039856a00de0238094801b175478940098072003402e805b001210fc39e400980c60024785805d00b600e40068037087202f4058808b15fa2c1c0558b0d09d2046c23f8489158a2c2c01a8170815700e45ee408b80ba110c2228c67088a01742608775188210e402e811b017a02c4274847f088a00bc068816302f62e72004c039001a00dc0458009088a15ec2c0805d0156032c0e48c688197017462040ab888a160402e8c41088a10fc02e80ab18be017408d8b9c8157058c068802f0ada06943e24009811615ec2c0805d00b600e4006803715fa2c3c37c80ab084a002456240ab894a017402d80b1002a046c74a81b9160e11fc2458afb07ae2c2c07b819f08c61c2c0be400980ba016c01c808b0b0215ec58786f915fa00dc05c801d006a032c588800905460e741c78e1b032619e457d86a10e19002602d803900ba017c580800d0b6a129403180bb0162002457f821d0fde1d0458182d707960c3c3118b128013016c01c805d00be2c0400684a500c609dc0048b028117017401c805b01162f74586408b807201740068443155500e600680ab087e110c222808b1a42018c2608039006e02ac0af875b001a111421f808b01ea043c21c80bd0162017c08e84eb15ee15245988cb319a2074c25280d10292362467782d70c46349208ec0370156057c0068445087e00bc04580f50ada15ec65980d10b6207ea055c08b007200dc031800d00b602ac0ae811d036212f42c081468363022c2e740978362025a0a3c1c3087a2ca208ec10f08721aec02d852f16620fc42ac84bd0b6620040e2408b811610e401c8063001a00dc05e80b100be016c08e814702be070c0e3852f03e607e45908b2f0b6a20bc41384110a5613a20fcc52b17ed07ce0af8439038e14bc05c80b100be016c010801d002a07cc20e85851dee16a432283371c320dec1e6839707162c84593809703260d0c58a878e83e710e40af81c700b611fc2958bf7165e122478f8b2c838f008400a841f1e22071602f805b038607142da8b4909822c820e2c807022e045478441c380b62e342608b32828f051c2978147023a022c1f780390eee14d43bd85030e2e1c8c2bc414780720fbc3c3814701521dda0a3c039023a022c295877b1e42050e2b7874e823b00dc0ae80ab80721e22054c66b0c9d022e006805b08861104542408980b629f201cc00d006e018c04480390152022c220805f00b62d2c29b800d006e018c04480390152022c220849b02ea056c07a80510a7a2c8c0e280d9058205143b188211b36051c6c486b1059607f41df8650811705d40ad80f50872017c02d8051004200540558079006a022c5c48b49165e127c1ed81c5034a032c0a1847f0836140408e8eff0d121a3432b82510e5d022e055843902ea056c02d808b08fe050c53e4171837a127c1ed86790dea118a0a1c03501ea0f62055c17502b603d402f805b0286046c56b8ac9159601fc24f817101562b3a0b8c3db093e10e4045847f00b6017c08d8acb03862b7430d86230b6a2b7c16b85fe828705d40ad80f500be016c5c48b49165e127c1ed81c5028a1a5c380842d0b6a2e32054c0390872008400a80a90a62106a067c6030b9502a621c803901520224031817502b600dc07a805b08fe12340e380cf165e07140a140cf806e00d4044806302ea056c0678b23038a0b040b841c78112003402d8ad908822b72055c2cb04ad02a6244808a80730224031817502b600dc07a800d087202f4058805b038e0bec10580a9038a02ac274847f091600e45698143834a0f240f94039887202f405884e9091611fc0e280f500b600e421e83b30cf606f456e40ab82b605d421280a9015603d42b6857b0a8609641eb803903f2071402d847f0916050c05084a502e22b6a0a1c05f00b601441468b3d02862b3a146c1c501ea017c02d80d702e22b2c1618ada83f302c400a8e9503f109660e2805f00b62d0c5aa8b790596035c2528d8883f302f4010847708ea0f143bf85e90b0e0a342a7834d069218ea055c0f500b607e421e82d30156051434a86e7074e128c12c8b328947016c5ad425980be016c12c8b4a874f016c5b8425986860e9a0fcc0f5087202f4058805b16522d545b581c501ae0ef447e81fd03f2) (q (ReplayFast.packedGroup 6 0x17e43028b7b8d3611d25bcc3e908e92dd626d8e70938f0bb430c46138c5e18d430989c696d7161c72785f904462d325b3c3111db5271e6a789c700512d8e2568eef0c512d8627f818708ee2b242ab44778aa2154c23b81871a9d2d7e0c18552967b18b459e862696bb191459d863a96b70d6c083863a96b302d405983b496af11042268b6096ab145428e8224969f191c3104b4d8bf2181c14c4b47862a0c5c0144b3b86362cea583c05f01762c1a5a1c0471b3d0d2e1a5863a968302d405b8618967f15942c14b3d896213a259dc31d00512ce625784e8966f0bac1354b35898615e2596c35706b607941da4b29830203120ffc181023e07fc0df4b278c8e13ec18e863a86bb07142b581e706b92c8e3238d72963705441aa4b179cc2152258ac1571cbd03fe07f81010c751ae605b80c1042d081610286b89627076c1da4b0f833606fa585c58709812c1e02e80b9076a0d52582c4ff0aa52c0e2b281570a5125ce4bc84c312e51c8611c872088cb124c23c84651a992c0632185c895ff1fc47694afb8312155a57bc2871a6e0a02536c5d714d92bd611c8d3889bb157471a44d189ba13440624af38f8a252a578c6430c7605262c78148956316445584aef8802144a573c4d91d612b9611f824700512ab63238aac95c73a6c32846cd8d9a1cca34fc69f0e55167e2eb859e95c3045c1df4adf898a38f256ec0c109d12b6e27c863a95b32f842b84ad7822e39e2569c3790ca92b4676485a6959f0bd417880ae95971a6c564c4b508ed2b1e25e85590ae12b163218ec2956309842e64aad86d635ca555cea50c9e1b8c3a383270e2e08d428183ef0b592aa62c285aa951b10c407a4a838c8a3b0a540c1f50785297600c8027083528260208282940f092c2d64a0394320fd44fe4a018812169a4ffc01b0126105437d477380121dca4b7c4c5098e25ba4f9ce490ae109962e685c704ca18524e3c0b90ad616ca487c31f064200a237dc6fb092923f61ef847691a30c7c2c5863a913b09bc32a48838c8a099c2c285c890cf0464194457f810a2a321e4c4f10a26043c75440218042291a146c1f10ae500861c583c9051a13c42a9818f0e7a08a401084db0b06150c2bf820e851b0a3429783c8851b0e2c1e48229051a13c42a98179071e29d452989f3122e193c3a386a9144220a44a5468989561d4a146c68907920e2c27882290aa60a34233886714a6265c278855302f227cc53a8a61122e28342f186510e8e1aa40d481130a6222b2433c4f108220e3c7658513092e010c04a80b501c218643144689879213c42a9838b04521224289810f02f2294c4f98a750d12245a420c58b0b4d04f60428840825304a409e45cf83e2173a423cdbd0c9d211618c8edc9083044c12b81ac905302140d548278b1609042d448218c9e08d436d481f8c8618ea377c2610b2208ca146c4070dde13642898043092d008640f8477004e008400d85430519207e05b84ab0432160a40dc4f1009a01242894819822e1412402c3f90a05200e026841e8ff707ac71843c98792291a3f9c11510e11c4e3b287128fdf07c449c47ed847236e23f5c30b0c590f261e48a388ecb370c31647639b8a18b21e4c391122e1d941e484db0b060e2c0ce857f1c6614dc0c7820e8aff03ac316450786320f6e322835a87930e2c4f98997071e1d943b1873d0a0e06742bf838b14a607c408c819d14ea283471981790a7a0f6c1e481390426111c5fc457f8812136424b85a7007618dc2bf80610812125c2d385ad0c6a18bc0228e0a8fcb045c42345078a0e38d448b47c584721ef6572864e8eb70c2c06245078eca0e3c4cb8507071627ca283ca61129608e43ad84db0b0607ac283475b82320cb408c867107f228345298dd703e21d6a283c119065a141c37083ef0d5a125c04081ae8f6f136c2c147b38e3a1a7c0b4479f8c720e223cac4db0c491e4e1858dd48f0707c40f688668c8319041b686548ecb1d9451c477f808a02723b2c3910eca245a3b8c239064d1d963b8869b0eca11da3b8c38f0ee11dee1fd85068ef319543bbc2710c4d1dd627086248ee3265c08c8a6114420fec3388eb512951dbe25b80c48ed3043c74e43cb85360b6c1e54765895612dc31247639d56265a3afced70e650fae1f585968eb70bbc2f44755846a0c9a3a9c69b08ed1d0625584b70c551cf627f81910aa51cee1fd83c48e6f12ac23b472f8baa1932338c6710dc11c6618c8d9889670f9425984768e2712dc30c45d18c7a1742386c1f103da2272385c6db0c9d1c1e09180288df711f42558496851b00a409a828c8947128c47446f983e22132377c4070dde03f428946f580121fda378c0090fe51bbe20385130a8e04d236ec1e10769072e0e583c28d8313e401446bf9b82193a35cc1ff01891ac613385ca8d5f1424352c71b0e611a6e1f583df0b4d1a4e0ef810303291a2e07684ea8d1338840d4467d8dba0ca233cc3a11c6119d608c89128ce704640f881ae8ce31c6c284466b9db2141232fc63f0c75196608c811710a517b608c85ec8caf00a4190862189f618ea309c529029a1522308c4fb02aa397a2ffc119022e21122f6c1f10bd30ca437783c28bb7046448745cf8786234432645b79c8a142a2d8c0bf042d13b627686508aff136420484608adf075c062454f80121ef2265c2450b59130612285a8894b) (ReplayFast.packedGroup 6 0x16a42d684b10b0e18645a082eb05020a0c1ba804108b601da5bac04d170d01661658058853b0a7414c82310be52d862c385f4967f2cfc3de4b4f8b1a38a259fc23505052cb606d83c28ec700243b14b29887e34823fbc7f715d714b437a47f78c7e20ec3e7880d0c9e1d1c33380090652045c3c487638a761fda394c64706c23be20aec15f02ba2cca309c40d1d950e9e1ef8e8e800f0154003400182c20e9c2218d510e52003c0008e10889f05842274563807a01da20dc5a7104e3b221acc04b08350d360768d8a840b044c75441ff85c23a3208fc7630c4902661cd839d0dea026408f84db0c5a0c2c3b2862503fe158c25b85830376124a0ffce2f167e031208fc0990a1a209c08f84110336169c31a851302461bd4014411f823e15220c0c423095a12420a6c35904de0d7a094c34d0c75047e04c811f082204a208fc6f50132143441381ff0b4e18d431b8589165a07fc2d385890c6e18d4413820501321434014811f029a169c28681810206162431786351d962ca424884d3095a184a0ffc0990a1a209c20181ff0c6a18dc5758b2d8052047c0c3814c8c2715ac309414b82960d6a594cd571a9a14a2583c6391cb9210617f860b0c5107fe04c850d104e100c01485a90722210427f81870aae39bc24484670eca07fa420c23510812bae1028a4695972cec5a7484197be2762102c0990b0e0814400c4110b4d143620a8a06840b02641c888270b0e169c2d4841516d639bc244846908ee1bd40ffcb8703fe0314102830b17c111de17f86070c51023e047849285a7243c014811f030a13ec0a64099873a02620cdc589080a169a093c5ad0b52162420d4099904e0e4409380990306066c7658bd7080a0b4c313862d0c12182c2728b750ea61434288857b0b0211dc0df8acb1dfa2ca2169c19b05a6182476581270a22143404c84050b0a060c413862d15d639c43a58029037e042440f42d38132189a0cdcb0703350886227815f1881066e093818301320e444138b950c4e18b459e8587169a0b4c57580ed0b4e34fc5c38511030e06fa0c1c417140d026604c8ecb024e31341208417080a16141108801030502661c8830905fe0264420819b160f14ac0934acb8b0215ec0df8e371dfa00a2420c5ad0b4e09b413b8b2c833702641c88221176e0bfc18581271596105c20282ff061202f40608b3b076a066c05e8405082e2cec6a7864702aa3974138835e8e0f0d5413685a90b8318dc31783588337162c120825f04650266093852b1082090412581270dea02642d386350b121c1c289409990820c2413b827904960e4411082ff0616049c2e085110132066c35c8acb8c322f4a420c2ff06160c2409385ad0b52105c2c5826b0b820dec03b82848b8314c4093422185fe0c2c09383910b0e169c2d484171d3209045be8b6b08e21bd45c380c50a222c140c381dd037d066e0df81df1805049e0938a070b4e16241c88b8b10821bd40c1cb61148d049e1c88b8b1ab2049c0c186270c5a135c1108bf70c32271c131819b0096170409d419b8306049c3168581030608841c88b8b024e18b426b862717ee18645a180bf1ab2066c0df45c186d62c6a110c127030618b426b862707222e2c6ac8e59181235041cb837b050e0a2411082eb0b4a0c8c30c81b38b8218ea0cdc19b0aba2f320c1c391024e0c241858e9917fe0bfc6ac8b8b1cb230245ee8c0b160e303c0c181b30aae2b2c2a94c0f87222e2c5234c0b9ab230245ee8391024e0c2c74c82ff1716396413b85a90c6e18bc7028015148e060c71781b30abe154a0c1c183037d302629b812697ff049c1c88b8b17fe16947368c059bd6291a601c6bd10fd2ffe17f8309024e31342d486370c5e162c702826b00820a14587c53706f5060e0c180c509ae157c2c1412787222e2c0938bf7161e2e525d4c2630c312c3e0938bf707220c2c5d48e99161d2fde626858504ce2fa41258de6961f0bfc1848e59161e092c136827708360f742a48b1716362ce60f483b4961f0bfc18583091ab239642d486370c5e3814020804b161e0dac0a88e5d162605da587cbf70c3225fc59c8551161d2fde5e98bf7161d2f4e2748624824f049c1c88bff0b4a39b45e989d497ff31342d485871729049e72c830b17520bfc09385a51cda1bd45238bef8aa2155c70781e30189049e1c88ba906163a6418482ff1cb231342d486370c5e162c702826b00820a141bd8bef12fe186459c80c10aa2049a5f7cbef17ef2ce43128551095613a25f7c37b0c4a2b740934be98c8a1732093c175024d2f8603880f097bf1ef44c442438b16090c2d44b2d8c6e18bc59645b1816a16c2587c0c10d722c3a5eec04b02752d865b0802896732ce431284bb0c312bae05880bd09d105360a6810c95b7191c56d434f869e18ea3c6c55d1c651af635e8b250f1a2baa5edc9950bba25d25c1c6030be92df65b58b7d16f6088c5c146218c8618825ebc5870c0617d415ac2b516012f4e5b58e2697a32d043144bcd9cb215443a087528c27162c3094bc996762eca582c18716092ede16d829c976713dc76d4bb185b60b842fa4bad8b0e313430182b30be92ea61c88b8b9716389a5ccc2db05312b760598adc972b2cf45c8cb410c4d049e00b8127161d2e3e111829e83bf077c08181589717161c7368b6a970f0f7c0144b8381860a625bec5870bea))) (q (ReplayFast.packedGroup 6 0x170c1f384230a5a0bac2e1804f06fe0064135836102ae0c4472e437f85d6170c1f383e5084612e430c85eb009e017c5a3843d05c602ac011837f07360cfc29d813686ff170c1f3837f084510f628b8b66809f146c027443b82e62262027c3e707ca170c211805f009e351426c8ae7187a375c13884530a42145c291843b1aee0b8a21dce5d06322cec24b8093073d0d0e59d8e5c809f0f9c2e18423009e0c141a1404f8b860f9c27b8b5f09720bac30c8e4d084602cc04d804f068509ce139843b116e045c459443b8226045448f427390b220fc08c8854809f170c1f384f707ca108c02f826d04e209cc02782e30a4235da027c4f716be055c72e853b1676114c09c804e87cf170c17584b90c3217e431b83e7045a10dc13581571cba0dfe138834388aa18b215ec1e1021909f631e82218c062eda007cd89000e003c21341dd909623ec08b88ce82e719643f988d481db14bc01a84bd0ab218fc32a857b01da07743208ecf06f2147c28d827d057a05cc4fc89a113be28d45188899145207d42eb85771882325c39583431b1d05ce15e81dd0c7e00d42bd865506f2146c13e851f06e63b3c0768173097a156411042bd8c7e00d429786550a2a1bd471385871bfa092c413824504ee18ec3138bcd0cae0dfc1ef85f884430af421d843d0ae21c8c39286670e0a113c4b6887112ea26540fa83f90bae0882227c1170cb20e743b8885e887b228408b898c887738fc38187230ae2228452889fd0bae0fe45fc844f17c50af652688a515ae264a13ec6030b1a17420eec63f0caa1ddc30386030a2a35dc320826a81db15ec0768175079a077410b425d8212064a0b9c64102e506de074856282e718fc32a81730a5e0ce409c81b7072200d42bd8515095e09f400c80170646097431d427d8c7e19540b9852f067204e40db8391006a15ec28a84af027603fc12ec25d0ad635fc60785eb1ae213a212ec5691385072e5d881c38c0e189a01ac03513f615a415e40f983ea072c2b940d9822617a201ac62d01f200d407380410a7a01da01ac6250eca18b4301851b006a03e413e80d9088a110415e81e903c62dbc58e852f18ba2d242da82d506861d0c34a86971b061c040e1825d16a600442f7842d093e2e2215ec6250c5a18143b286f50eb509f628f851b006a09f42228441161909f628f851b006a09f42218b1081b31bd4312862d0a3600d413e844301b22dc41858d4881b3146c01a827d08862da437a86250c0a1d94316851b006a3a3413e84431666036424d830b04e2352c5a581e30e222c7a13ec6f50c4a18143b2862d1d1a2e3465d80d11a0e1fac6a58d4903ce078c6898c67190e058413e8277199200c43ab427d8c5a0d0c1388cda81f3146c01a80f9066e0714690843f17190716221876c81f318b428d803504fa03e4683843b19f903e621e844119f500d637a86250c0a1d94316875b006a34ac07c8b8501aa18b40e081e703d207746328d0f196e05846818271105903e601a862d04fa340a01ac62d006a14f4073807704fa010467c844719fd00d637a86250c0a1d943168e8d0c0600d45c08b2b088e2dcc250853501b215ac0e281e703c614bc5b68b091632317407c8b45057a0d0c24c874316fe1a3c77686a315aa06846fc44a18c5a189437a84a103c60c2c6a544a18dd211bc4bf852f07c739b420c42bd8ad607140f381e316da2c243888b18806b1134250852f0dea189430287650c5a3a3465a8c5f083211fc15e8cc3006a107c1f183df0926009c2fc82bb18d100d6068804b008e308c5ea816316ee00d2634c419083e0f8c1ef8493169a038477542bd809a0af420f802707c60f7c604838d1699317e3168e2704ee33fa62ec26d1c4e19041358019004e107a62dc4ef103d3166133828698af08d43de4c55898a15e2629c2351899314615482a717f92e8e1828626890f02142434b93888a128244ecba3172517362c2863d0b9a227462641f98c6607e2627c511083d312e13385cd0c6e0d5a623c423095a124a098c411026239522afc4670abe1542622c11106511b3615886cd0b41310e73585a2987b0c146eb47e184721f82247c48f1c3930e6135827e98670bfc131828683ff07fc3124c3189c618b2617c60b0c4d11f6322835e87d30fa42a5847c985b03fc014413f8aae04fc2a84c2b80323792614c2351a712b2e565802883ff12ec0ff425988de0962613c281050601d41bd4c2581a6035c06d8b2e984312ec36a4b838b1a2e0a5f3c6031c2d2eae3218ab10b1e00a2064c0c900cd0a8617382a097430d940d2c2670501068e1fb859c833f06940d1819f175506965d081a518d52e4e5c98bf303422f9a032c03100c91b5617686148d671acc36a4c1d9d2e0a6247ec4ab11f9306600b8c18973f01f403d8b9e983716946044c19804a10721a3c0e5042d015e02b89e7111207bc477405780ae242c0f688a080af07d40f8885280ab015402b8346981f11bc2ab46d381a61b4c0334c0b8b1e2cec5914c09809a0932601c6090b912ffe1b982491c0616a25f0c6370b512f4e1b88bd297bf0924626458f8b1e10cc2e64bd78bbe34e25e9c249104e350c2d4833f07c6012c0908028828b0d141a381d102891ece3d9850a979b169c5a6848917152ede2c685c896fb13ac23484948e831d0430285f28407080c1d683d288b70c24626862d0c4e) (q (ReplayFast.packedGroup 6 0xf0424e80db059a075402940898dea14b429c87630f321e9c04480cf9dbe3a72044c6f50a721e9c29687690a66208c05d87a30fce1d8c3b381f5108e193c3a787270af212743ae801d002a04dc05c80b1041e0024030805f00a20d843c780cf028202240af80d517d62fcc12a867e811302e40588763041e0222067c0b901621d8c107806100be017461b8c3b0b6a3102029c06100b62acc0298a7c817b18e428940bb8b5e033c02f80610b9602f405d875a90630924713480d85de1afa067c06100be20d406788308ed31da43c4c6f50a761e223b4caeb101a2d6c5a987690dd52d6e4da883a96a702e4058815b0eae085a594c05d00b605dc35e8772936b14e437a49b1881a37f21c3c63b070e30720bec17d171a2ca469541c58be617e41738c1c82fb05f40e28b84935f26d44d784c5136126d626184c713692d3e2698dca91a3234432b44a1989a107a007c00f001612825a5c07900fe2e922a5c54b096a2de25a4c4f50a252b2e56d8aca968b18ec598c4ff09fa00a2591c291096e38a258fc4e50c552c7653b8b1993323aac51d445388a6108a586cd330be92c260c884ff0219073e03d81ce958f357c5638e4c9607008471b4ad580b600f4616486f8b7a213c08c886e94db314454346b394e229dc2e98a6682532cec09444cb8b1a0f921ebc07d00f22efa1e3c4db054318b424980e1006d090e1fd86af1d6500de24980370921068e2eb81a28217042c3594199860a09147138627073a0914265862d04860a820cbc3d70ac5042e0cc810b004a191c1e381970d2603040f18b1503c22b5421b46d1967600a42ca8edc819b0334368484392b614ec421448f896e11d221dc245060a16b431382431c4e18b4150c48f054105ce0b9843b14da2402359c6370c6a0d0e0aa810c85f3183c70b42e996760ba20fec96511ca04644de40d781ae0be435981fc85d3191c1748342869f35dc1a782670645064e0c9838f13852ba647985e3122129b6089898689d708d415dc9d9139a36e44e94193871e0e6415d896503260e3c1ce88e514da0814298887e85770e3c0c989d884af18dc58041938a6a0e3c1cc8965072a0e3c1ce81930a5e26f44d688e509ee046412b89b9138a0ca40f881a90dc219c40d781790e4e120c760855283270e3c29c819313a909765fc815d1881064e29a852f1dca18fc27b839d071e3934607846f0ab215a412e8193166218ec00b85871bde3b346af82bb012217dc34784ea95af23dc7558a1495ab0d3c1af4ad189b618b2536c8e5137a3aac4ec48798dc21a743938169089a15e2421c87911be045c42148798232044c43c4a639a6609ac1758b6094b7147c7068e32941f28c47558910888305e472843c7821206620e2c44103890df61e3837c889f1134227449f81de127a0bdc0ef02f5089e1138c1a819300b4064458f8c86163a101c3670405281e03c8b9e891f038c247498389ee2fba4c0c31d16b50d7625d835c86ff191c58140df86fe0a1a04bc0df012d23fe0248d6e91fb15346a648eb85ce17bc71241c98c620722442c12f024605221bec37d13051be637c81ef03ea23aa37cc6f91109239e1fd8f128c3f13b46ba45fd8e5a3b4a179c2f30bfa187a186c30d1861234e31e8c4d04de3bd2467c1f50ae522ce745864c91270454571486b97ee3b2a352c6a50b392166175828690ab0cf409c4035806a047a023c419083e011c249449f8962127a162cbef08e203142b48b5e85430b141c782a09097161c5008098827f11bc09f84ff026e012c0218ecc905b17e42f982e70c2d07fe0ff862c8fe7012c62741b3816e02d40d986168ebf0a5c11942fb8ebe0bea3f8c4f71c991dde11c8e748af715ec31a8c0e8edf16fc2fc476d8bc2177c509475b8c861c223abc5330de9000624d80008e8718dc18e831b15a11cae089811711cd15de278846f027e144a15cc5870af614947668223008a0ae42bb4725881216b2011c019004604da388c04b1bdd0cee19d8e8683bb07743888115023221aa388c893022626020b6c16d06a9158e2b1849b15d11b0612f8b2282030404360470586d6098c1d58b1a8b47169c6fe85890df506c65a3863a82d705ac0d885a30bc6177452d45a38362298c2cc81b114d90a7e2d185e30fe1046e0138299053e0b9c08d47038b2a15ea30ec4c50c391c06713804d1bf91a5e5f38b831a8a3bc220dc41b104e38e47648a068d2b180c5a7468f8c0e37da1b1c4130a2504ae188836302560cfa32cc31106c6394a2f4c4310d61174618883631645170e2188ef48b7b16f408a811711a516f647f811313090a9602f82eb0edd06f60de8bc7176a0a945e245a38bc6168a148c2910bf116ee76684010b5700a42ca82970af711bc2fc4577812a02d40718d5f05350aa60718094854f18dc3178356837b06f466e82a9198106f615582a7197d05ee1708623061d05ae0b581bd02f6283a045c08b0c2e12dc2fc405380a619fa2b1c443087914962c385aa869705bc0ac85190a4a0d2a057c0af0a2b1adc2ad434f8b7a171431d41b38b7606ca083c31d020e0d3a250c007084d127e31184ea8933360473e444f806210f606a806687d312d41f4422d891223f2115c30b0c5a03a4144404f809e07a411583b103c238cc4e1422b85c608ac11683e487cf27344e9800d13b10f9629085170c750dfe0558288809f) (ReplayFast.packedGroup 6 0x7a4278855707160a541c185f1011b2ecc1db405993f613dc506800913f601642378be7141628144d98e4d00ce0fbc076800d1425019e0018c0f031e11bc6af84df169e1a3c14a85f680bf02342494059940a10644fc89f707f626cc02c88f3071e24d40428a97013a010c553838d00cd002650689fb1366002402f8391012e104415c4089882e3b8c289405f93f600242788a0d1366281404b8e4d181e06441c789350142017c044803100860d8a050c0030b76104c7664097942227dc04b89fd09ce131402c89f713f6002427889b3071e23cc49a80851536027476380430a25025e4fd855d012d017e5088a1313662f5c11c805e812f27ec00489b3045223cc2a18541111a284c102805f871a25d2004c003141a27ec4d980090b0e017c043c46f0bf20e4414b82b9082a100c59880290322303a02fca0d0012017c4fe8a11136627dc27384c500b20e3c4798935010a2a6c02dc09d1d8e01142924059872226ca004c9fb09ee28444fc805f140a002404389b3141a27ec1c8838f126a23cc02d80890b1a282c2e9805912ea04643904089981e11bc2fc8f0f052a0e1c25d863d0c2d016e4fc89b314261db41c68ae300b625d2043ca0d0fe227ea02fc9fb0aba017a040c11915c5017e0018a11141a27ec4d980810b0e017c2378e4d04b217e4318863905720a5c20a8b4480bf284402f8081800627ec50689b3140a02042378e4d0aaa18d427e818f0bf20a542688047808e357a040c9f9136627dc1fd839107160e3c1c688f313b624d44ba82f7010a08e43664067823225d2030c7170a060fbc6fe405f941a161c4fd8e6d1cb21542004ca0513f227f450889f709ce1064004405d81020a2c716405b82320e444794059871a26ca004c4c50011014e08c867080a3000c20e8c0f032216aa019c63b0063000c2df401f86e6195200ec085152500561ba83d280130fec55f4003936a000c1cb80090726000a004c015003a002409a801f000600c43c387a70f9a044c378803307a214cc41181ef154500ce05c80b10dd614cc1084031806600243b9852d00660024018876a80671f3c019852d040a1092019c00900633b7c7544009907614c429d83f11d3a0144004401f803e000c02f805b06ea0a1a00fc05f00b60a0c11a801f0f0e00cc3e68053006212f4030805d0a5a202c08b832b0dc21c9c40a853310461fdc27b8dcf0ae1007e02d805f0506014c01980310a6611642968235097a208c02c8015003e27cc2ac85b30b4e09341ce80ce80b31ef43e040538066017c02d8283046a1bc43de854e80a30dd40014031806200ce001805f00b60dbc143403190761bd4030805b0062193c3a387170a5a1f040338502806320ec02f805b167d00260048003021e2ca41038aed0726153a017c1150485004604282b0800b08d471340038f121bd429987e716b6208c0fa8059010e1f9c41181f501721d8c0588217006600bc5ad86f501760024030805b0a5a000c5978b2b09362ccc2da880708561bf43d986b7022e1f2439487d30282156c42340038fce208c0fa80b90ec602c410b802f00a60674004815f0022000c35a86630dee1a8433780c9000a2fd45d781b51d0631ba002c6f50a5a1d8c3b4800900c2007421e8005006201445f9833b1915014624d8426802300bc0af86f50a5a1f9c41181f501721d8c058821700662d6c004806100b6014400e8015064a04ec33e86bf1d3a2fcc5fa81d105aa30943b0849b0cfd000e017815f0dea14b43f3882303ea02e43b180b1042e00cc3b48009003a0b3c0448011000608742b18bf506763232044c033104602e43b180b1042e1f9c0fa80870dea14b4017815f059e1da400e808901420cec12a80968143025c2da8c8e812f1bd42968b5b017616dc4034089904602e43b180b1042e1f9c0fa8087059e2d6c018823d001a0d2455a40878dea018402d806787de1182019c02f0ec600243f380b90162018402f805b0eae208c10b81f519262c840af8beb00ce32540438c910066065a043c0b90ec602c410b805f00b62c840308c9316b61da4004801d0a222f7464b833b064a3224018844f0692158c33785d50022198c11e406790462d6c02cc4bd1c9500be02f805d005e1bd43b180b90162032c6ec8c36805f1f9c37a808900b202840568097010e2d6c32480530ec61da400480d50e9e1a740b2802f00ce19b46c6825b06820e6c1bd40d58c9e2d6a02cc097010e2d6c3b18009017202c4030805d01961d5c10b8c3b00b2193c6e087e681971f9c04486f4812f1f9c37a80890dea1d8c05c80b100ba016c6ec8afc810f1bd43f3808916b61f9c32787510de61d3c34e874d0cd2014c0ce8763001202e4058806100ba014400a816502ce00bc0658c3b042e36c42be856d18c2318c06a849d087a0ecc336866f0cee11fc33d8715099e1764287808705e62e6c0e780971869032e5ad87e70c9e1d3c34e816502ce00bc3a886f300a606743b18009017202c402e85b50196085c6d8856d18ce035424d843d0cde19dc33d8715099e06ec2878087173902260fa85331045014e37a80bb0ec61f9c05c80b100c2017c00e8015041e14e42968533026e208c04481f100a620bc3c3880b022a2fac5f982558b6a2fe2029c6f50a66208c04487e703e202e40588763041e002435f864f0e8e1d3c3a886a90e4e1bcc711828d0af2))))) (q (q (q (ReplayFast.packedGroup 6 0x1054201808d09a63ac2101c36702a2169c6fe85c107560c246bc8e5a829719240358ecb189a01342c2814b0a92066c27781b4811b03141b381511ca609641d6808909be02320d7c79509b61c4c1e340dd8ad60374257862480d70d7403585dd040614b450240f78c9e1d44379874f0e4e1d1c35481f51aea15e435f83c1093a036c0ea82cd0d9e1334340808510521a8c0d780f702fd0d761af835d040622945188ead071a264a1afc06b0bba080c29d8a0486bb080c4e6406b840601ac52f420380d617541ae835f075e14b410143b1840a24521d7c8a9146a3ab41c6899486bf175403589d286bb14ec101c06b02db17542f18a0a82770c24101836707a604ec61982eb02d904ee316813b07a50a7614e85f6869313a43a580ef07a50236046862c8677182421a85c6854f13dc2b48b1484b724444a280851435095e3018624842f0eb41d581ea83f313c431d41eb89aa138c044414f875e0ec4044414182660f42048c4e50c5901ae32282a704ce163c035836506120e4c1ca828118b200fc062835b0282378a035c267054e02440a7806b0c8a08844cb414f829610aa035c091087a0a9c035814b0122113c2958ead08ad01ae0488499054e052c22781f504ce01ac2e582570c8a148c33c835e828318d42938be880d70a9c30580910296099c03581410692053c28f847c829f126422781f507420ed433e811307222ba20a0c2670a3607e2035c2a70122052c2278ead08ae053c277860b0c12099c2c786450b72184458a8141011208f403580f1050605de12d8512829f024424c82a70296113c756845709de07d4133858f0c8a18dc18e831b018a2034078851304b62b5414140f1809a2822048c2a7029619141338221086217a40a78ab103f2182c19d81770692265c0448073054e138c11e84610a5a0a0c0e784211812024407881eb0a66156410b89df13ce222408b8e40869315942b4835c842f0a9c044823d00e6138c14184610a5a147c0e78c0906be108404883a10ff603c20bbc5e90c160d2431a8267029e10c43088b150282022411e806f09c60a0c02684608297099c322815106d62ab410b8b1b0296141c12b806d0c160a14589804902ed10ae1338645085510be1828dde829f182421785ca82970d941848c59174200fc13386450296053c101807102920eac601808888570c441b0842a8677099c322831106c20e341ad833b06ad126652685e313f9115e4fc85e31461113e45285e3111910f64ed85e313d90e1e278838688570e341ab835b16b2079416f8af68677079416f83b518b2182c42084570d61053e1b582670c8a3744625835504ae12e40a7860b011208f40388c58854f0a9c19d85df084f1754537441b8a660022153c33b0bc6002420d833b0bbe0d242c6853b0a5a0a9c51b8427132d0a9e1b082a6884f177c7568eab109d106e20d833b084b178c004441b87360d242c689970676177c133843103f22ab41a4858d0a5a28dc19d85df1d5a22aa1f8c2cd0da50f460928028876f0d9418383d282970c740a543b39d5a28ba153c2670b1e19141a484310bd218dc2c68591054e308436a84b10c22353c0378285039e11821c3c81b1bc50cee53285d914be1794004833b14c10e0e089887906510dbe0aa80ba8257091c095434d818a0b121a4c26715050cee133858d15050cae080881e843713e410d43018b1a316a17ec6031cb50056106801485e718343078088843304341b18028842b086410a40e7850a0a04073807685d30b8442c42d9803a1f920afc30702bd0b5e070809a8007000c5a442d5800615ba169c003169d0b460018b44859f000c59842c580062b2a15cc00311a10ac600186d084b7000c47f425980060ba212ac0031109090e00182c483ff000c0ff423d80061e4a114c0030edd087600187428203000c08041498006052210dc00315e1085e0018c0a8363000c0d8420780061a3a0e8c0031b39073e0018498839b000c5ba41b580062d720cbc0031c71059e001865682bf000c17e414180062eaa09dc003069904d60018bd28253000c20d40d580060b4a067c0031305032e0018b868193000c5e440c780062d1a062c003167502ee0018ae48173000c48740b180063b22056c0030d05028600186fe812f000c6a4408d80060c02044c003018900a6001802880b3000c27a401d823204544324009800626cc3fa87f913f6283400480590b0e021c4fb80a109e2022400e81890322063c479809708e211cc2a6890f005218ec10d82971aa62d8434780c7011a0e3c49a805b010a2a745488a951532075416886c4811b000c506800900b226cc4fd801d0322021c050858709e2022404b847300520a5c5b08607121e063c1c5808c812f000c0c8858709e202246f68297033600a200ec0031366016450689fb010e02841c5858709e202244fb81710aae0e3c2398935121e025c1c48b6105ae0e4409488f300b6007204bc00313f628344d9800900b2021c05084f10aae11c423985870112243c31d8d53071e24d44fb861b052e17bc04b8391005223cc02d80f3010a2a245508a951532129c16c8601039a39fc39c40878006161c04340a193f613dc02c8a0d0b0e028473689b300b228341c08dec81430164506858713f639b42ab406780ce1004209805080b301644d98a05071e24d41c689750f8a14bc509409782e2) (q (ReplayFast.packedGroup 6 0xd7e32687470cce0d7a213c1d9024e1086029864d0e8e199c298835e87c30fd4004428d851a11040d443d9847a18aa1e9c3ef1cc904d609a824917c10f460f7892e879317fc3958880878f14b4004412793aa0e3409343b78ee22722093c64906f6049a16cc86f0b7a225a00ec01d05b2231a16ec2dd04d50b6e3c182da866f10442d640d1866e1c3425189e28003034400043b589b6125a0a6c58902990ebe03d8b4a86ff13cc577424389ee090a1b3c4430ac509861308284866f23a442481f512090b6e1ec88ca84b3010c37d41459472245c44988ac824f014c55e407384c20a04142823305b601cc18740b193a217544e5405386ce014c1bf825880a7014c2ec80b1066e0e444e740b1824e014c2ec81450162092439283930c9e1d3c52788a7143a27bc3938ade86ff092402985d9189a29aa058c24901620dc419f812102510cee2138a64866f265c19d80530bb2049c1bf8337081a0f245214337866e0dfe1b381270c260cee4cb80530bb20dfc19d8a3286ff0dfc1d5cc530f790dfe02985df06fd014e0298a72870707bc2bc437f9d52176c516436780a629cc2ef8a6085970b2c3694053824e14b402943538a8e0dea108c5d513a5014e029839d06a6014c1cc821086bf28e44cb8867122d0d660c7855686a714ec093435189b2125a029c1d900a5085e723840d0306023631a808d032d02c631b8315062e02c42d34053824e14cc0278127042e014c2068547069a350c10980570c920dec557405380a60cda10bc0530c9e1d1c38b83371472140c282891707de046410b433794d6175453042118422265a0bbc07506ea0c24144828701560bac313414f8ac208f2029c1d900a50516299812680a7014c079c38d13a9014e4cb8127087216bc30d83370b32179c39a868d025203cc62682350c26013c02988d9064e1b643728a39029e0514127817680a7049c19b8c4d046a3b2c1f78613064e014c51c434d8716275219bc99715e6298212bc3751d7d05de32185c2824f00240bb839907360cdc2958127066e17740bb8257069a066c6a1818307263b1c0638135143a084c4898a4f0df22a2c0428946824f05dc19b834d0822398c2d68125024d0cde2ee817704ae0d346a183ef0c9e1d1c38b8503146505de00489970bba179412b8a6906a2095c19b81770bba150c4898205114d05de19b834d04ae17740bb8a1d149e130c4f989cf0ab22c0c5214177866e1044731810f02ed0cde0048337132d0cee33a8ea8866f177419d825707220cdc5558a3286770cec00443518c9202641a6c5dd0bc6095c52c433b84ae0d344b085dd0f7a193c11a87470b5a1c5c1f7850306750d362ee85e314b10cee12b8a32866f17742f1890d14563aac4c743358af2132425f86ce861b2e4c19b8b73088e2e0215bcb5716ca111467f429b960a052a12bc25717be095c12ccc4d024708d409142578012178c530421d816e0c3a07fc0ff026d085e6a1899684230c944368ea882ef20842d6414f822e1c2a035c2cf0aa1013e0358177029e013c2ec8a6a809f013c0358a7302ef191c2c38e271bfa04ec2608827029607340e783e1063207120a7c58504ce163c5938c4d0297209c125802882471ef44cb404f809e14cc091852b009d049e0cd85a70c6a18bc0bb41238c9201ac04c843b024e01ac02786490132048c0a5823506a21ef45ed412780d6013c32480990246052c2d68e27024e01040a7862d0c4e0a0c26b8ba8829f053c027806b0c4a192404c81231c4e052c2d4897f1809053e03582ff061616b402786490132048c0a58e5909ae11441bf80888297209c3ca8ad1078e14340d78309061612dc15c8e27040e092413b839f02a6053c38341239d9621ac2018c4d024618b415f82571d960134323858506760cd40648479078d048e2c2814b0c8e0cec26d84e51cb20cd4044843306fd02360918512809f0234296806b011a04a4027813b03b30e444ea413b8b0e2c9a027c06b033201ac046813b0252009400b8827043a191c0aa81d91a860d8472e835b04b20e346b18b39076a1164312804f0c210766046806b025205540ec8025002e209c10e8139069a161c4ea8b09148d076629d808c827704a410e83650612396c22d830d0c5a085c09d83d3072e215410881d903ae2c1c086426985360b6c23142038c0a1c7a0a5c6450c1609a42e4408d80d6186c3248099029602341af82b706a2015c1018bdb06a622343fa88f313fa1fe407b43538bba22a448a838314a10d464138361062209246a185a9067e16240a08358856f0d941848e5b072a116c3168b3d09621d2c07483b716820e2c14385871bfa0adc5c5835106a607e438f435f8a6201ac1b3835e87430f742d34367862204d21afc64900d6052c04c8bdb06be17744fc8eab11e50d7e51a8eab12290cd62d38df50b510ae60148197029b100c2d3408d811a052c324806b013215240cd84111cc6191c2d685a71bfa06040248335032e055430882b9029a0e8402b8e3104050ae60aa8647029a0d7472d408d8a6201ac0a5808d0c8e19241af8403082a03144138aad06d600a41318e5309f60d9c58b8b3903d20b4c31284bb138e161c15c436788a23bbc312435f82a2191c0a5806b0c9216b42d38dfd0c6a18dc2c48aad029a098c1368b63162e07a4169862906bb12ec4e3420393e217744ed408d8406) (ReplayFast.packedGroup 6 0x27341fc8127001a0ad44e940b7904e0a1203bc393071a0e640378023021e0cf44ec8127056a389c059404b884610dc013830e804714c400fc06f07320e6c00f8077004613646eb830b006e136431284b7023e11bc1c689c280473aec1c6801f0096008c06380b680970e340378023018e012c1f7801f011602f411a80c2818f09242d48637067d01de03b853301e902f619f8315050901de025801f00de022c03b841914ba0924142407780de007c025808b00ee30ac60c82850662073c31f80bc80ef09240c18076817b012c1f7801f071a0e4c4ec83e71062049a039c77f0456026a025cd431d760e3400f804b073601ca05bc009088a26f44e683f90079012e05e8023803e0cf4011804b018e209c05b40c7871a007c01183ef0096031c1f3404b80de007c19e80230096039c03bc827045601dc14240e780460e6c21a8511004500f64ec8f131399008e07a8533067a01bc011803d045601da011c33d0736039c011801f050903d61cd849881cf14ac1c980e7024e0e3429789d881cf04cc037833d0456049400f852d01ce01dc6998289083e08a424f842302f9032e3018b831732189a045c0411a821fac03b401f8726007c1c6839900de0ad4228406f811614ec045853900dd031e2a2801f07360cf401180b788ba0a12037c06f018e0fbc1cd838d11ca26f44ec887f022a16da037c08b0a720e4c22b806f0116350c1c6839b019602f405b807500e502de1c68d4300de032c2758399071a0e4c05b40bd817a144c11f824700b1032e063806f1a860e3408780b2818f14b404540b3937a11e457189d880e710c443f406f871a2754059807301160e4c1c68399067e0c54065806f018e0be44e140cb8b1a032a039c38d13aa0e6419e839301160ccc2c6807301ea01bc19540f58b1a0e4c065c0f5051102de19f8637062a10f45d881008117002406580b70492022c1c68535046a0a7a05bc08b0a6a02da080c33b161a09fa05bc393016e115c713813702020e641c68419025a0cfc21c830c826f04040968511067d02de1c98457016e04041c68441025a118c19f412d87320e341c98637062a10f405a8bb1099a2c3414040b78726115c05e812d024a04cc08083990726039c699841f016e01dc10e4101871a04044ea40bd817a0cfa080c38d1062032c045801f073614dc00480ff91ca26f40d98366819714ac045c0f3011609241c680b3019608d44d989cd13a626f42cf87310e362012065c38d011608fc059824704920cf411a800307de030e29782e881670cc4123823f0341022e07983990196022c19f838d0c6618e431b83170389022e0a4833301960e641cd838d0726022c16e8bff0c7e14f43888137004602cc2cb863b01fe13dc12c40b3818604dc0c08023027e040405940c3807606dc24b40b38166030c10d41018c6a040421e8043016a0b8216ec38d13aa022c71382dc862f11bc4e142dd821e0e3416e408b82920e4c096852f026604940738d3308ae00c420f82eb01150b865be849682930e3400f8c4d0012043c0a4836681970e6c0658bff0a7a0e3400f852f11ca26f425181b3822a21fa065c38d13aa0e341cc81b3067e18dc3198639038a0c5c18a839307360e9c21e8bb1019615241708a63093601b413f43a7989a0e4c1c6839b073206cc19f8639062a0c5c31b8633038a0b8600484e7139a032c20c89bd07f227144d78abe8197144c29880cb042621fc02086bd03be37fc0ac80c1074d06ce1c681b313a905261998c5b026604940a441b38666043c1cc839b071a0e4c4d9892913b2133c4e985dd1c4e0d9c09684ef02660494073809d1a66107c0de81b305c1133e626830106cd10fe592843f193d13361708b3705010cee05b82e106760bac13f44c989f2197a220c2490a4910e62c9811b823610e205bc0b5016e185a187c59308810ba623c82e885c30b8418742e9939a1ffc4ec421d85d2185c10e80de853f27344ec89bd07f20a7a257c5dd0bc6297a253c26d0c4d128e4e689bd136611141fc86af0b390b761b38008850b0a2416e828485f3163423982f885cf17e417385f28937149406581c489330e4c1098057155d097612e86b288fb07bc0f689e4886323944ec8479112626f20bdc59b01a103d621880f502f61182061c0b30ad63554061833a816702fc059833a88f3273410889d888e3227c0f8888688c7043c1b3c9cd13b2178c1b34457824e29d2228c12713b10be62fc82f9053110fe21f8ca0889f3aec2a4444593a6175c4e64437886e3bbc21180c305390ad65c1858d0c060ad2220cb4d0be50cee1878c3884bb097419d443d8532022a21dc031058910e623685f886cf2b8c4de42bd88e2383a12ec5d90bbe297a10dcde10a51058e2598b83084500b6016836682c309740b1816117c50226316862709be134c1768ddd057a02220d0c58d0435067e44e8ac3087e067c543843903422f9210dc621043600a221ccbf1087e2fca0aec15d1621022e04585f485cf0b9c14c441f806217d20bec17d00110c36025841e826f009400d813682fb0c340be42b7856e2da468384431a0510d602587f3004a04da215c69f02d1007e31e801e884f08f43164421832e0ede0628edc811b10440464135846a0aba093c427076e04d409343b781e610ac4cb8127076e0e4421043b780a619343a38667076e2492215c399084d))) (q (ReplayFast.packedGroup 6 0xe540d9820d14620204488420d95ea0706348893b023222fa0d9c00302a304044c94115800604064c388e712f5035e29f800880e301c4183828880e72bd44c4401580ae0c2400a80531bbe040472d4015872a0544184856d0776396c301860b022a056c1ba820d071600546768ca900e634f41dc8ebd19be070416480d6822b0c246ef80030a5604520a8c39502a104063018100822b015c09c8173022a10646008c1f036608e40b5897a8437000c1a7421986fe0862101c003184d07fe0018de282ef22fc490820510bd054602b815106ea05dc10d864b0e8e1cb4101415180ae086c04d864b0e8e199c00181ff02a22a7a0ffc85f117e3a8c49041a38e5a068c3bb81fe834725ec4ca81a30011080e10181fe84370e2c4e642038c961d1c001815101362f3a0ffc949126a068c49b41f98aba160a0a8c77702a107be4738958839307244bc41eb923a239c48f41e585222c8c23a41cf87f6261a0e4c8e71309071e57a893683732bd40d941b787f6256a0d9c93711ce24ea08aca31114a244412d864b022a1d1a0d6caf5130d05ae1fb800882a32354042897a828303a459e40b185ae071c3164057828205ac29680b1144206cc0a880b1021605ac29886510e9e1c9c0048057035906ce295816a835b2cd452940b1816205aa0a1c5250b0e105c0a141a184be1d7a0cbc5870bf2080c5b0418180420e7a0b5ce270006042c1af41558102245a0a9c417080a10820a8ce27069902c62c38525082e02c40a1c405076d050671381d88163389c0588397024d04ce32687470cce07f419440b181620e54099413783de050a061c0c30ca104ce0998e270162000c08589970d222af41ba8894826702c422d8e2714e614ac7138a210006042c32889170e8e291c3878667132e252c5298329098a043c1e984868257240c4c48205113504964bb8205111d046e3218166822b045435481ad02f21e34520410b9c4e014a07fc6030ee903d60cb82d081e70b4c31640c788463bbc2fb40c383de030a05dc0ef09d1027616181fe811737f4029401f81160a0a001c38d026e000c4ec8641003d026e3bf82d70076026c04e8283016a006413540038732000c41880f28163389c093404b94da2fea001c1370162000c079801f00471914133822080070e344ea838d000603fc07a8247047e02c40118311026e0b1405d859304c609b41cd80c7028214b40258311058a18b4092810b0235049615382d2818f0cf405d826d15a2113c26c8247047e0c443168625061609b408d820702a607241aa837d0219000e07a8023026e000c05dc247047e0c4432382c506b6164c1b7400381ea08fc12380bb00460c4416285930a5a10740a0800281770e3407a826d004603fc123823f01620c4409b82c50c4e17ac05d80c7089d02ee05880f504da18b419e824700460c4411f82c50b2618d41318137062202ec0f58155021a078472e40ff81fe008a090c2070be903fe18883930cb217440a8812b04c6048427d810d071a1b7207ac023026e395c188838d0c8e03d4099812501fe270a07ac0230c8e0c4409b839b071a0e4c07a816b138503d6188839b06b6371c07a416b89ee098c0b58a5b1cb9046e018811b005104ae09583110ba2097c21d416b8dba2ce42a940fb805211cc11440f586220d5c1c98e57071a0b7c1ad80fb04fd02c6011831101ea02c4079858d1db902c61c680b081ef07d407b410b8a5a042a07ac023062204dc1c980f50c8a099c1ed80f306ae07942c6838d16b20b9417985f481eb0e3407a4161897620b20aec2a9092103d6011804f072603d44ea40b1826e2af40dc80b0827f0fbc789413786c2008a07bc1ed1175030e26281428047007c1b9839300460924713845680470e641c9838d004603dc00f837313b2049c1cd88e5139a0dc443f82b508f2274c09f81ed0c9a00343a883ef0de60f0c1778ddf018604dc4e1414987de15da09fc38d072626b209bc3391cc903de00f837307260e34011861b06e204fc09b89d910fe26b44e281f505461f7c3ee899d07460e9432786bf0e9e1c9c07b839d11c903de0fa833501ed04fe00f837307260e341b881371252271443f89d9135a07d44ce87df0fba0e9432786bf0e9e1c9c2b98579093a14545674137803e0dcc1c689d9003e0e4c1c68371135a271432787510de60f040fa887e811f11bc0478242817b180c05e40b388fa02cc0fa8908825b2d0458f4101895e002207fc03103f102ce443847d11d9008e1c980b31062008a07ac64d0e8e1d343968669138624a44e989d7137a26b44e6800d1a6a3acc1f784bd1abe26e2011c39b004502f62c68a8c8047008c29680bd00460e341c9801f06e214cc109887f11ca26f408a80571545039e2828a268197108c36185f2818f37ac4e140238736008c2958009071a007c1b9837101fd02f619c801e807b010c1544023803e0dcc0118371071a0ce40b586bb07de00f205bc47110a101be0b0815d15f1008e1c9801f06e6008c037832f06021142059c01f06e6115a011c31300de007c1b98393004501be00f837306e21522011c30108ad007e00f802300ea01bc1248c4d016d01be1c9801f004614e403a853100de0e344ec8127018e02cc15d810f046a02f2063c399071a032c11f826080ef081c1ec4023803e14f41c9838d073201bc0118077018e030e00489bd13b2) (q (ReplayFast.packedGroup 6 0x1c409984d9022204fc6af41338c9a1d1c099893b117e3aac4904133835a3b4400441118c9a1d1c3338073127622fc4338920807b000c01e85e3078e00f402985d50bc6177c038807502222c6201ec0030079035e7898149138500f61ca80d70106035c01e8996824b38ec2bb403d80e23c4c1f789891d9a357c01e8e6481af0e2c06b411195ce002206bc0d712ca2bd4755893a81af04cc46140d39cea257411c892280e3000c0098c5701a60eec038820303dd034e0698c570025034e03885df01a6080c4b540d380e217542ef812b00a501d648a82fd123101c66148013800601c403a801300ae24441028531114902c6027869080eb015c009899280e3015c00980659222264c7558a30802b064c1cf401380060054009804f00ca0e3c0d1406593720056001801300ca013c00a807100ea004c027838f01073c4c1f78691021e399457a893e80eb23544b68f1307de0fdc00489890c9a13c473287470e9e14fc08786a90e4e0a344c640718026013c041804f0d22035c789406580e202c4009804f1e260fec1fb83f3001204940278f1307de1a44087853f1cca34e411b823b02d6044c088887b137e1f5c3ec85cf06d601d432d8a7f0cde034c032416b8d22043c73288e0824b0024009804f10861a4206bc16b018714ec0b940b1802601c402780b1009e230c78983ef07ee0024326895d0e8e1d3c2788e650d521c9c29f810f051a257a058c1b71e25026e57a89288107073c7894071802a004c4ab88dd009e3c4c34883f70226269429d88768027026c00981b901ae004e04d80030026177c0f787c5048e253202ac649163a2462009c0150162026c0018f131a720fbc1fe83fb07ee0fcc00481c70c9a1d14372805500e22bd43488237021e030c092801302ee399445c838f11c1004e32687510de61d3c393874d0cd21d1c33386a9188a173c0f88e231ad6004c330865d074a0e8c36b86a702fe06ac04186650906369430e84a90ae905de45b838f11bd049657a8177024a39941c7893c824b0e3c49c40c3824a39944d4838f125901c600a86490c9a1d4437980c3041a01c4108822903e20e3c2a381c90a1e07aa114c547119108462a3897c841b084c1bd82db155d030e4b5896912ce23142a380c310c5071e04d801501623c4c1fd8003038e0844348820d13410846001895512a623040f88228838f254446b899f0d22044c29888728137005404d8127038e17542f18a1f017a27da0e3c09b01af000c0e3897a8137035c2f18015024e080c00480bd0baa026a101c5e3024e00242ea8003017a265206bc0b101ae000c00a864904062af4298837a841b236c089853110e9080e78983f707f60ff457a861b000619240b589a10c9a2af43a2875106f61b943798075150a0494101824f04e20d141f88aba8407000c55e837b00ea2a1430d8ab904060b2c18283c30fde22da092c9a7071e24aa06bc003002a192478983f7001204041a98abc816302c406b81250373177c511412581ae000c0dc81250419071e4dc838f038d0496348810f1e260fbc092420d81ae08420dcc20d01af000c06b85e3001214fc0dc4247871e275a0dcc5df133228ec39d891881af14ac7898003048e0fec0b581b901ad091e7898003039d04967328543024908461068691142a046447b420d800625ea0dcc38f0265035e06b853f0419035e06b89868163005409380b10baa178c0dc8a1f01fe27da0dcc5e3002a049c0dc80ff001106e62ea8247013708441c7809b0371091e00189948163091c1c780b10006068e0e3897a8163005409380b10b1a180c5808eaf04e22af2058c38f0006068c27080b11e262a7c2418ac08347068c25242479372091c2178aff0011091e00a823f80060e7a0bbc9bf1cca26ea038c54702ed00be11c8e6b1ad90056001801500ae00bc11f899312220814452807114ca179429d8008847f015c017891100ae000c4c98205049222920dcc915129208e42bf402f805e014c2ef85d50bc604ac0dc8919001208fc102830304ae22ba0dcc053002a01c417e83b1115104ae001899905fa2652017c259005e0e3c4dc402f837200bc12380030ca23aa4733810f07de39940954259837234e411c88bf040a217c124c3751579049609288f4848f192c3a385fd0a8e0022114c4ed18a906e6001838b12c900be02b802f141e05460018992805f05440178375045206e42f1800900ea0a2418182438bbe08fe3e2894c837308a40dc8ad711ce08ae1c789bc84530544001811503df177c4cc4151802a00bc038c37506123afc0388b3c805f00bc0a8804f045505de0f7895a805f015c0018151009e00bc4c941518006015c0bb8151045208fc2ef8242847f0b647544229845605460bb800300ae05444cc85df132505de0018057045208fc0298e5b0c060e5404d8177048722447544177827217540ee8a8715ae05dc0428914847f08a4115c00302e61a42114c3090006005402b815100a618b472d84bd0c06193c3a787270442262c4348383119908862ea899482a3000c02b8150802b14dc295801480832b540208e64802b00541b28393036704e40b98aa4805f261c4bd88d5005e21c200ac0030a5614dc110801500ae06cc11582290766228a115c9910453179420d42218366178c20d41b38a5606ca10ec0031311035e3268e6712f60fdc06b41b380ae) (ReplayFast.packedGroup 6 0x12c39e817e80970e3c00c8241079613dc0a68019049602e40bf81910aae0e2423381e9047a061c0794019871e006404385a90b5a143431a86370c5e162c1e580f503221cf42ab838908ce08b40f48426803302b400c801f88de15ec38185f701f6063c303820705a6017a00cc019071e0e4400f830b05fe00dc169818f0dd1007e1c780ad072200641c58dd70c4e18b4025806d05a60bac14082830076125400f837906d6115a036c18f0f3e0d62025c4df012e0bb42aa818f05a500ae0708bd0803302b41c6846708d600842a680410056006418f86ef01ae0d740f4823d0c4d01060108633071207a411e804106ba189a015c38d0042119c0158569008303cc11e8c2e80570fac1c6802107d211ac23380ad071e186c23f8391071618ec18c80b90056027408f81af09b2122c244804115a615a429780f3047a04e4163804b03ba007444881ad04e5012e543804b019a30445f68bfd02f63032020c3eb08d6119c2ae8569023e08f426c84df0916189c62382a500820a0c03685488083049c29884130082084c1bd8a13038a10fa056c38f039611bc23581cd079608c40a3846703a218b408f8ac5046208bc00c8569015a038462d84a1092d07461c781cb08de07341e582930ad20b4a0e6c38d0041072e1c086e8838b27d452b81f1123507061c5873e836b15442d38e6d0912157c726811e836707dc596857880e3004c0fe807083631b9c1d4401b804e006c126418d8c7a3b2c626865511a601346f340ab81560bac253410d83c6043401441778c5a09e42d441718996114a0a7c04f15e9052e11a810a81e708f4079401d803a222c478811312e105260ba821281f7064407d4143842e026209fc6db0c9904f609e871d0a1104f611a8ed6821b18d431b810c80970524025413380aa264a069c587098205dc1b4858702560e2c0698647027604f40a584f9027e0712069c58706ca0e2c0b6870501a604cc21e413f82520da4095813d0d36052a09ec1430a9104ae29b8365072e14ac00181b2823b37f40dc4109838216a207ec4150a4a27fa077c51b11a503660f680d880eb2b345df8443178501be037869b00ea11ec0e3847480eb01bc03a862c8143052c2d44075861203bc0508075023a1a6c14d8305047e03bc0508075023a1a6c39e814a81df01bc2d4897f0c49028607e85a90d36028407740fd8d3618d42c38ac90aa503be2a984ff029502862b480a081af02e41c440a1896a08f203ac06f0c5a18943b284b712fe169c2d4871f009a01d42a680d70b0501d60a7855304820b3a037c4ab0d12161c6fe8e2701421c7c1ef806f09c213941f181cb02e207440c6814a80df01bc0da868880df1a242c38dfd1c4e12ac38f804d07be03243448e2704821a242c38dfd1c4e12ac38f83e309e202840b881090c7e0264321817909d203bc074874b016a08d430d81cd0a6203f408181910006130406f837b027e01bc001812b00ea0022095c9b711c6249c09e896280eb177403a8205025504fe00488b110fa177432587470cce0c9c43041098c76089408481cc814337f4713804d07be161c09f80a1036a03b42a585590a3a2d540b381b1046a12f44ec89f30f7a2632050c1cb014106d622c8dfc827f12ac6fe85690e3d04be09785a70b12161c39b8460825f37f425940238106008c0f581ef027e13bc289812f036a1c644ea41fd846a073a0f7c63504aa04fc28941eb80aa049a011c0230c0607ac5d182b483d7019c5f38b830c861a5c778851b1c69073e0278d388393088c26c81c90372102c022849683931364500858704d1071e302862483873bbc256862483830e440dec22305320acc0e18b8e8373088c001824c836f102404c41ad8bae06f20d5c6b90d1502d605a8dfa834b1c9402b41a3866e015a0d0c13100ad061e1768626817f0c7405f41779bfa389c09d83ff029505b6413858702da05da0bfc8270a1a0ae20bbc8271c4e04ec5b581cd1bf9057e2c38bcc82671614441826717d212e40bb813302bd05de13385850c8a26045f481a50742052a0b6c31902d7169c2d4804d05890576488815d1325058620184150189057608c8a3082af081c3124149950e29b41558c0682670eb40ab8354808f10e40234125801220142f086a481e3057424a40d386361b02067c319034102fe27d8342812702fc0608618811f0e2c4e14067807a0e74033808f09b2109401e839100aa049c033808f056a137c01e80d308de024c30380ce812711bc787829d0bee18d417f8d330aae061c018809301e23b3206bc0eb05a901de100820900ed023e01e8055024e019c23b8391011e270a03bc1bb092611a403b40d38006034c326404788de011a04dc1610be5019e01e839d0006019c01e839d007a0e4404d40d381a61d1a041c5e3078d019e2ef8243133100ce02c803280ab0e5c01ec00300ce178c01e80090bbe14b402a403d807a049c04180bd084a019a041c0670baa020c4ca89151d5614b451a408382da019a039c37f09e239941b1805080cf019c01e812700e2035c0398af5071e020c0e04073933225b4039838f124101ce326874d0cd21d1c39680731a6a11bc25e8e3b0921035e01e812700e2259434880d703f9026e04d8964822308d46d74067832600f409380710222019c041892080cf19343a3872d0b3201cc09284f10a5a019a088c03d024e)))) (q (q (ReplayFast.packedGroup 6 0x20aa003c837052e00a433380a9019e0ca408780b9077619240038219075e05bc2f88107010d001e41b82970052199c06780b90d5201fc03c81850016013c003863b0be22f62005c0a90776033c3248067010e1e842a18e231039001e31788448003011c3338329021e144c203838f00020e4441b807900fe01f45e0866701520ca40878513017205c4098840700a234fc5038bbb000e00c40148195046607840eb8271177a2e9c1de8bb8800f01f403c8a070d262e5c1eb80a90776062c0038ba7042a039403a8008800f199c6dd80cf013e002c05380a3014a01e403e8007001e10b42ee8bc4800320dc03d807f00fa12345a18c790bf233a4774858d0062326406381850206338401d8c4900022d4205cc6390652043c1bf83630171011e07d804701c20e3c3ea40e181f6011c1ce8003071e04043e84047808e047c07a80e100f601e405486c700fa38b400186a902561efc715811507221e5a095c241049601ec41b85870d5201e409588130f9611bc1678e2b05ce2bec3d2412b80f620dc2c386a90152033c3248079003a169c0db812b1c4638ac4c6412b8f3a006c08a40f5906e011c2c386c70d5202a4067864900f201f43fe87af1c5a202400e8a290b4e388c0db879a808f1b1c03c807d105603d441586c7106e02a4067807900fa038401182511c5a0ab417780030f7e1f1c4cc801b09b6377c02340e181c201ec35480791c561eb41c8878a823f389c41b40fb819e11fc08f812b025a199c363823501f6000c19387aa825711fc09a8235025504d6067812d80ae004c1c887da8257199c0018327071e1eea07ac7af04a203d208fc70f023e203a090c07900fa082a054c0a90fd1047e03f807909090406354807b00f2040208ac7ad0d8e01e403e8134820338ac3c840fb80f201f415740f78256008a067c0a9019e1fa2070c0030f55033e06780f70f71033e067853d1079033e067800301c203ec438877d1c461aac6b3821f064e1e14002878081f7000c3e880e100f601e40f68113034e1aac6b38ea281ef0e3c3ef40e181c21ea207ac0030f8503ce00187d081e333dc65183bd19d503ae08b8a2881c30e443ef40cf8a6a20f2054c38b0fbd012e025803f0012012c29680230152030e115893a81530fec0544083872226f2025c067007a0e444dc4023819e008c033804f01060e6c57a804b0186019c0278f1281870fbc07040838046019c02780c315ea000c46a402380e203ac011839113a5008e067802301e2020c32640f180061d1c33380f10bbe1dc44cc40f180062bd407140eb87361fb4067897b001a0fdc1e340cf819e013c0618af500062354071c39112c9033e06780e30006109457a80670201033e06780670bbe2bd408a40e383d602f403380eb00061ef407140eb80ce08e400180e384420402067c0030f8a2662061c19d007a013c57a80cf046a000c4c6819d007a013c78983ef002603844c383f915c6030c00440e1931213c4328874f132e1c9c56340cf833a073c01e40cd8a62021a064c5f5091e17e205bc327131902ce05980b6815b08e417d40ab8bae002204ec2350349025e3918e3c812b025441f885703e2216a04ac0f707a222d2048c9b1024d021e001837a80ef013c326406d9ace1d24193814b0c99016e301805a80d7165406740638b8a086a02fc235021e068202dc63d0ef209f2025c391138901266af80e31d9901162c081aa80831b8438d8818807f0fdc01bc5e31e2500b672a805680431034045401d806e00746f5401f9a8234dc2d6401d8d36008400f801d15921cdc2c1402b8c8202aa010c535005a008462684db003a00fc01581930a1a025201fc021003e136c3db801d189a124c25a811e8043007c3db84db003a00840fc84648043136c15f862c803f160431680eb003e00742be853500060c240cc8dc9007e00840db83b4807f1604312801d007e12dc3a9403f803e092c413857d00d600de00e8a46803f14d400f4021830200da00fc5370b02189400f802101d6313400e8093041e00b6299809880430c2400fc01f079a16b43168d410511007e3138c4d1bbe007404c812d0126083a00ec01d09b618b4182801f01d600741e7858709b6000c2d3850d0c4a01dc201815705420e7c0ed81d70041007e2c3801d1402136c3db801f00060c142d3850d0c4a0c24185840301da055c04b884b03c60a841cf80218bde035a00fcad1003b161c001801f07220084177803f17ce393c148862300b6389c2d3823504f20134240852b0a6e04e42998e7701960f5415b801d150e018c60a802d182500fe010801f007e1e340c782bd047900fe5bd84d7038d008600f85870e8200840488b7b0b0e1e340c78381024100867578021003e000c29a85870bf20a540488e270b4e0134342838b161e037a010c01f0b0e0c6456d8bb303ca05b200fc5870b4e161c2d48533003e161c010855d0a5613dc0da40218b0e065c26081bc803f2eb4757401b8722006600c838d071e0084237801f010e06e40e4801b103601b2010c02100be0fa400c838f071a012c00d88fd08ce02b41c5809d008207fc0248045009a00fc1a8851b0012067c48b40ad84460f2a02fc38f009600641c6801b0542017c1c5881b01e20e1c11380c90c7e115a036c05f10061242010c019071e0e34025801b00422c0c150805f89b2200c6d584948097) (q (ReplayFast.packedGroup 6 0x46a015c9dd13be24cc47789e707ea130c243401180060044004803d073a00f4033803f0bc619343a3839112b21ddc49b40118056268c0238010805700ac02a8051072e010a028c53100560e4c02a805102ba3aa2028c055008f0e444e6404392220814452402b872604ca010c3f90011006e2c38199100200aa008c341007a27b40218341007a1924488801b1436004c11a8193128a1dfc0428003132636bc19385dd0dbe1b2c00882af15260bc417a808704de09ec0ad8a8f14f2094c147806880370d0401e805900420d0401e8127008616bc4a2804700362732023c64914ca097417b864d03e622cc3a384bd0bf61b1c010846f0bee01742494043868200f40938043008e2444028805f128a01ac53285e505ee000c004899301b214ec452406b97ce11bc520405f868200f402c4051868200f40288059871e2732028c013046a0d0401e89111436049c023894500a21b246b3832702a101460428011055e0bdc1458b8314c9011e1a0803d14bd010e0218341024e36bc11a80130d22043c192803d02ba14b44e680731481010e1a08003007a264a01bc16900521a62016c02d131900d66d7805f0d2100ae2c385a90482396c758838b02bd009601b8996803f022c325401580360e7a005c02b003e009400585390ace03b400a801b13a900ae012800b0a7203b401580931cb500ae00581e903c6030401288270332007407683cb002a00d4049814d0a1a12f431380d705de209c0f385590a7a14bc75d8277090216b408683ef021e21fc4e280f915b2277a012c00b01de3ada00fc00b003a037200ac00b006a03b400e84e901762e42005c00b0c8214e429e863f1d7609dc2408c4d1c4e18d42c481c30a52077c2a98a46801718b4005845f01d214f400f400b802a18b422a88270c4e19041718283001605345b18ecb09123abc28b8551148d002e125862d08aa209c3138199003a02d459e8025001637b40158ecb168100ae22a852f1bcd002e25881bd0582002a012c8eb02c5005600a806f002a00ac3168489004900ae3168dd708b204ba00ac5390b9a0054012c62d0c82173401583791bfa169c31a81990b5a194c29481df0aa6009402183911381010e6d585a2804b37f42e6801d172900563168459104e066400e802b002a161c713870116d6194c0b38025029a132456e834b187d0056015837906ee18b43138015012636c2015c28700560a2200ac62d08b2189c258801d002a02d430c40158c4e024c316863f03322d0c32080030c4e010c6f081df02b214640df8105011218ec0fd8014808718fc20185290c6a13ec050400181b61274000403b8b52007413c814102ed00e611a8037809e36ba000c0010d0d00ce04a802301a100b64b78972804f021433940058042292c002853913f5008610e802d127e00e40108a41029e00f2010c039120600144fd803b004200dc0134021807200144fd808b00420fbc0198a26807300144fd8039148200ec6d780530216022c010858708120ffc2078a271d5a032444d822301aa270a01dc005013a27ea01cc02d127e008c57a800513f6014c2ef85d5149203fc522402d800a27ec016804f007229042ef804b085e292201ccb0b00a500b60168a27073a02044814037823204fa016c0050a5a27ea013c52d144d001601680270006262400285dd0bc629141d58a40800b00b4002800d86d62af2002c0031312023c324802d024e00346d78005148100b60018989006e292c44d864f0e8e199c0168ea3120500b601b8a4b000600ec4c480391482050c0168a49046a17946d74039806e292c2f18038805b015c07e808d005900ee01b8a4b0006226c4c48ead144d00de44d80010c7e000c4c488171d9e14d44f08a3f03ea14bc513811700521a64376872302ca2a043ac81b31c7a233c0e982cd097e02ba014c11714f5009e29e8a4a801b00345138a4b0a86012a006c0290076292c0138a1707f600dc00689fb148a02f452340278a0219240218003004d010e033804f0073000c01c89888077000c0148a4b1492177c2808989004e00e657a839d127d00a6014821c80670f1448140298066045c01440338a020ca4370871b01cd00c608c88670dc21c6c28240298a7a226a013ca271206262408c8a4b016200f2005c00b07ba354c0b3400f88960022005c11d1c49001e04c88d48003002c00380cf00021d1c32685df1055001e06780010e8e001c419872f1056002e3ef838f01e61ee406780010e8e193408582350241001e41c88370b1a033c05487df0d2a2e0c3dc80f3043e20ac00e810900da20943d486ab1c45000600187d1008e1b1c41b80cf00f201f400081930f5a09443ed8587022a00b2000c6670eaa00040678391002500063338755008e20dc1c7800108261494005846f0d8e01e403e80068017104c363807900fa12540218e65000f204412887b08003199c02380b9106e0004013802509e611b42c9840107da14840194001808e199c41b8329021e04c4000805900d6003c0674001808e199c05480cf0652043c09880b9071e1aa441b83bb0c92144c00082970052001c2468031001608640b780bf010d002e41b82970052123401880a9019e01fc7748385030a00e4005804f19ea34441de8cb8806302a403d807f18fa3ba41c28185007203c2003c837019e01fc03c8007179617c4422800f80ce) (ReplayFast.packedGroup 6 0x342030c0231a8d017e01186f880bb008c1a3405980461ae202bc63f0001015631e800080a7008c4f540518046277a025c023042501260118888808f008c4b64043804627a201fc655000100f601189ec8077008c4d54039804e23e201bc42b0af100d601388c8803b14e400040138002004c0058a4d006a02ac528863d00062b4c45080071452008400e4035800e00044e2801300162934514802100062634017838f12850076514898d003a0efa009c003000e00d45148039006e0fbc5018ecb138a294c01f8012806f0004514898d15c200da01cca29131a295452680210096310c11c8943071e271201ac98d1216001c0138119006a293401083be806b04641df803907de08d401a4039823219aa01bc53d114100d62928a52806714f40004027804e28a4016c535000100ae1b68000804f008c00089df03e215b429e80230006084c09c8173154500260048018804b008409240238fc6000200ec0eb1319006e02880968033045c01b4001803600041c7802c80030a8c00040158086124a009c0430092011c31a809a8003006c1c88000801b00fc0024001800e018401280130002136c1928015006a0efc1f78039001900060128013003a00040308007004600540298325006a1dea009c38b00c20c94003803500c2001c19486e10d5a00b400a80130056006401381a9007a003401181790086011a012c033004900e60218490806700e4030803b0066003430d8325000e005402f80011bfa389c1f7813c8077003401e803900c2001c321858d0c7600b400a83210076000411c866a80770054626817f025208d401183e1007500e60308007064a00d602e8014800f14c402a8039072214ac29780070426021c01a8aae80ab14bc1c5801a80a708e401640398a5e006a003c52f000e060c01c80070276003201cc007001a066c1584007800614bc00d852d000e064c18c8039021e00b4000872100a60c04006403989de14bc2988513000200e41f7805500ae001c11c85a10e661b8c02c8eb480af14bc02b40558a5e0152030c003000d017e003802d015a009202ec0070232004a02cc0070226004a02bc39100350156016838f0035014e01980ab000101260218048801311240044051889a0022027c4470011013626380088097178400440058aa60012024c5550009011e2ab8004808711bc002403f8312001201ec4f7000900ee2148012800300045334039800222c201ac001016500ce0008a70805b00044a7402b800227d2012c00114ed008e0008a24803700044ec40198002295a00ac0011479004e000891a801b000453a40079336000600a8019000e004c19b80010a620052000c0150032008c01682130002034400d804f156d001e00a801b004a08d4003802b1bfa0032015c0150b4a001c0cd8241030603140b54007804600540488006804b01dc3a38667046a000c00083271325007e582800480330e4401580150032007c003813b02a637f200cc019002a068c0018235003e009400340238716008c00089d501a62732016c52b0029008e00d8014803f14b400a40198002298200acea7004600540858235064e007a00ac01500ee1d1c333801f0eaa008c016858700ae14940b08018805b00b400f8691023227541c88916805b28e400f80230072389a00ac023003e04440d28014805700044e640238002011c001800100c9007e00189970006261c3278747000201840a8401b8a5a001a00ccbb3000900463f88004801b000c0124001832600041c58929000203dc02a4001801a00041cd80111c8624a43338770802300044b2400d847e00060008011009601dc0278599004600347338d3907de08d41c880050066084c0098ecd009235ec1c68e6504e62a8a000c011009601dc3a886f30e9e1c9c02783410b32008c0068391006622f442e89310f6a25041e083c30c3e38f416681d5000100460088005007a013c006852b00e239a40a2400d872200f4027800c800306c4000401189ba0012003c52b0022001c2738015046a000c00487bd133200b42f28ac08023004400c834d024d00662088dfc802b00640ec80148033389c00840158022389c00880150006042c01a8996802b28e4008810b000605544cb40078022001c093845b000e000c09140078022161c2608011000e192404c800300323ac400a8004803337f4713848916d6006400240078022161c324801b003a015c00f804d1bce0f8c7278be70076001c1ba8548800f00442c380570036007c02683e317ce393c1228de700761204316864f0e9e1c9c3a3870f097a006c3248011003a015c11a80990012000c01587bd000e305c4c6403b8c0e161c00e800900760adc24f80de803f37f400840078022192402b823500061ef4003401b8022006c12281a28037004400d81270c92007c7138dfd007e161c0658801001214c4043803b056d007e713803f0b0e200400e80b500de393c24f803b019a037a00dc0110c9200740018eb108b612f411a801f003614c4731838b00a6043c32587470e9e199c39380b7065a21fc1c18006803f0044324809900863ac422d8235097a000c00f87bd10e2001c09b864e803f116c11a8eb11b5600744c6890b114228644a18113064e02143718a870ea2144400f404386ea007472d8eb1061212c459e81c1069100fe12082450496161c5f382b50d36))) (q (q (ReplayFast.packedGroup 4 0x5c5fc801b001e013c01b401b83ea142c3d987170035005e003803302e5002e00580118066004200ac007004d00460168011115e00440018015002e007c58588ac803f21c4003885f05ee228444c85ed10fe0e4442940178022012200ac011114a007401240118006001c0088015022e056c0418172802b001c0ad801101c605ca008c003002225941c780150006001c0088987005a00444c68921008e0bdc5408e3f0dd9005600189990023001c0088ea100a10046003801106521b843938a3b005a28a471e801d009900460208328801307d40048e3c801b001c00e802100a1001601f8175000a00b40254005805a0e444ea803f003a05d40008045000a06ec00a4005807e00740ba8001008a163402c806d002201540038419000a171c384827502f9001601f817500021634036802b0006015428b851b07ca003400f8005073a0c8c03181d700c2089402e828280230074016803f02ea008c0368059007e001c00b8069002201aa00bc03f000e161400580550722099430a85170866172413780631552005c2504027804e240202bc033114900964578007004a226201fc057007d01be0108ae080b7009c47d402380460522000c05b0001002e005800080db008c2d8404580460112035c18d000101a6077800080cf008c1e440658046) (ReplayFast.packedGroup 3 0xc400b40138022001c004801300b6008401980070012016c00b81dd077d004e0168015001a000400280170042004c1e28007120e00cc44a801b1099004e00b83c5000e005c483803300be225409c8bf8801b004c00f8017000e00cc033800c803f0e4400f801100020762006c00700a200341df401f801200ea009c0110012010c00080528013002400e80170026001c05587e10185004e004801d0156005c010802f0066004c0c9885e8027002400e806f002d002600e80090016015a004c007001628c400b800b022e00f40168013077e00a43918008802f038c0038047006621c4016898d03ea007401a804b0272)) (q (ReplayFast.packedGroup 1 0x2452f806f1151001e0038a34800b00cc0038015002600b44828009121a0014006801700722244424813900ca00645fc800f0035005600380130072) (ReplayFast.packedGroup 0 0xe80030016001c008800103b20012003c00d0012001a006c033002e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23092 : (runProg 6 (evenMask 217) (s23092,get4 s23092 0) p23092).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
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
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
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
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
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
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2934 := (m.upC 56 0 [57, 60] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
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
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [60] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 12] [60] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [60] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 20] [60] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 33] [60] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 46] [60] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 54] [60] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 33] [60] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 34] [60] 0 0 (by decide))
  have Z6215 := (m.poolC false [10, 39] [60] 0 0 (by decide))
  have Z6267 := (m.poolC false [12, 34] [60] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6319 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6323 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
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
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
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
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h61 h64 h69 h84 h94 h107 h108 h116 h118 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u58 := (R u61 (R u57 Z2934 57) 61)
  have u59 := (R u61 (R u57 Z2938 57) 61)
  have u49 := (R u61 (R u57 Z2942 57) 61)
  have u41 := (R u61 (R u57 Z2943 57) 61)
  have u25 := (R u61 (R u57 Z2944 57) 61)
  have u125 := (R u61 Z3124 61)
  have u62 := Z3177
  have u126 := Z3178
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u63 := (R u62 (R u61 (R u57 Z3125 57) 61) 62)
  have u53 := (R u62 (R u61 (R u57 Z3129 57) 61) 62)
  have u45 := (R u62 (R u61 (R u57 Z3130 57) 61) 62)
  have u29 := (R u62 (R u61 (R u57 Z3131 57) 61) 62)
  have good : Claims4 f s23092 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4558 u45 45),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z788,Z5695,Z788,Z788⟩,⟨Z1743,(R Z7093 u116 116),Z1743,Z1743⟩,(R (R Z2849 u53 53) u63 63)⟩,⟨⟨Z247,Z4828,Z247,Z247⟩,⟨(R (R u84 Z1018 84) u116 116),(R u61 Z6003 61),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1928,Z7370,Z1928,Z1928⟩,Z3384⟩,⟨⟨(R u65 Z422 65),(R (R Z5020 u63 63) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1217,Z6751,Z1217,Z1217⟩,⟨Z2136,(R Z7751 u28 28),Z2136,Z2136⟩,Z3651⟩,⟨⟨Z626,Z5377,Z626,Z626⟩,⟨(R u94 Z1481 94),Z6864,(R u94 Z1481 94),(R u94 Z1481 94)⟩,(R u108 Z2498 108),Z4027⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4666,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z840 65),(R (R (R Z5749 u53 53) u63 63) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1763,Z7152,Z1763,Z1763⟩,(R (R Z2904 u54 54) u64 64)⟩,⟨⟨(R u7 Z306 7),(R (R Z4888 u63 63) u127 127),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1075 u69 69),(R u61 Z6099 61),(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨(R u7 Z1992 7),(R Z7446 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3441⟩,⟨⟨Z469,(R (R Z5207 u63 63) u127 127),Z469,Z469⟩,⟨(R u121 Z1280 121),Z6780,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u108 (R u107 Z2223 107) 108),(R Z7810 u116 116),(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,Z3756⟩,⟨⟨Z654,(R (R Z5472 u63 63) u127 127),Z654,Z654⟩,⟨Z1553,Z6924,Z1553,Z1553⟩,(R (R (R Z2585 u49 49) u54 54) u58 58),Z4099⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4735,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z894 84),(R (R (R Z5827 u45 45) u63 63) u127 127),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1824,(R Z7200 u116 116),Z1824,Z1824⟩,(R u121 Z3048 121)⟩,⟨⟨(R u71 Z331 71),Z4937,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u94 Z1116 94),(R (R u61 Z6683 61) u116 116),(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨Z2036,(R Z7520 u116 116),Z2036,Z2036⟩,Z3505⟩,⟨⟨Z499,(R Z5294 u53 53),Z499,Z499⟩,⟨Z1341,Z6809,Z1341,Z1341⟩,(R u108 Z2280 108),Z3830⟩,⟨⟨Z705,(R (R (R Z5562 u29 29) u45 45) u53 53),Z705,Z705⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6976,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,Z2657,Z4274⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4785 u29 29),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z947 84),(R (R (R Z5859 u53 53) u63 63) u127 127),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R Z1867 u116 116),Z7273,(R Z1867 u116 116),(R Z1867 u116 116)⟩,Z3323⟩,⟨⟨(R u71 Z363 71),(R (R Z4971 u29 29) u45 45),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1165 71),Z6731,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2073,Z7667,Z2073,Z2073⟩,Z3569⟩,⟨⟨Z551,(R (R Z5336 u29 29) u53 53),Z551,Z551⟩,⟨(R u84 Z1422 84),(R Z6841 u28 28),(R u84 Z1422 84),(R u84 Z1422 84)⟩,Z2431,Z3935⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5631 u45 45) u63 63) u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1694 65),Z7050,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2678,Z4422⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4579,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z799,Z5700,Z799,Z799⟩,⟨Z1750,Z7111,Z1750,Z1750⟩,Z2857⟩,⟨⟨Z269,(R (R Z4837 u63 63) u127 127),Z269,Z269⟩,⟨(R (R u84 Z1022 84) u116 116),(R u61 Z6039 61),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1951,Z7398,Z1951,Z1951⟩,Z3412⟩,⟨⟨(R u65 Z430 65),Z5040,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u84 Z1226 84),Z6757,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R (R (R Z2161 u41 41) u46 46) u58 58),(R (R Z7768 u28 28) u116 116),(R (R (R Z2161 u41 41) u46 46) u58 58),(R (R (R Z2161 u41 41) u46 46) u58 58)⟩,Z3663⟩,⟨⟨Z635,(R (R (R Z5396 u45 45) u63 63) u127 127),Z635,Z635⟩,⟨(R Z1499 u125 125),Z6869,(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R u121 Z2541 121),(R (R Z4046 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4686,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u65 Z849 65),(R (R Z5773 u63 63) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1788,Z7157,Z1788,Z1788⟩,(R (R Z2927 u116 116) u118 118)⟩,⟨⟨(R u7 Z314 7),(R (R Z4897 u63 63) u127 127),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1082,(R u61 Z6143 61),Z1082,Z1082⟩,⟨(R u7 Z1997 7),(R (R Z7451 u28 28) u116 116),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3452⟩,⟨⟨Z479,(R (R (R Z5234 u29 29) u63 63) u127 127),Z479,Z479⟩,⟨(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),Z6785,(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58)⟩,⟨(R u107 Z2241 107),Z7824,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3763⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z5513 u29 29) u45 45),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R Z1579 u29 29) u63 63),Z6935,(R (R Z1579 u29 29) u63 63),(R (R Z1579 u29 29) u63 63)⟩,(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R Z4119 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4745,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z905 84),(R (R (R Z5836 u45 45) u63 63) u127 127),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1831,Z7232,Z1831,Z1831⟩,Z3071⟩,⟨⟨(R u7 Z335 7),Z4942,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1132 7),Z6716,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2048,(R Z7559 u116 116),Z2048,Z2048⟩,Z3530⟩,⟨⟨(R Z519 u43 43),(R (R Z5306 u63 63) u127 127),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1368,Z6813,Z1368,Z1368⟩,(R u108 Z2294 108),Z3860⟩,⟨⟨(R u7 Z714 7),(R (R Z5573 u29 29) u53 53),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1638,(R Z6994 u28 28),Z1638,Z1638⟩,(R Z2661 u116 116),Z4294⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4793,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z961,(R Z5863 u53 53),Z961,Z961⟩,⟨Z1900,(R Z7290 u116 116),Z1900,Z1900⟩,Z3335⟩,⟨⟨(R u71 Z367 71),Z4985,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1172 71),Z6736,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2078,Z7673,Z2078,Z2078⟩,Z3611⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z5345,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1427,(R (R Z6846 u28 28) u116 116),Z1427,Z1427⟩,(R u107 Z2440 107),Z3982⟩,⟨⟨(R u71 Z751 71),Z5638,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1703 65),(R Z7066 u116 116),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R Z2691 u20 20),(R (R Z4467 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4627 u45 45),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z806,(R (R Z5706 u63 63) u127 127),Z806,Z806⟩,⟨Z1755,(R Z7126 u116 116),Z1755,Z1755⟩,(R Z2872 u127 127)⟩,⟨⟨Z289,Z4862,Z289,Z289⟩,⟨Z1058,(R u61 Z6055 61),Z1058,Z1058⟩,⟨(R (R Z1971 u110 110) u118 118),Z7415,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,Z3425⟩,⟨⟨Z446,(R (R Z5046 u63 63) u127 127),Z446,Z446⟩,⟨(R u121 Z1265 121),(R Z6762 u116 116),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u108 Z2177 108),(R Z7785 u116 116),(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3689⟩,⟨⟨Z644,Z5405,Z644,Z644⟩,⟨(R u126 (R u94 Z1536 94) 126),(R Z6883 u116 116),(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,(R u121 Z2548 121),(R Z4067 u29 29)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4706 u63 63) u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z856 65),(R (R Z5778 u63 63) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u107 Z1799 107),(R Z7172 u116 116),(R u107 Z1799 107),(R u107 Z1799 107)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u71 Z319 71),(R (R Z4903 u63 63) u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1102 u30 30) u54 54),(R u61 Z6319 61),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u71 Z2013 71),Z7465,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3471⟩,⟨⟨Z485,(R Z5243 u53 53),Z485,Z485⟩,⟨(R u94 Z1319 94),Z6790,(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨(R u108 (R u107 Z2272 107) 108),(R Z7846 u116 116),(R u108 (R u107 Z2272 107) 108),(R u108 (R u107 Z2272 107) 108)⟩,Z3782⟩,⟨⟨Z680,(R Z5529 u29 29),Z680,Z680⟩,⟨Z1591,Z6943,Z1591,Z1591⟩,Z2619,(R Z4223 u45 45)⟩⟩,⟨⟨⟨Z88,Z4749,Z88,Z88⟩,⟨Z928,(R (R Z5846 u63 63) u127 127),Z928,Z928⟩,⟨Z1845,(R Z7252 u28 28),Z1845,Z1845⟩,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨(R u7 Z339 7),(R Z4948 u53 53),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1143 7),(R Z6721 u28 28),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2058,(R Z7610 u116 116),Z2058,Z2058⟩,Z3546⟩,⟨⟨(R u107 Z529 107),Z5314,(R u107 Z529 107),(R u107 Z529 107)⟩,⟨Z1378,Z6823,Z1378,Z1378⟩,(R (R Z2342 u110 110) u125 125),Z3864⟩,⟨⟨(R u7 Z722 7),(R Z5578 u29 29),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1649,Z7002,Z1649,Z1649⟩,Z2665,(R (R Z4311 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u84 Z184 84),(R (R Z4798 u63 63) u127 127),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z1001 84),(R (R Z5868 u63 63) u127 127),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1911,(R Z7305 u116 116),Z1911,Z1911⟩,Z3353⟩,⟨⟨Z386,Z4992,Z386,Z386⟩,⟨Z1184,Z6741,Z1184,Z1184⟩,⟨(R u121 Z2115 121),Z7713,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3618⟩,⟨⟨(R u108 Z585 108),Z5353,(R u108 Z585 108),(R u108 Z585 108)⟩,⟨(R u84 Z1434 84),(R Z6854 u116 116),(R u84 Z1434 84),(R u84 Z1434 84)⟩,(R (R (R Z2475 u44 44) u46 46) u64 64),Z3998⟩,⟨⟨Z774,(R (R Z5646 u63 63) u127 127),Z774,Z774⟩,⟨Z1713,Z7074,Z1713,Z1713⟩,Z2764,Z4490⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4646 u45 45) u63 63) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z810,(R (R Z5737 u63 63) u127 127),Z810,Z810⟩,⟨Z1759,Z7138,Z1759,Z1759⟩,(R Z2877 u127 127)⟩,⟨⟨(R Z296 u69 69),(R (R Z4867 u63 63) u127 127),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R Z1070 u69 69),(R u61 Z6075 61),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u7 Z1981 7),Z7428,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3433⟩,⟨⟨Z459,(R (R Z5055 u63 63) u127 127),Z459,Z459⟩,⟨(R u121 Z1274 121),Z6772,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u108 (R u107 Z2219 107) 108),Z7800,(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,Z3710⟩,⟨⟨(R Z650 u69 69),(R (R Z5416 u63 63) u127 127),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R u126 (R u94 Z1544 94) 126),(R Z6907 u28 28),(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,Z2560,Z4082⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4727 u63 63) u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z882,(R (R (R Z5785 u53 53) u63 63) u127 127),Z882,Z882⟩,⟨Z1818,(R Z7192 u28 28),Z1818,Z1818⟩,(R u121 Z2963 121)⟩,⟨⟨(R u71 Z327 71),(R Z4929 u45 45),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1108,(R (R u61 Z6443 61) u116 116),Z1108,Z1108⟩,⟨(R u71 Z2022 71),(R Z7477 u116 116),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3498⟩,⟨⟨Z489,Z5270,Z489,Z489⟩,⟨(R u94 Z1326 94),Z6800,(R u94 Z1326 94),(R u94 Z1326 94)⟩,(R u108 (R u107 Z2276 107) 108),Z3820⟩,⟨⟨(R u94 Z686 94),(R (R (R Z5541 u29 29) u63 63) u127 127),(R u94 Z686 94),(R u94 Z686 94)⟩,⟨(R Z1605 u127 127),Z6971,(R Z1605 u127 127),(R Z1605 u127 127)⟩,Z2651,(R (R Z4251 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4774,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z940 u20 20),(R Z5853 u53 53),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u108 Z1855 108),Z7265,(R u108 Z1855 108),(R u108 Z1855 108)⟩,Z3318⟩,⟨⟨(R u7 Z343 7),(R Z4962 u53 53),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1149 7),Z6726,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2068,Z7617,Z2068,Z2068⟩,Z3563⟩,⟨⟨Z540,(R Z5329 u29 29),Z540,Z540⟩,⟨Z1390,Z6833,Z1390,Z1390⟩,Z2401,Z3881⟩,⟨⟨(R u71 Z736 71),(R (R (R Z5586 u29 29) u63 63) u127 127),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u1 Z1666 1),(R Z7025 u116 116),(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2671,(R (R Z4391 u29 29) u45 45)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4816 u29 29),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1008 84),(R u61 Z5955 61),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R Z1921 u69 69),Z7337,(R Z1921 u69 69),(R Z1921 u69 69)⟩,Z3372⟩,⟨⟨(R u1 Z398 1),Z5015,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1203 u20 20),(R Z6746 u116 116),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z7741 u28 28),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3644⟩,⟨⟨Z599,Z5370,Z599,Z599⟩,⟨(R u84 Z1440 84),Z6860,(R u84 Z1440 84),(R u84 Z1440 84)⟩,(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z4018 u45 45)⟩,⟨⟨Z779,(R (R Z5671 u63 63) u127 127),Z779,Z779⟩,⟨Z1726,(R Z7080 u116 116),Z1726,Z1726⟩,(R (R Z2770 u118 118) u125 125),(R (R Z4511 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4562,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z790,Z5696,Z790,Z790⟩,⟨Z1744,Z7100,Z1744,Z1744⟩,Z2852⟩,⟨⟨Z262,Z4832,Z262,Z262⟩,⟨(R (R u84 Z1019 84) u116 116),(R u61 Z6011 61),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1937,Z7377,Z1937,Z1937⟩,Z3385⟩,⟨⟨(R u65 Z424 65),(R (R (R Z5035 u45 45) u63 63) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u84 Z1219 84),Z6753,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R (R (R (R Z2157 u41 41) u44 44) u46 46) u58 58),(R (R Z7752 u28 28) u116 116),(R (R (R (R Z2157 u41 41) u44 44) u46 46) u58 58),(R (R (R (R Z2157 u41 41) u44 44) u46 46) u58 58)⟩,Z3653⟩,⟨⟨Z629,(R Z5378 u53 53),Z629,Z629⟩,⟨Z1484,Z6866,Z1484,Z1484⟩,(R (R Z2504 u110 110) u128 128),Z4030⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4670 u63 63) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z843 65),(R (R Z5751 u63 63) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1764,Z7153,Z1764,Z1764⟩,Z2914⟩,⟨⟨(R u7 Z308 7),Z4891,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1076,(R u61 Z6111 61),Z1076,Z1076⟩,⟨(R u7 Z1993 7),(R Z7447 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3443⟩,⟨⟨Z473,(R (R Z5227 u29 29) u45 45),Z473,Z473⟩,⟨Z1282,Z6781,Z1282,Z1282⟩,⟨(R u108 (R u107 Z2224 107) 108),(R Z7815 u116 116),(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,Z3759⟩,⟨⟨Z657,(R (R Z5498 u63 63) u127 127),Z657,Z657⟩,⟨Z1558,Z6925,Z1558,Z1558⟩,(R (R Z2586 u54 54) u58 58),Z4102⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4737 u29 29),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z897,(R (R Z5828 u45 45) u53 53),Z897,Z897⟩,⟨Z1825,Z7208,Z1825,Z1825⟩,(R u121 (R u107 Z3058 107) 121)⟩,⟨⟨(R u71 Z332 71),(R Z4938 u29 29),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u94 Z1119 94),Z6713,(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨Z2041,Z7547,Z2041,Z2041⟩,Z3517⟩,⟨⟨Z514,(R (R Z5297 u63 63) u127 127),Z514,Z514⟩,⟨Z1358,Z6810,Z1358,Z1358⟩,(R u108 Z2281 108),Z3854⟩,⟨⟨(R u7 Z707 7),(R (R (R (R Z5565 u29 29) u45 45) u63 63) u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6977,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,Z2658,Z4275⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4786,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z948 84),Z5860,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R Z1893 u45 45),Z7275,(R Z1893 u45 45),(R Z1893 u45 45)⟩,Z3325⟩,⟨⟨(R u71 Z364 71),(R Z4977 u29 29),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1167 71),Z6732,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2075,Z7668,Z2075,Z2075⟩,Z3570⟩,⟨⟨Z557,(R Z5338 u29 29),Z557,Z557⟩,⟨Z1423,(R Z6842 u28 28),Z1423,Z1423⟩,(R u107 Z2432 107),Z3947⟩,⟨⟨(R u71 Z746 71),Z5632,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1695 65),(R Z7051 u116 116),(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2680,Z4430⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4582,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z800,(R (R Z5701 u63 63) u127 127),Z800,Z800⟩,⟨Z1751,(R Z7118 u28 28),Z1751,Z1751⟩,Z2858⟩,⟨⟨Z270,Z4839,Z270,Z270⟩,⟨Z1023,(R u61 Z6043 61),Z1023,Z1023⟩,⟨Z1954,Z7404,Z1954,Z1954⟩,Z3413⟩,⟨⟨(R u65 Z431 65),(R (R Z5041 u63 63) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u84 Z1227 84),Z6758,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z7769,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,Z3666⟩,⟨⟨Z637,Z5397,Z637,Z637⟩,⟨(R u126 (R u94 Z1530 94) 126),(R Z6872 u116 116),(R u126 (R u94 Z1530 94) 126),(R u126 (R u94 Z1530 94) 126)⟩,(R u121 Z2542 121),Z4055⟩⟩,⟨⟨⟨Z35,(R (R Z4691 u63 63) u127 127),Z35,Z35⟩,⟨(R u65 Z851 65),Z5774,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1790 u43 43),(R Z7161 u116 116),(R Z1790 u43 43),(R Z1790 u43 43)⟩,(R (R Z2928 u118 118) u128 128)⟩,⟨⟨(R u7 Z315 7),(R Z4898 u53 53),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1088,(R u61 Z6215 61),Z1088,Z1088⟩,⟨(R u71 Z2007 71),(R Z7459 u116 116),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3454⟩,⟨⟨Z480,Z5237,Z480,Z480⟩,⟨(R (R (R Z1312 u25 25) u28 28) u58 58),Z6786,(R (R (R Z1312 u25 25) u28 28) u58 58),(R (R (R Z1312 u25 25) u28 28) u58 58)⟩,⟨(R u108 (R u107 Z2269 107) 108),(R Z7825 u116 116),(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,Z3764⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5516 u29 29),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1584,Z6938,Z1584,Z1584⟩,(R (R Z2611 u118 118) u122 122),Z4191⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4746,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z906 84),(R (R (R Z5837 u45 45) u63 63) u127 127),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1834,Z7241,Z1834,Z1834⟩,(R (R (R (R Z3092 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u7 Z336 7),Z4945,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1135 7),Z6718,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2052,Z7571,Z2052,Z2052⟩,Z3531⟩,⟨⟨Z522,(R (R (R Z5309 u53 53) u63 63) u127 127),Z522,Z522⟩,⟨Z1370,(R Z6816 u116 116),Z1370,Z1370⟩,Z2332,Z3861⟩,⟨⟨(R u7 Z716 7),(R Z5574 u29 29),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u94 Z1643 94),(R Z6995 u28 28),(R u94 Z1643 94),(R u94 Z1643 94)⟩,(R Z2662 u116 116),Z4303⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4794,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z969,(R (R (R Z5865 u53 53) u63 63) u127 127),Z969,Z969⟩,⟨Z1902,Z7299,Z1902,Z1902⟩,Z3337⟩,⟨⟨(R u71 Z368 71),(R Z4987 u53 53),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1174 71),(R Z6738 u28 28),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2081,(R Z7691 u28 28),Z2081,Z2081⟩,Z3613⟩,⟨⟨Z574,Z5349,Z574,Z574⟩,⟨(R u84 Z1428 84),Z6848,(R u84 Z1428 84),(R u84 Z1428 84)⟩,(R Z2451 u127 127),Z3986⟩,⟨⟨Z758,(R Z5639 u53 53),Z758,Z758⟩,⟨(R u65 Z1704 65),Z7069,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2757,Z4470⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4639 u45 45),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z807,(R (R Z5707 u63 63) u127 127),Z807,Z807⟩,⟨Z1756,(R Z7130 u28 28),Z1756,Z1756⟩,(R Z2873 u127 127)⟩,⟨⟨Z291,Z4863,Z291,Z291⟩,⟨Z1060,(R u61 (R Z6063 u28 28) 61),Z1060,Z1060⟩,⟨(R (R Z1974 u110 110) u118 118),Z7416,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,Z3427⟩,⟨⟨Z452,(R Z5047 u53 53),Z452,Z452⟩,⟨(R u121 Z1268 121),Z6763,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2187 u110 110) u122 122),(R Z7789 u116 116),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,Z3691⟩,⟨⟨(R Z646 u69 69),(R (R Z5407 u63 63) u127 127),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R u126 (R u94 Z1539 94) 126),Z6894,(R u126 (R u94 Z1539 94) 126),(R u126 (R u94 Z1539 94) 126)⟩,(R u121 Z2550 121),Z4074⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4707 u63 63) u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z859,(R Z5779 u53 53),Z859,Z859⟩,⟨(R u107 Z1805 107),(R Z7178 u28 28),(R u107 Z1805 107),(R u107 Z1805 107)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u71 Z320 71),Z4921,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1103,(R u61 Z6323 61),Z1103,Z1103⟩,⟨(R u71 Z2016 71),(R Z7466 u116 116),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3472⟩,⟨⟨Z486,(R (R Z5246 u63 63) u127 127),Z486,Z486⟩,⟨(R u94 Z1320 94),(R Z6791 u116 116),(R u94 Z1320 94),(R u94 Z1320 94)⟩,(R u108 (R u107 Z2273 107) 108),Z3783⟩,⟨⟨(R u94 Z681 94),(R (R (R Z5531 u29 29) u63 63) u127 127),(R u94 Z681 94),(R u94 Z681 94)⟩,⟨Z1600,(R Z6944 u116 116),Z1600,Z1600⟩,Z2620,Z4226⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4750 u63 63) u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z932,(R (R (R Z5849 u53 53) u63 63) u127 127),Z932,Z932⟩,⟨(R u108 Z1846 108),(R Z7254 u28 28),(R u108 Z1846 108),(R u108 Z1846 108)⟩,(R u108 Z3107 108)⟩,⟨⟨(R u7 Z340 7),Z4949,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1145 7),Z6723,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2059,Z7612,Z2059,Z2059⟩,Z3547⟩,⟨⟨Z531,Z5320,Z531,Z531⟩,⟨Z1385,Z6824,Z1385,Z1385⟩,(R (R Z2344 u110 110) u125 125),Z3866⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5580 u29 29) u63 63) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1657 u128 128),(R Z7014 u116 116),(R Z1657 u128 128),(R Z1657 u128 128)⟩,Z2667,Z4350⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4800,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u84 Z1002 84),(R (R (R Z5870 u53 53) u63 63) u127 127),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1914,Z7313,Z1914,Z1914⟩,Z3355⟩,⟨⟨Z387,(R (R Z5001 u63 63) u127 127),Z387,Z387⟩,⟨Z1191,Z6742,Z1191,Z1191⟩,⟨(R u121 Z2117 121),(R Z7716 u116 116),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3619⟩,⟨⟨(R u108 Z588 108),Z5360,(R u108 Z588 108),(R u108 Z588 108)⟩,⟨(R u84 Z1435 84),Z6856,(R u84 Z1435 84),(R u84 Z1435 84)⟩,(R (R (R Z2477 u44 44) u46 46) u64 64),Z4002⟩,⟨⟨Z776,(R (R (R Z5649 u53 53) u63 63) u127 127),Z776,Z776⟩,⟨Z1718,Z7075,Z1718,Z1718⟩,(R (R Z2766 u118 118) u125 125),Z4506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4650,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z811,(R (R Z5742 u63 63) u127 127),Z811,Z811⟩,⟨Z1760,(R Z7143 u116 116),Z1760,Z1760⟩,Z2878⟩,⟨⟨(R Z297 u69 69),(R (R (R Z4882 u45 45) u63 63) u127 127),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R Z1072 u69 69),(R u61 Z6083 61),(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R u7 Z1984 7),(R Z7432 u116 116),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3434⟩,⟨⟨Z461,(R (R Z5056 u63 63) u127 127),Z461,Z461⟩,⟨(R u121 Z1276 121),Z6773,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 (R u107 Z2220 107) 108),(R Z7801 u116 116),(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,Z3713⟩,⟨⟨(R Z651 u69 69),(R (R Z5417 u63 63) u127 127),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R u126 (R u94 Z1545 94) 126),Z6910,(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,Z2576,Z4083⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4730 u63 63) u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z884,(R (R Z5787 u63 63) u127 127),Z884,Z884⟩,⟨Z1819,Z7195,Z1819,Z1819⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨(R u71 Z328 71),Z4930,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u94 Z1110 94),(R (R u61 Z6527 61) u116 116),(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨(R u71 Z2023 71),(R Z7481 u116 116),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3500⟩,⟨⟨Z490,(R (R Z5276 u63 63) u127 127),Z490,Z490⟩,⟨Z1328,(R Z6804 u116 116),Z1328,Z1328⟩,(R u108 (R u107 Z2277 107) 108),Z3823⟩,⟨⟨(R u94 Z692 94),(R Z5544 u29 29),(R u94 Z692 94),(R u94 Z692 94)⟩,⟨Z1606,(R Z6972 u28 28),Z1606,Z1606⟩,Z2652,(R Z4259 u29 29)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4777,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z942 u20 20),Z5854,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1857,Z7267,Z1857,Z1857⟩,Z3319⟩,⟨⟨(R u7 Z344 7),(R (R Z4965 u63 63) u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1158 71),Z6728,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2070,(R Z7625 u116 116),Z2070,Z2070⟩,Z3564⟩,⟨⟨Z546,(R Z5330 u29 29),Z546,Z546⟩,⟨Z1391,(R Z6837 u116 116),Z1391,Z1391⟩,(R (R (R Z2427 u43 43) u45 45) u63 63),Z3895⟩,⟨⟨(R u71 Z739 71),(R (R Z5597 u63 63) u127 127),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u1 Z1672 1),Z7040,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2672,(R Z4399 u29 29)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4818 u29 29) u45 45),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1010 84),(R u61 Z5959 61),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R Z1922 u69 69),(R Z7355 u28 28),(R Z1922 u69 69),(R Z1922 u69 69)⟩,Z3373⟩,⟨⟨(R u65 Z415 65),Z5016,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1205 u20 20),Z6748,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z7743 u28 28),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3645⟩,⟨⟨(R Z620 u29 29),(R (R Z5372 u63 63) u127 127),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1443,(R Z6861 u116 116),Z1443,Z1443⟩,(R u108 Z2485 108),Z4022⟩,⟨⟨Z780,(R (R (R Z5686 u45 45) u63 63) u127 127),Z780,Z780⟩,⟨Z1729,Z7083,Z1729,Z1729⟩,Z2825,Z4514⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4566,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z795,(R (R Z5697 u63 63) u127 127),Z795,Z795⟩,⟨Z1746,(R Z7105 u116 116),Z1746,Z1746⟩,Z2854⟩,⟨⟨Z267,(R Z4834 u53 53),Z267,Z267⟩,⟨(R (R u84 Z1020 84) u116 116),(R (R u61 Z6023 61) u116 116),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R (R Z1949 u46 46) u54 54),Z7378,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,Z3386⟩,⟨⟨(R u65 Z427 65),Z5036,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u84 Z1221 84),(R Z6754 u28 28),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R (R (R (R Z2159 u41 41) u44 44) u46 46) u58 58),(R (R Z7757 u28 28) u116 116),(R (R (R (R Z2159 u41 41) u44 44) u46 46) u58 58),(R (R (R (R Z2159 u41 41) u44 44) u46 46) u58 58)⟩,Z3654⟩,⟨⟨Z631,Z5379,Z631,Z631⟩,⟨Z1487,(R Z6867 u116 116),Z1487,Z1487⟩,(R u121 Z2535 121),(R Z4035 u53 53)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4671 u63 63) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z845 65),(R (R Z5752 u63 63) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1768,Z7155,Z1768,Z1768⟩,(R (R (R Z2925 u116 116) u118 118) u128 128)⟩,⟨⟨(R u7 Z309 7),(R (R Z4893 u63 63) u127 127),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1077,(R u61 (R Z6131 u28 28) 61),Z1077,Z1077⟩,⟨(R u7 Z1995 7),(R Z7448 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3445⟩,⟨⟨Z476,(R (R Z5231 u29 29) u53 53),Z476,Z476⟩,⟨Z1288,(R Z6783 u28 28),Z1288,Z1288⟩,⟨(R u108 (R u107 Z2225 107) 108),(R Z7817 u116 116),(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,Z3760⟩,⟨⟨Z663,(R Z5509 u29 29),Z663,Z663⟩,⟨Z1559,Z6926,Z1559,Z1559⟩,Z2596,Z4111⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4738,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z903 84),(R (R (R Z5831 u45 45) u63 63) u127 127),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1828,Z7220,Z1828,Z1828⟩,(R u121 Z3059 121)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4939,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R Z1125 u118 118),Z6714,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2044,Z7549,Z2044,Z2044⟩,Z3519⟩,⟨⟨(R Z515 u43 43),(R (R Z5302 u63 63) u127 127),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R (R (R Z1363 u25 25) u28 28) u59 59),Z6811,(R (R (R Z1363 u25 25) u28 28) u59 59),(R (R (R Z1363 u25 25) u28 28) u59 59)⟩,(R u108 Z2282 108),Z3858⟩,⟨⟨(R u7 Z710 7),(R (R (R Z5571 u29 29) u63 63) u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u94 Z1633 94),(R Z6980 u116 116),(R u94 Z1633 94),(R u94 Z1633 94)⟩,Z2659,(R Z4282 u45 45)⟩⟩,⟨⟨⟨Z163,Z4787,Z163,Z163⟩,⟨(R u84 Z950 84),(R (R Z5861 u63 63) u127 127),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1898,(R Z7276 u116 116),Z1898,Z1898⟩,Z3326⟩,⟨⟨(R u71 Z365 71),(R (R (R Z4978 u29 29) u63 63) u127 127),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1169 71),Z6733,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2076,(R Z7671 u116 116),Z2076,Z2076⟩,Z3572⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R (R (R Z5339 u29 29) u63 63) u127 127),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R u84 Z1425 84),(R Z6843 u28 28),(R u84 Z1425 84),(R u84 Z1425 84)⟩,(R u107 Z2434 107),Z3955⟩,⟨⟨(R u71 Z748 71),Z5636,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1698 65),Z7060,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2683,Z4450⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4586 u63 63) u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z803,(R (R (R Z5704 u53 53) u63 63) u127 127),Z803,Z803⟩,⟨Z1752,Z7120,Z1752,Z1752⟩,Z2863⟩,⟨⟨Z286,(R (R Z4848 u63 63) u127 127),Z286,Z286⟩,⟨(R Z1044 u29 29),(R u61 Z6047 61),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1957,Z7406,Z1957,Z1957⟩,Z3422⟩,⟨⟨Z436,Z5042,Z436,Z436⟩,⟨Z1228,Z6759,Z1228,Z1228⟩,⟨(R u108 Z2164 108),Z7777,(R u108 Z2164 108),(R u108 Z2164 108)⟩,Z3668⟩,⟨⟨Z638,(R (R Z5402 u63 63) u127 127),Z638,Z638⟩,⟨(R u126 (R u94 Z1533 94) 126),(R Z6876 u116 116),(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,(R u121 Z2544 121),Z4058⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4694 u53 53),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z853 65),(R Z5775 u53 53),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1791 u43 43),(R Z7165 u116 116),(R Z1791 u43 43),(R Z1791 u43 43)⟩,(R (R (R Z2930 u116 116) u118 118) u128 128)⟩,⟨⟨(R u7 Z316 7),(R (R (R Z4900 u53 53) u63 63) u127 127),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1100 u30 30) u54 54),(R u61 Z6267 61),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u71 Z2010 71),Z7461,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3456⟩,⟨⟨Z482,(R Z5239 u45 45),Z482,Z482⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z6787,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u108 (R u107 Z2270 107) 108),(R Z7830 u116 116),(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,Z3776⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R (R Z5520 u29 29) u63 63) u127 127),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1585,Z6939,Z1585,Z1585⟩,(R (R (R Z2612 u116 116) u118 118) u122 122),(R Z4199 u29 29)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4747 u53 53),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z915,(R (R Z5842 u63 63) u127 127),Z915,Z915⟩,⟨Z1837,(R Z7249 u28 28),Z1837,Z1837⟩,(R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64)⟩,⟨⟨(R u7 Z337 7),Z4946,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1137 7),Z6719,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2053,(R (R Z7595 u28 28) u116 116),Z2053,Z2053⟩,Z3534⟩,⟨⟨(R u107 Z523 107),(R (R Z5311 u63 63) u127 127),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1374,Z6821,Z1374,Z1374⟩,Z2336,Z3862⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5576 u29 29) u63 63) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u94 Z1644 94),(R Z6998 u28 28),(R u94 Z1644 94),(R u94 Z1644 94)⟩,(R Z2663 u116 116),Z4306⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z4795 u53 53),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z997 84),Z5866,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1903,Z7300,Z1903,Z1903⟩,Z3351⟩,⟨⟨(R u71 Z369 71),Z4989,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1175 71),Z6739,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2082,(R (R Z7695 u28 28) u116 116),Z2082,Z2082⟩,Z3615⟩,⟨⟨Z577,(R (R Z5351 u63 63) u127 127),Z577,Z577⟩,⟨(R u84 Z1429 84),Z6849,(R u84 Z1429 84),(R u84 Z1429 84)⟩,Z2454,Z3990⟩,⟨⟨Z770,(R (R Z5642 u63 63) u127 127),Z770,Z770⟩,⟨Z1706,Z7071,Z1706,Z1706⟩,Z2758,Z4474⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4642 u45 45),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z808,(R (R Z5716 u63 63) u127 127),Z808,Z808⟩,⟨Z1757,(R Z7132 u28 28),Z1757,Z1757⟩,(R Z2875 u127 127)⟩,⟨⟨(R Z294 u69 69),(R Z4864 u53 53),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1064,(R u61 Z6067 61),Z1064,Z1064⟩,⟨(R (R Z1975 u110 110) u118 118),Z7418,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,Z3428⟩,⟨⟨Z453,(R (R Z5050 u63 63) u127 127),Z453,Z453⟩,⟨(R u121 Z1270 121),Z6764,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u108 (R u107 Z2216 107) 108),Z7797,(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,Z3696⟩,⟨⟨(R Z647 u69 69),(R (R Z5411 u63 63) u127 127),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R u126 (R u94 Z1541 94) 126),(R Z6899 u116 116),(R u126 (R u94 Z1541 94) 126),(R u126 (R u94 Z1541 94) 126)⟩,(R u121 Z2551 121),Z4078⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4718 u53 53) u63 63) u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z864,(R (R Z5782 u63 63) u127 127),Z864,Z864⟩,⟨(R u107 Z1808 107),Z7181,(R u107 Z1808 107),(R u107 Z1808 107)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u71 Z321 71),Z4924,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1105,(R u61 Z6331 61),Z1105,Z1105⟩,⟨(R u71 Z2018 71),Z7469,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3488⟩,⟨⟨Z487,(R (R Z5257 u63 63) u127 127),Z487,Z487⟩,⟨Z1322,Z6798,Z1322,Z1322⟩,(R u108 (R u107 Z2274 107) 108),Z3793⟩,⟨⟨Z683,(R Z5539 u29 29),Z683,Z683⟩,⟨(R Z1603 u127 127),(R Z6957 u116 116),(R Z1603 u127 127),(R Z1603 u127 127)⟩,Z2623,(R Z4237 u53 53)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4768,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z935,(R (R Z5851 u63 63) u127 127),Z935,Z935⟩,⟨(R u108 Z1849 108),(R (R Z7255 u28 28) u116 116),(R u108 Z1849 108),(R u108 Z1849 108)⟩,(R (R (R Z3119 u116 116) u122 122) u128 128)⟩,⟨⟨(R u7 Z341 7),(R (R Z4951 u63 63) u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1146 7),Z6724,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2062,Z7613,Z2062,Z2062⟩,Z3548⟩,⟨⟨(R u107 Z535 107),Z5324,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1388,Z6831,Z1388,Z1388⟩,(R (R Z2345 u110 110) u125 125),Z3868⟩,⟨⟨(R u7 Z725 7),(R (R (R (R Z5583 u29 29) u53 53) u63 63) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1659,Z7017,Z1659,Z1659⟩,Z2668,(R Z4383 u29 29)⟩⟩,⟨⟨⟨(R u84 Z187 84),(R (R Z4812 u63 63) u127 127),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u84 Z1004 84),(R (R (R Z5871 u53 53) u63 63) u127 127),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R Z1919 u69 69),Z7325,(R Z1919 u69 69),(R Z1919 u69 69)⟩,Z3357⟩,⟨⟨(R u1 Z389 1),(R Z5004 u45 45),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1196,Z6743,Z1196,Z1196⟩,⟨(R u121 Z2119 121),(R Z7721 u116 116),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3620⟩,⟨⟨(R u108 Z591 108),(R (R Z5362 u63 63) u127 127),(R u108 Z591 108),(R u108 Z591 108)⟩,⟨(R u84 Z1437 84),Z6857,(R u84 Z1437 84),(R u84 Z1437 84)⟩,(R (R Z2478 u46 46) u64 64),Z4006⟩,⟨⟨Z777,(R (R Z5652 u63 63) u127 127),Z777,Z777⟩,⟨Z1723,Z7077,Z1723,Z1723⟩,(R (R Z2767 u118 118) u125 125),(R (R Z4509 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4651,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u1 Z814 1),(R Z5743 u53 53),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1761,Z7145,Z1761,Z1761⟩,(R (R Z2899 u54 54) u64 64)⟩,⟨⟨(R Z298 u69 69),Z4883,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R Z1073 u69 69),(R u61 Z6091 61),(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨(R u7 Z1986 7),(R Z7442 u116 116),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3437⟩,⟨⟨Z462,Z5197,Z462,Z462⟩,⟨(R u121 Z1277 121),Z6774,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 (R u107 Z2221 107) 108),Z7802,(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,Z3715⟩,⟨⟨Z652,(R (R (R Z5430 u29 29) u63 63) u127 127),Z652,Z652⟩,⟨(R u126 (R u94 Z1546 94) 126),(R Z6915 u116 116),(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,(R (R (R Z2581 u49 49) u54 54) u58 58),(R Z4091 u45 45)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4731 u63 63) u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z888 u20 20),(R (R Z5788 u63 63) u127 127),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1821,Z7197,Z1821,Z1821⟩,(R u121 Z3046 121)⟩,⟨⟨(R u71 Z329 71),(R Z4933 u53 53),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u94 Z1113 94),(R (R u61 (R Z6563 u28 28) 61) u116 116),(R u94 Z1113 94),(R u94 Z1113 94)⟩,⟨Z2030,Z7494,Z2030,Z2030⟩,Z3501⟩,⟨⟨Z491,(R Z5285 u45 45),Z491,Z491⟩,⟨(R u94 Z1331 94),Z6807,(R u94 Z1331 94),(R u94 Z1331 94)⟩,(R u108 (R u107 Z2278 107) 108),Z3824⟩,⟨⟨(R u94 Z695 94),(R (R (R Z5550 u29 29) u63 63) u127 127),(R u94 Z695 94),(R u94 Z695 94)⟩,⟨Z1614,Z6973,Z1614,Z1614⟩,Z2655,Z4266⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4780 u53 53),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z943,Z5855,Z943,Z943⟩,⟨(R u108 Z1859 108),Z7269,(R u108 Z1859 108),(R u108 Z1859 108)⟩,Z3321⟩,⟨⟨(R u71 Z361 71),(R Z4966 u29 29),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1161 71),(R Z6729 u116 116),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2071,(R Z7641 u116 116),Z2071,Z2071⟩,Z3566⟩,⟨⟨Z547,(R (R Z5332 u29 29) u45 45),Z547,Z547⟩,⟨Z1392,(R Z6839 u28 28),Z1392,Z1392⟩,(R u107 Z2428 107),Z3899⟩,⟨⟨(R u71 Z740 71),(R (R Z5607 u63 63) u127 127),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1689 65),(R Z7043 u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2674,(R (R (R Z4417 u29 29) u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4821 u29 29),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1013 84),(R u61 Z5971 61),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R Z1923 u69 69),(R Z7356 u28 28),(R Z1923 u69 69),(R Z1923 u69 69)⟩,Z3375⟩,⟨⟨(R u65 Z418 65),(R Z5017 u53 53),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u84 Z1213 84),Z6749,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u121 Z2126 121),(R (R Z7746 u28 28) u116 116),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3647⟩,⟨⟨(R Z621 u45 45),Z5375,(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R u94 Z1476 94),Z6862,(R u94 Z1476 94),(R u94 Z1476 94)⟩,(R u108 Z2487 108),Z4023⟩,⟨⟨Z783,(R (R Z5692 u63 63) u127 127),Z783,Z783⟩,⟨Z1731,Z7084,Z1731,Z1731⟩,Z2832,Z4515⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4570,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z796,Z5699,Z796,Z796⟩,⟨Z1749,Z7107,Z1749,Z1749⟩,Z2855⟩,⟨⟨Z268,Z4836,Z268,Z268⟩,⟨(R (R u84 Z1021 84) u116 116),(R u61 Z6031 61),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z7390 u116 116),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,Z3388⟩,⟨⟨(R u65 Z428 65),(R Z5038 u53 53),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u84 Z1225 84),Z6756,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R (R (R Z2160 u41 41) u44 44) u58 58),(R (R Z7761 u28 28) u116 116),(R (R (R Z2160 u41 41) u44 44) u58 58),(R (R (R Z2160 u41 41) u44 44) u58 58)⟩,Z3661⟩,⟨⟨Z632,(R (R Z5381 u63 63) u127 127),Z632,Z632⟩,⟨Z1490,Z6868,Z1490,Z1490⟩,(R u121 Z2538 121),Z4042⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4674,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z847 65),(R (R (R Z5767 u45 45) u63 63) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1787 u43 43),(R Z7156 u116 116),(R Z1787 u43 43),(R Z1787 u43 43)⟩,(R (R (R Z2926 u116 116) u118 118) u128 128)⟩,⟨⟨(R u7 Z310 7),(R Z4894 u53 53),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1079,(R u61 Z6139 61),Z1079,Z1079⟩,⟨(R u7 Z1996 7),(R Z7450 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3446⟩,⟨⟨Z477,(R Z5233 u29 29),Z477,Z477⟩,⟨(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),Z6784,(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58)⟩,⟨(R u107 Z2230 107),(R Z7821 u116 116),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3762⟩,⟨⟨(R Z673 u30 30),(R Z5511 u29 29),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R Z1574 u29 29),Z6934,(R Z1574 u29 29),(R Z1574 u29 29)⟩,(R (R (R Z2607 u116 116) u118 118) u122 122),Z4114⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4739,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z904 84),(R (R (R (R Z5834 u45 45) u53 53) u63 63) u127 127),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1830,Z7231,Z1830,Z1830⟩,(R u121 (R u107 Z3060 107) 121)⟩,⟨⟨Z334,Z4940,Z334,Z334⟩,⟨Z1129,Z6715,Z1129,Z1129⟩,⟨Z2047,(R Z7550 u116 116),Z2047,Z2047⟩,Z3528⟩,⟨⟨(R Z518 u43 43),(R Z5303 u53 53),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R (R (R Z1365 u25 25) u28 28) u59 59),Z6812,(R (R (R Z1365 u25 25) u28 28) u59 59),(R (R (R Z1365 u25 25) u28 28) u59 59)⟩,(R u108 Z2283 108),Z3859⟩,⟨⟨(R u7 Z713 7),(R Z5572 u29 29),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u94 Z1634 94),(R Z6990 u116 116),(R u94 Z1634 94),(R u94 Z1634 94)⟩,(R Z2660 u116 116),(R Z4283 u45 45)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4792,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z952 84),(R (R Z5862 u63 63) u127 127),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1899,(R Z7285 u116 116),Z1899,Z1899⟩,Z3333⟩,⟨⟨(R u71 Z366 71),Z4981,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1171 71),Z6735,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2077,Z7672,Z2077,Z2077⟩,Z3609⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z5342,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨Z1426,(R Z6845 u28 28),Z1426,Z1426⟩,(R u107 Z2438 107),Z3974⟩,⟨⟨(R u71 Z749 71),(R (R Z5637 u63 63) u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1701 65),Z7061,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R Z2689 u20 20),(R (R Z4466 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4587 u63 63) u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z805,Z5705,Z805,Z805⟩,⟨Z1754,Z7121,Z1754,Z1754⟩,Z2864⟩,⟨⟨Z288,(R Z4851 u45 45),Z288,Z288⟩,⟨(R (R Z1049 u29 29) u53 53),(R u61 Z6051 61),(R (R Z1049 u29 29) u53 53),(R (R Z1049 u29 29) u53 53)⟩,⟨Z1963,(R Z7409 u116 116),Z1963,Z1963⟩,Z3424⟩,⟨⟨Z440,(R Z5043 u53 53),Z440,Z440⟩,⟨Z1232,Z6761,Z1232,Z1232⟩,⟨(R u108 Z2166 108),(R Z7780 u116 116),(R u108 Z2166 108),(R u108 Z2166 108)⟩,Z3672⟩,⟨⟨Z641,Z5403,Z641,Z641⟩,⟨(R u126 (R u94 Z1535 94) 126),(R Z6881 u116 116),(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,(R u121 Z2547 121),Z4062⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4702,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z854 65),Z5776,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1797,(R Z7170 u116 116),Z1797,Z1797⟩,(R u121 Z2955 121)⟩,⟨⟨(R u7 Z317 7),(R (R Z4902 u63 63) u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R u61 (R Z6311 u28 28) 61),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u71 Z2012 71),Z7463,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3470⟩,⟨⟨Z484,Z5240,Z484,Z484⟩,⟨(R u94 Z1315 94),Z6788,(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨(R u108 (R u107 Z2271 107) 108),(R Z7832 u116 116),(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,Z3780⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5521 u29 29),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1590,Z6941,Z1590,Z1590⟩,Z2613,Z4215⟩⟩,⟨⟨⟨Z87,Z4748,Z87,Z87⟩,⟨Z917,(R Z5843 u53 53),Z917,Z917⟩,⟨(R Z1844 u44 44),(R Z7250 u28 28),(R Z1844 u44 44),(R Z1844 u44 44)⟩,(R (R (R (R (R Z3094 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u7 Z338 7),Z4947,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1141 7),Z6720,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2055,Z7605,Z2055,Z2055⟩,Z3545⟩,⟨⟨Z525,(R (R Z5312 u63 63) u127 127),Z525,Z525⟩,⟨Z1377,Z6822,Z1377,Z1377⟩,Z2339,Z3863⟩,⟨⟨(R u7 Z720 7),(R (R Z5577 u29 29) u53 53),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u94 Z1646 94),(R (R Z6999 u28 28) u116 116),(R u94 Z1646 94),(R u94 Z1646 94)⟩,(R Z2664 u116 116),(R (R Z4310 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4796,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u84 Z998 84),(R (R Z5867 u63 63) u127 127),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1905,Z7302,Z1905,Z1905⟩,Z3352⟩,⟨⟨(R u71 Z370 71),(R (R Z4990 u63 63) u127 127),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1182,Z6740,Z1182,Z1182⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z7710 u116 116),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,Z3616⟩,⟨⟨(R u108 Z582 108),Z5352,(R u108 Z582 108),(R u108 Z582 108)⟩,⟨(R u84 Z1431 84),Z6851,(R u84 Z1431 84),(R u84 Z1431 84)⟩,Z2463,(R Z3994 u29 29)⟩,⟨⟨Z771,(R Z5643 u53 53),Z771,Z771⟩,⟨Z1712,(R Z7072 u28 28),Z1712,Z1712⟩,Z2761,Z4486⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4645 u45 45) u63 63) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z809,(R (R (R Z5731 u45 45) u63 63) u127 127),Z809,Z809⟩,⟨Z1758,(R (R Z7135 u28 28) u116 116),Z1758,Z1758⟩,(R Z2876 u127 127)⟩,⟨⟨(R Z295 u69 69),Z4865,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1067,(R u61 Z6071 61),Z1067,Z1067⟩,⟨(R (R Z1976 u110 110) u118 118),(R Z7421 u116 116),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,Z3430⟩,⟨⟨Z456,(R (R (R Z5053 u53 53) u63 63) u127 127),Z456,Z456⟩,⟨(R u121 Z1271 121),(R Z6769 u28 28),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u108 (R u107 Z2217 107) 108),Z7798,(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,Z3708⟩,⟨⟨(R Z649 u69 69),(R (R (R Z5414 u53 53) u63 63) u127 127),(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R u126 (R u94 Z1542 94) 126),Z6905,(R u126 (R u94 Z1542 94) 126),(R u126 (R u94 Z1542 94) 126)⟩,Z2556,Z4079⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4719 u53 53) u63 63) u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z873,(R Z5783 u53 53),Z873,Z873⟩,⟨Z1814,Z7189,Z1814,Z1814⟩,(R u121 Z2962 121)⟩,⟨⟨(R u71 Z322 71),Z4927,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u94 Z1107 94),(R (R u61 Z6343 61) u116 116),(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨(R u71 Z2019 71),(R Z7472 u116 116),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3489⟩,⟨⟨Z488,(R (R Z5267 u63 63) u127 127),Z488,Z488⟩,⟨(R u94 Z1325 94),Z6799,(R u94 Z1325 94),(R u94 Z1325 94)⟩,(R u108 (R u107 Z2275 107) 108),Z3800⟩,⟨⟨(R u94 Z684 94),(R Z5540 u29 29),(R u94 Z684 94),(R u94 Z684 94)⟩,⟨(R Z1604 u127 127),Z6964,(R Z1604 u127 127),(R Z1604 u127 127)⟩,Z2632,Z4246⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4771,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z938 u20 20),(R (R Z5852 u63 63) u127 127),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1851,Z7258,Z1851,Z1851⟩,Z3317⟩,⟨⟨(R u7 Z342 7),Z4953,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1148 7),Z6725,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2064,(R Z7616 u116 116),Z2064,Z2064⟩,Z3550⟩,⟨⟨(R u107 Z538 107),(R Z5327 u29 29),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1389,Z6832,Z1389,Z1389⟩,(R (R Z2346 u110 110) u125 125),Z3875⟩,⟨⟨(R u71 Z733 71),(R (R (R Z5585 u29 29) u63 63) u127 127),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u1 Z1663 1),(R Z7020 u116 116),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2669,(R (R Z4389 u29 29) u45 45)⟩⟩,⟨⟨⟨Z189,(R Z4813 u29 29),Z189,Z189⟩,⟨(R u84 Z1007 84),(R (R Z5872 u63 63) u127 127),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R Z1920 u69 69),Z7336,(R Z1920 u69 69),(R Z1920 u69 69)⟩,Z3359⟩,⟨⟨(R u1 Z392 1),(R (R Z5011 u63 63) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1197,Z6745,Z1197,Z1197⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z7735 u28 28),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3642⟩,⟨⟨Z593,(R Z5365 u45 45),Z593,Z593⟩,⟨(R u84 Z1438 84),Z6858,(R u84 Z1438 84),(R u84 Z1438 84)⟩,(R (R Z2479 u44 44) u64 64),Z4010⟩,⟨⟨Z778,(R (R Z5662 u63 63) u127 127),Z778,Z778⟩,⟨Z1724,Z7079,Z1724,Z1724⟩,(R (R Z2769 u118 118) u125 125),(R (R Z4510 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4654,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u1 Z823 1),(R (R Z5746 u63 63) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1762,(R Z7150 u116 116),Z1762,Z1762⟩,(R (R Z2900 u54 54) u64 64)⟩,⟨⟨(R u7 Z302 7),Z4887,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z1074 u69 69),(R (R u61 Z6095 61) u116 116),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R u7 Z1990 7),(R Z7445 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3439⟩,⟨⟨Z467,Z5198,Z467,Z467⟩,⟨(R u121 Z1279 121),(R Z6777 u116 116),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u108 (R u107 Z2222 107) 108),Z7809,(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,Z3754⟩,⟨⟨Z653,Z5433,Z653,Z653⟩,⟨(R u94 Z1547 94),Z6920,(R u94 Z1547 94),(R u94 Z1547 94)⟩,(R (R (R Z2582 u49 49) u54 54) u58 58),Z4094⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4734,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z892 84),(R (R (R Z5822 u45 45) u63 63) u127 127),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1822,Z7199,Z1822,Z1822⟩,(R u121 (R u107 Z3047 107) 121)⟩,⟨⟨(R u71 Z330 71),(R (R Z4936 u63 63) u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1114,(R u61 Z6611 61),Z1114,Z1114⟩,⟨Z2035,(R Z7510 u116 116),Z2035,Z2035⟩,Z3503⟩,⟨⟨Z492,(R (R (R Z5291 u45 45) u63 63) u127 127),Z492,Z492⟩,⟨(R Z1338 u122 122),(R Z6808 u28 28),(R Z1338 u122 122),(R Z1338 u122 122)⟩,(R u108 Z2279 108),Z3829⟩,⟨⟨(R Z700 u110 110),(R (R Z5559 u29 29) u45 45),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6975,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,Z2656,Z4271⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4783 u63 63) u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z945 84),(R (R Z5856 u63 63) u127 127),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u108 Z1862 108),(R Z7270 u116 116),(R u108 Z1862 108),(R u108 Z1862 108)⟩,Z3322⟩,⟨⟨(R u71 Z362 71),(R Z4969 u29 29),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1163 71),Z6730,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2072,(R (R Z7650 u28 28) u116 116),Z2072,Z2072⟩,Z3568⟩,⟨⟨Z548,(R Z5333 u29 29),Z548,Z548⟩,⟨Z1393,(R Z6840 u28 28),Z1393,Z1393⟩,Z2429,Z3915⟩,⟨⟨(R u71 Z742 71),(R (R Z5616 u63 63) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1692 65),Z7046,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2677,(R (R (R Z4419 u29 29) u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4825 u29 29) u63 63) u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1017 84),(R u61 (R Z5991 u28 28) 61),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1924,(R Z7359 u28 28),Z1924,Z1924⟩,Z3382⟩,⟨⟨(R u65 Z421 65),Z5018,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u84 Z1215 84),Z6750,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u121 Z2128 121),(R Z7749 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3649⟩,⟨⟨(R (R Z625 u29 29) u45 45),Z5376,(R (R Z625 u29 29) u45 45),(R (R Z625 u29 29) u45 45)⟩,⟨(R u94 Z1478 94),Z6863,(R u94 Z1478 94),(R u94 Z1478 94)⟩,Z2489,Z4026⟩,⟨⟨Z785,Z5693,Z785,Z785⟩,⟨Z1741,(R Z7085 u28 28),Z1741,Z1741⟩,(R Z2848 u53 53),Z4530⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23092 ok23092)
