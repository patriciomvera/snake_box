import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s36325 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 810733704162213916) (lf 828752496087728164) (lf 90117)) (node (lf 12013854883) (lf 1080989265364287516) (lf 12013854883) (lf 12013854883)) (node (lf 98531217821732469624815622) (lf 1130504670667014152) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9224435015574619766954) (lf 882780300735184904) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 1138699) (lf 1026932871938015243) (lf 7969849224932702535736) (lf 1138699)) (node (lf 102815948431523) (lf 8634040095779488186420) (lf 102815948431523) (lf 102815948431523)) (node (lf 7449731143) (lf 1130496975696117792) (lf 7449731143) (lf 7449731143)) (node (lf 2056427) (lf 747674510937079820) (lf 2056427) (lf 2056427))) (node (node (lf 14161191059) (lf 136355146457194) (lf 14161191059) (lf 14161191059)) (node (lf 6863008549520194945170) (lf 126456320278586) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 103367511405016791359471638) (lf 134703328313412) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3522857) (lf 7010555462912068419604) (lf 3522857) (lf 3522857))) (node (node (lf 50031738724379) (lf 2080792) (lf 50031738724379) (lf 50031738724379)) (node (lf 1126004372998013082) (lf 17047388244) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 139652943790286) (lf 693629114103578632) (lf 139652943790286) (lf 139652943790286)) (node (lf 3490139) (lf 7453232287984164061210) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1597575) (lf 918828887084204043) (lf 7010555472807673069606) (lf 1597575)) (node (lf 125906229436549) (lf 8043618180232095678508) (lf 125906229436549) (lf 125906229436549)) (node (lf 14564270277) (lf 1130491476795719692) (lf 14564270277) (lf 14564270277)) (node (lf 1648378493358686254) (lf 5903624713299868942348) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 81000833945388945089052676) (lf 1026938371845161046) (lf 104460584534078) (lf 81000833945388945089052676)) (node (lf 1351104630041640972) (lf 102266795671606) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 113263389507728) (lf 1103500666968145956) (lf 113263389507728) (lf 113263389507728)) (node (lf 3252619) (lf 909804095509413900) (lf 3252619) (lf 3252619))) (node (node (lf 117108525670547) (lf 819749693805658136) (lf 117108525670547) (lf 117108525670547)) (node (lf 1499191) (lf 1117004871196311624) (lf 1499191) (lf 1499191)) (node (lf 119311441764553) (lf 5460866824533992112136) (lf 119311441764553) (lf 119311441764553)) (node (lf 3522871) (lf 7010456384819777716246) (lf 3522871) (lf 3522871))) (node (node (lf 18143888236565) (lf 8043591149838238384156) (lf 18143888236565) (lf 18143888236565)) (node (lf 516129) (lf 1117019165787209814) (lf 516129) (lf 516129)) (node (lf 8634112179769926238370) (lf 6493992579054663139336) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3359083) (lf 909811794104107034) (lf 3359083) (lf 3359083)))) (node (node (node (lf 4630683653) (lf 139650057461812) (lf 7453340380972290916390) (lf 4630683653)) (node (lf 126456052375686) (lf 8634058105779951190060) (lf 126456052375686) (lf 126456052375686)) (node (lf 129207314784459) (lf 1130494775867523092) (lf 129207314784459) (lf 129207314784459)) (node (lf 1144045712696983758) (lf 7453160222693544607756) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 647185) (lf 139652607565914) (lf 647185) (lf 647185)) (node (lf 1062946280693858444) (lf 1144031965310795830) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14430134467) (lf 1130534359494672422) (lf 14430134467) (lf 14430134467)) (node (lf 3162383) (lf 8191029990041315360788) (lf 3162383) (lf 3162383))) (node (node (lf 84023517438318590189256710) (lf 136351656099864) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 855785096552530086) (lf 1117018065336041544) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 122610379350227) (lf 5903624711100845686792) (lf 122610379350227) (lf 122610379350227)) (node (lf 3211591) (lf 747680006213517334) (lf 3211591) (lf 3211591))) (node (node (lf 720662262378037388) (lf 8633913981795782049820) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 46734143692867) (lf 16644866148) (lf 46734143692867) (lf 46734143692867)) (node (lf 1892455) (lf 7969741112153366380552) (lf 1892455) (lf 1892455)) (node (lf 3252619) (lf 7010591498306157215776) (lf 3252619) (lf 3252619)))) (node (node (node (lf 319495) (lf 12483387450) (lf 828755796904312874) (lf 319495)) (node (lf 7046897701) (lf 1116994974249336884) (lf 7046897701) (lf 7046897701)) (node (lf 15906480331) (lf 1130514567211335702) (lf 15906480331) (lf 15906480331)) (node (lf 2056371) (lf 720652910891106316) (lf 2056371) (lf 2056371))) (node (node (lf 10805715085) (lf 2080903) (lf 10805715085) (lf 10805715085)) (node (lf 131953275011216) (lf 109963645616186) (lf 131953275011216) (lf 131953275011216)) (node (lf 117112149942421) (lf 1130522265537675312) (lf 117112149942421) (lf 117112149942421)) (node (lf 3522841) (lf 7010483405318030360596) (lf 3522841) (lf 3522841))) (node (node (lf 48929945346057) (lf 1035944469373550616) (lf 48929945346057) (lf 48929945346057)) (node (lf 136351858475188) (lf 16107798604) (lf 136351858475188) (lf 136351858475188)) (node (lf 14832853149) (lf 6493929528659879837704) (lf 14832853149) (lf 14832853149)) (node (lf 3539277) (lf 1071939182069088278) (lf 3539277) (lf 3539277))) (node (node (lf 2214830105) (lf 116558702215196) (lf 2214830105) (lf 2214830105)) (node (lf 125907571875973) (lf 136355549839460) (lf 125907571875973) (lf 125907571875973)) (node (lf 7047258185) (lf 7969786148149640167432) (lf 7047258185) (lf 7047258185)) (node (lf 112155286503435) (lf 6494001601647080685604) (lf 112155286503435) (lf 112155286503435))))) (node (node (node (node (lf 548875) (lf 954848891969896476) (lf 7969849213937586257956) (lf 548875)) (node (lf 8338730055520019054755) (lf 1117021360918183964) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 48933166964805) (lf 137997836664840) (lf 48933166964805) (lf 48933166964805)) (node (lf 15906726093) (lf 999873890375745544) (lf 15906726093) (lf 15906726093))) (node (node (lf 614411) (lf 136353133191244) (lf 972878680487936056) (lf 614411)) (node (lf 837764100167843978) (lf 125356405981236) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1958095) (lf 1130514567882424352) (lf 1958095) (lf 1958095)) (node (lf 2056413) (lf 765688907164893196) (lf 2056413) (lf 2056413))) (node (node (lf 12013756563) (lf 774704900767711256) (lf 12013756563) (lf 12013756563)) (node (lf 11363446580124630417428) (lf 17047175226) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 122609976631447) (lf 138003608223814) (lf 122609976631447) (lf 122609976631447)) (node (lf 3375405) (lf 7969822183543728963604) (lf 3375405) (lf 3375405))) (node (node (lf 85232590957989897477251082) (lf 16644964376) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 4228341815) (lf 1117021364676280404) (lf 4228341815) (lf 4228341815)) (node (lf 6913040483) (lf 6051252706886319079432) (lf 6913040483) (lf 6913040483)) (node (lf 3277151) (lf 6789167515727921758234) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1335443) (lf 1035922481624170540) (lf 8191147093527231856678) (lf 1335443)) (node (lf 1026919682161262724) (lf 7822338316140471222316) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 118760746287240) (lf 1130496974353940492) (lf 118760746287240) (lf 118760746287240)) (node (lf 132507192090831) (lf 6493920523659648335884) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 112710479126669) (lf 1035945571368353878) (lf 909834883848290372) (lf 112710479126669)) (node (lf 130304007577771) (lf 109963377180726) (lf 130304007577771) (lf 130304007577771)) (node (lf 131955087179920) (lf 1130496976098770982) (lf 131955087179920) (lf 131955087179920)) (node (lf 3547567) (lf 8191264172823892541452) (lf 3547567) (lf 3547567))) (node (node (lf 117110136348821) (lf 136350984929304) (lf 117110136348821) (lf 117110136348821)) (node (lf 93696104730989123407855638) (lf 117661166649416) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1117012018962530504) (lf 6051162634893771505672) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3506491) (lf 6789122477532624715798) (lf 3506491) (lf 3506491))) (node (node (lf 1279039888305635348) (lf 8633886960198017777692) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1597507) (lf 126458467762266) (lf 1597507) (lf 1597507)) (node (lf 1603338648727339044) (lf 7453223270889304653832) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3506539) (lf 6789140497428692369440) (lf 3506539) (lf 3506539)))) (node (node (node (lf 11074084997) (lf 981884783653765174) (lf 882796791127900198) (lf 11074084997)) (node (lf 2617548809) (lf 16107536428) (lf 2617548809) (lf 2617548809)) (node (lf 8634004080183119200394) (lf 1103483073708097556) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16175177905) (lf 7010456379322219577356) (lf 16175177905) (lf 16175177905))) (node (node (lf 1695889) (lf 15301959780) (lf 1695889) (lf 1695889)) (node (lf 7449485359) (lf 126456051843126) (lf 7449485359) (lf 7449485359)) (node (lf 8043744303020015894674) (lf 1130511270018580522) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3293455) (lf 6789095454835348815892) (lf 3293455) (lf 3293455))) (node (node (lf 100065692762246) (lf 139650459451416) (lf 100065692762246) (lf 100065692762246)) (node (lf 855784546461073558) (lf 1117021363870974024) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 121510733373595) (lf 6789068426640514777096) (lf 121510733373595) (lf 121510733373595)) (node (lf 3342663) (lf 7453277321781414592534) (lf 3342663) (lf 3342663))) (node (node (lf 990879889489035404) (lf 7896107269240841109532) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 46734143692805) (lf 16644882534) (lf 46734143692805) (lf 46734143692805)) (node (lf 61029808136231) (lf 6494019600652427411464) (lf 61029808136231) (lf 61029808136231)) (node (lf 3416479) (lf 7969822190140798730272) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1368199) (lf 131953878720570) (lf 909820590197129258) (lf 1368199)) (node (lf 7046832137) (lf 8633977045384704884788) (lf 7046832137) (lf 7046832137)) (node (lf 14832738501) (lf 1130493676758532122) (lf 14832738501) (lf 14832738501)) (node (lf 1126034062429536434) (lf 6125057699778824273932) (lf 1126034062429536434) (lf 1126034062429536434))) (node (node (lf 11879456905) (lf 131956697292900) (lf 11879456905) (lf 11879456905)) (node (lf 3691421747) (lf 112162668904506) (lf 3691421747) (lf 3691421747)) (node (lf 121510330671253) (lf 1130534360165761072) (lf 121510330671253) (lf 121510330671253)) (node (lf 3277083) (lf 7969714097152671875092) (lf 3277083) (lf 3277083))) (node (node (lf 48930482233365) (lf 14362001432) (lf 48930482233365) (lf 48930482233365)) (node (lf 16644513972) (lf 1117018065604477004) (lf 16644513972) (lf 16644513972)) (node (lf 995415378645057692) (lf 675614715594063880) (lf 995415378645057692) (lf 995415378645057692)) (node (lf 3473749) (lf 7010483408616565243930) (lf 3473749) (lf 3473749))) (node (node (lf 1319068) (lf 1117009266290098204) (lf 1319068) (lf 1319068)) (node (lf 125908377182341) (lf 1130480481410842632) (lf 125908377182341) (lf 125908377182341)) (node (lf 1630363545429098538) (lf 7969822176946659196936) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 119852807421963) (lf 7969741127546529169444) (lf 119852807421963) (lf 119852807421963))))) (node (node (node (node (lf 1106053) (lf 10470121500) (lf 909817291662245924) (lf 1106053)) (node (lf 6778429477) (lf 7822230229749414133804) (lf 6778429477) (lf 6778429477)) (node (lf 48933166964745) (lf 1130525561388253192) (lf 48933166964745) (lf 48933166964745)) (node (lf 16175177901) (lf 8191264170624869285896) (lf 16175177901) (lf 16175177901))) (node (node (lf 1663115) (lf 1035944471588290644) (lf 909828286778523704) (lf 1663115)) (node (lf 1053944578863022218) (lf 16644472884) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 13893214409) (lf 1103473179177041956) (lf 13893214409) (lf 13893214409)) (node (lf 137455329968348) (lf 6789194529629104635916) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 29139004497941) (lf 963856087935844376) (lf 29139004497941) (lf 29139004497941)) (node (lf 101716973740181) (lf 1117019163908161594) (lf 101716973740181) (lf 101716973740181)) (node (lf 122060287959190) (lf 1130525565817438282) (lf 122060287959190) (lf 122060287959190)) (node (lf 3375413) (lf 7969876226739257507860) (lf 3375413) (lf 3375413))) (node (node (lf 120409073885339) (lf 7822194192156302082076) (lf 120409073885339) (lf 120409073885339)) (node (lf 12819316918) (lf 1144034166481567830) (lf 12819316918) (lf 12819316918)) (node (lf 15772459235) (lf 7231844327605877866504) (lf 15772459235) (lf 15772459235)) (node (lf 3391845) (lf 8781415875692177211418) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1089541) (lf 136350985707564) (lf 7231952430489609371686) (lf 1089541)) (node (lf 3691307043) (lf 8634031084182186917932) (lf 3691307043) (lf 3691307043)) (node (lf 58829979623499) (lf 1130514566540247052) (lf 58829979623499) (lf 58829979623499)) (node (lf 140203773485287) (lf 666609715362562060) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 112711552835717) (lf 14630838362) (lf 1071967769371164742) (lf 112711552835717)) (node (lf 97318390243469) (lf 8412634131997808754742) (lf 97318390243469) (lf 97318390243469)) (node (lf 6107619411) (lf 1130507971215212582) (lf 6107619411) (lf 6107619411)) (node (lf 3227913) (lf 5682272796012252938260) (lf 3227913) (lf 3227913))) (node (node (lf 954862087519248530) (lf 1026919677798285336) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 101717107957927) (lf 1117012567777820744) (lf 101717107957927) (lf 101717107957927)) (node (lf 136354006221000) (lf 7010393326728413020168) (lf 136354006221000) (lf 136354006221000)) (node (lf 3350935) (lf 6125057705276382412822) (lf 3350935) (lf 3350935))) (node (node (lf 88521223397517) (lf 7527091322972686172188) (lf 88521223397517) (lf 88521223397517)) (node (lf 5033746499) (lf 17047437402) (lf 5033746499) (lf 5033746499)) (node (lf 130307497681061) (lf 8781388844198808289288) (lf 130307497681061) (lf 130307497681061)) (node (lf 3309935) (lf 6789149504627947126816) (lf 3309935) (lf 3309935)))) (node (node (node (lf 13221601413) (lf 1035927979182309430) (lf 909818391173873702) (lf 13221601413)) (node (lf 7046832167) (lf 1080989266438029356) (lf 7046832167) (lf 7046832167)) (node (lf 1679437) (lf 1130488178931875862) (lf 1679437) (lf 1679437)) (node (lf 811059) (lf 7969687071156861091852) (lf 811059) (lf 811059))) (node (node (lf 1187857) (lf 15704580202) (lf 1187857) (lf 1187857)) (node (lf 4228243495) (lf 17047142454) (lf 4228243495) (lf 4228243495)) (node (lf 1531272257522515988) (lf 134701583761450) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3227925) (lf 7453178241490100633620) (lf 3227925) (lf 3227925))) (node (node (lf 18143619768341) (lf 136352864206872) (lf 18143619768341) (lf 18143619768341)) (node (lf 31339772813337) (lf 8634031101774372962380) (lf 31339772813337) (lf 31339772813337)) (node (lf 120410684874907) (lf 7453151213295266594824) (lf 120410684874907) (lf 120410684874907)) (node (lf 3195211) (lf 828744801788035094) (lf 3195211) (lf 3195211))) (node (node (lf 6375612447) (lf 8633977032190565351452) (lf 6375612447) (lf 6375612447)) (node (lf 125907571876035) (lf 17047568490) (lf 125907571876035) (lf 125907571876035)) (node (lf 15973802210) (lf 7453250292487068925960) (lf 15973802210) (lf 15973802210)) (node (lf 85770966892568) (lf 882793492593016864) (lf 85770966892568) (lf 85770966892568)))) (node (node (node (lf 4899151881) (lf 954873081225707592) (lf 828759095439196208) (lf 4899151881)) (node (lf 10920940896786848186376) (lf 1117004869854134324) (lf 10920940896786848186376) (lf 10920940896786848186376)) (node (lf 15906480269) (lf 1130507970409906202) (lf 15906480269) (lf 15906480269)) (node (lf 2007221) (lf 7453223273088327909388) (lf 2007221) (lf 2007221))) (node (node (lf 1450129) (lf 131956831510630) (lf 1450129) (lf 1450129)) (node (lf 12550840499) (lf 8043744288718243676218) (lf 12550840499) (lf 12550840499)) (node (lf 9003002017000365523092) (lf 138001058168888) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3473693) (lf 7010501419716539875348) (lf 3473693) (lf 3473693))) (node (node (lf 31338296188937) (lf 131956025802776) (lf 31338296188937) (lf 31338296188937)) (node (lf 1414164371814629402) (lf 117661971955796) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1576312102422429726) (lf 675614717875765256) (lf 1576312102422429726) (lf 1576312102422429726)) (node (lf 3408215) (lf 7969714100451206758426) (lf 3408215) (lf 3408215))) (node (node (lf 2617548835) (lf 1144034162589253660) (lf 2617548835) (lf 2617548835)) (node (lf 8412670170696942895236) (lf 1130485978969063432) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 131407546245291) (lf 7453340364479616499720) (lf 131407546245291) (lf 131407546245291)) (node (lf 1138712) (lf 7453250307880231714852) (lf 1138712) (lf 1138712))))) (node (node (node (node (lf 1597573) (lf 1035913685531148316) (lf 7010528451209908797478) (lf 1597573)) (node (lf 125906229436579) (lf 1116991675177533484) (lf 125906229436579) (lf 125906229436579)) (node (lf 57729259970569) (lf 1103463281961631756) (lf 57729259970569) (lf 57729259970569)) (node (lf 8855504637150434525356) (lf 999873891047030792) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 42334217707533) (lf 981902375839809622) (lf 882809985267433534) (lf 42334217707533)) (node (lf 24741897609229) (lf 8634112153373526245428) (lf 24741897609229) (lf 24741897609229)) (node (lf 13758963857) (lf 1130507971080994852) (lf 13758963857) (lf 13758963857)) (node (lf 140204511576254) (lf 7969822179145682452492) (lf 140204511576254) (lf 140204511576254))) (node (node (lf 83417800140907063963435012) (lf 1053928081825431576) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1098979476296319124) (lf 139654084378682) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 48934106603545) (lf 138003608305758) (lf 48934106603545) (lf 48934106603545)) (node (lf 3506485) (lf 972858890352525332) (lf 3506485) (lf 3506485))) (node (node (lf 981886983818403978) (lf 1116987276057215004) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 139650796044470) (lf 16107880534) (lf 139650796044470) (lf 139650796044470)) (node (lf 15504007363) (lf 8191075019440519381000) (lf 15504007363) (lf 15504007363)) (node (lf 3539301) (lf 828747000811290650) (lf 3539301) (lf 3539301)))) (node (node (node (lf 4630585349) (lf 12080734260) (lf 8191183122324250886182) (lf 4630585349)) (node (lf 127005875298467) (lf 1080981569856520236) (lf 127005875298467) (lf 127005875298467)) (node (lf 120410416455883) (lf 1130534357749841932) (lf 120410416455883) (lf 120410416455883)) (node (lf 1144046262788374758) (lf 666609717644263436) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 7527046280383705464964) (lf 1035947770391609434) (lf 1071967769371410506) (lf 7527046280383705464964)) (node (lf 792728653582860428) (lf 8634031089679745056822) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14698586323) (lf 1130525563401519142) (lf 14698586323) (lf 14698586323)) (node (lf 3195149) (lf 6789077440436839301140) (lf 3195149) (lf 3195149))) (node (node (lf 30238247673875) (lf 900819985864507416) (lf 30238247673875) (lf 30238247673875)) (node (lf 101717107859607) (lf 16107765832) (lf 101717107859607) (lf 101717107859607)) (node (lf 1558297154224275530) (lf 8190984947447971807240) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3178821) (lf 7231862349700968775702) (lf 3178821) (lf 3178821))) (node (node (lf 121506572230797) (lf 1144014371379658780) (lf 121506572230797) (lf 121506572230797)) (node (lf 14161633475) (lf 1117021365078933594) (lf 14161633475) (lf 14161633475)) (node (lf 1099008066820260004) (lf 7010510420318724866056) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3424627) (lf 747685506053357600) (lf 3424627) (lf 3424627)))) (node (node (node (lf 7231862348606289805445) (lf 918836587893719098) (lf 1071947978162110502) (lf 7231862348606289805445)) (node (lf 3825606693) (lf 136355549380652) (lf 3825606693) (lf 3825606693)) (node (lf 1495237412451287052) (lf 1130507970141470742) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2007251) (lf 6272613637970259607564) (lf 2007251) (lf 2007251))) (node (node (lf 2214731785) (lf 1966219) (lf 2214731785) (lf 2214731785)) (node (lf 401453) (lf 1117021362663014454) (lf 401453) (lf 401453)) (node (lf 119311307530437) (lf 1130507971886301232) (lf 119311307530437) (lf 119311307530437)) (node (lf 3277079) (lf 6125039689778361270292) (lf 3277079) (lf 3277079))) (node (node (lf 18143619768329) (lf 136353132675096) (lf 18143619768329) (lf 18143619768329)) (node (lf 3825639449) (lf 119860458373196) (lf 3825639449) (lf 3825639449)) (node (lf 9224362949183415074970) (lf 5682272789415183171592) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3375437) (lf 882787997316579350) (lf 3375437) (lf 3375437))) (node (node (lf 4228112407) (lf 8633995046589074866204) (lf 4228112407) (lf 4228112407)) (node (lf 117111747322053) (lf 1080990369707769956) (lf 117111747322053) (lf 117111747322053)) (node (lf 130857387704486) (lf 7010555456314998652936) (lf 130857387704486) (lf 130857387704486)) (node (lf 100064886702104) (lf 909815092638990368) (lf 100064886702104) (lf 100064886702104)))) (node (node (node (lf 900799099506311300) (lf 13422911560) (lf 882802290967740464) (lf 900799099506311300)) (node (lf 58827831861283) (lf 8486457135990288580660) (lf 58827831861283) (lf 58827831861283)) (node (lf 5302214727) (lf 1130525562596212762) (lf 5302214727) (lf 5302214727)) (node (lf 16712106200) (lf 6494001588452941152268) (lf 16712106200) (lf 16712106200))) (node (node (lf 1812127763) (lf 139653412601867) (lf 1812127763) (lf 1812127763)) (node (lf 12282388643) (lf 8634058113476532584506) (lf 12282388643) (lf 12282388643)) (node (lf 52232775720983) (lf 1130525565012131902) (lf 52232775720983) (lf 52232775720983)) (node (lf 3277089) (lf 6789149498030877360148) (lf 3277089) (lf 3277089))) (node (node (lf 84628054252196339615170568) (lf 15435874328) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 105015911211163) (lf 126458065109076) (lf 105015911211163) (lf 105015911211163)) (node (lf 140202699612367) (lf 6125012661583527231496) (lf 140202699612367) (lf 140202699612367)) (node (lf 3359067) (lf 6272640667264605274138) (lf 3359067) (lf 3359067))) (node (node (lf 11476967587) (lf 16107405340) (lf 11476967587) (lf 11476967587)) (node (lf 56630151028807) (lf 1130494775062216712) (lf 56630151028807) (lf 56630151028807)) (node (lf 129207851638955) (lf 882780298453483528) (lf 129207851638955) (lf 129207851638955)) (node (lf 128649974185995) (lf 792723699068698660) (lf 128649974185995) (lf 128649974185995)))))) (node (node (node (node (node (lf 548869) (lf 819740903416971292) (lf 7453313358275015016484) (lf 548869)) (node (lf 15235080355) (lf 1117018062383251484) (lf 15235080355) (lf 15235080355)) (node (lf 98531217821735768226848774) (lf 1130507969201946632) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 9224444022773874507946) (lf 8781532959386884407304) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 106507) (lf 1035940073810214988) (lf 855785091249979448) (lf 106507)) (node (lf 129204227498147) (lf 119858847760436) (lf 129204227498147) (lf 129204227498147)) (node (lf 7449862223) (lf 1130500274231050272) (lf 7449862223) (lf 7449862223)) (node (lf 2056411) (lf 8781397853597086302220) (lf 2056411) (lf 2056411))) (node (node (lf 10403111059) (lf 16644964491) (lf 10403111059) (lf 10403111059)) (node (lf 1482805) (lf 128655343566906) (lf 1482805) (lf 1482805)) (node (lf 122610110882003) (lf 1103500669115629636) (lf 122610110882003) (lf 122610110882003)) (node (lf 3195179) (lf 792714905257377812) (lf 3195179) (lf 3195179))) (node (node (lf 50031738740763) (lf 136354743484440) (lf 50031738740763) (lf 50031738740763)) (node (lf 1126002723126591642) (lf 8634103163766457532500) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 139652943757518) (lf 7453178234893030866952) (lf 139652943757518) (lf 139652943757518)) (node (lf 3539291) (lf 8191102050933888303130) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1204363) (lf 918828891312324652) (lf 792724798580326438) (lf 1204363)) (node (lf 810742502000967812) (lf 102266124582956) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 13490495625) (lf 1103472078054785036) (lf 13490495625) (lf 13490495625)) (node (lf 13503516619794991923246) (lf 6051198665889813790732) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 81000834017446539126980612) (lf 1026938372113596502) (lf 972881980096708670) (lf 81000834017446539126980612)) (node (lf 1351106279510409228) (lf 8486340043499488362550) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1080977173958426768) (lf 134701181108260) (lf 1080977173958426768) (lf 1080977173958426768)) (node (lf 3318163) (lf 76972793839628) (lf 3318163) (lf 3318163))) (node (node (lf 117110136283283) (lf 954857684640038936) (lf 117110136283283) (lf 117110136283283)) (node (lf 34638307581975) (lf 116561655005256) (lf 34638307581975) (lf 34638307581975)) (node (lf 136903762043093) (lf 5534653800828964536328) (lf 136903762043093) (lf 136903762043093)) (node (lf 3359035) (lf 8191048005539336503318) (lf 3359035) (lf 3359035))) (node (node (lf 18143888236557) (lf 98966515908636) (lf 18143888236557) (lf 18143888236557)) (node (lf 3825606689) (lf 1117021364810498134) (lf 3825606689) (lf 3825606689)) (node (lf 1876069) (lf 6789140484234552836104) (lf 1876069) (lf 1876069)) (node (lf 3391851) (lf 972862188887408666) (lf 3391851) (lf 3391851)))) (node (node (node (lf 4630814725) (lf 837769595577647158) (lf 7969849215037097885734) (lf 4630814725)) (node (lf 1035927981061849222) (lf 1117012565898772524) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 129206509461699) (lf 1130496974890811412) (lf 129206509461699) (lf 129206509461699)) (node (lf 16175194349) (lf 6125012663782550487052) (lf 16175194349) (lf 16175194349))) (node (node (lf 81605370723245044590002182) (lf 139652607598682) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3288719403) (lf 119858981978166) (lf 3288719403) (lf 3288719403)) (node (lf 14430134419) (lf 1130500274902138922) (lf 14430134419) (lf 14430134419)) (node (lf 3211535) (lf 675621314945531924) (lf 3211535) (lf 3211535))) (node (node (lf 84023517546408279848181766) (lf 139650190983192) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 855785096552530070) (lf 1080990367828721736) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 122610379350219) (lf 6124985639985762959368) (lf 122610379350219) (lf 122610379350219)) (node (lf 3227975) (lf 7453232285785140805654) (lf 3227975) (lf 3227975))) (node (node (lf 990879889489084564) (lf 1144016570402947100) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 46734412161093) (lf 17047519332) (lf 46734412161093) (lf 46734412161093)) (node (lf 61029942616135) (lf 8191102041038283653128) (lf 61029942616135) (lf 61029942616135)) (node (lf 3449251) (lf 7231952427191074488352) (lf 3449251) (lf 3449251)))) (node (node (node (lf 581639) (lf 1026922978950807610) (lf 7453340383171314171946) (lf 581639)) (node (lf 7046733833) (lf 7822320306140008218676) (lf 7046733833) (lf 7046733833)) (node (lf 13758980237) (lf 1130525562327777302) (lf 13758980237) (lf 13758980237)) (node (lf 1859795) (lf 7453205258689818394636) (lf 1859795) (lf 1859795))) (node (node (lf 11879456909) (lf 2080779) (lf 11879456909) (lf 11879456909)) (node (lf 131953275011216) (lf 1117002671233499194) (lf 131953275011216) (lf 131953275011216)) (node (lf 121510599237829) (lf 1130525564072607792) (lf 121510599237829) (lf 121510599237829)) (node (lf 3162395) (lf 7231844334202947633172) (lf 3162395) (lf 3162395))) (node (node (lf 48932092846103) (lf 1053958868151468056) (lf 48932092846103) (lf 48932092846103)) (node (lf 136351858475188) (lf 16644669516) (lf 136351858475188) (lf 136351858475188)) (node (lf 14832804045) (lf 6789077433839769534472) (lf 14832804045) (lf 14832804045)) (node (lf 3375445) (lf 6125039693076896153626) (lf 3375445) (lf 3375445))) (node (node (lf 10625473221738958618640) (lf 8412670146501176623132) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 125908377247941) (lf 1080992568865276006) (lf 125908377247941) (lf 125908377247941)) (node (lf 1925227) (lf 8191147077034557440008) (lf 1925227) (lf 1925227)) (node (lf 116557292929048) (lf 6789149506826970382372) (lf 116557292929048) (lf 116557292929048))))) (node (node (node (node (lf 286739) (lf 954848892238331932) (lf 7453367401470543560740) (lf 286739)) (node (lf 1351717) (lf 1144042958682406940) (lf 1351717) (lf 1351717)) (node (lf 57729259987013) (lf 1130514566271811592) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906726061) (lf 74773770584072) (lf 15906726061) (lf 15906726061))) (node (node (lf 1155211) (lf 14228185172) (lf 101162049650744) (lf 1155211)) (node (lf 1053936882281627786) (lf 126455917625396) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 14966972619) (lf 1130525562998865952) (lf 14966972619) (lf 14966972619)) (node (lf 2007277) (lf 7453250294686092181516) (lf 2007277) (lf 2007277))) (node (node (lf 14161240211) (lf 819740897712504856) (lf 14161240211) (lf 14161240211)) (node (lf 1387137825643986964) (lf 1117018064396517434) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 122060287959250) (lf 16442523718) (lf 122060287959250) (lf 122060287959250)) (node (lf 3457325) (lf 828743702276407316) (lf 3457325) (lf 3457325))) (node (node (lf 85232590957989897410068490) (lf 17047683096) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 4228341807) (lf 136355549708372) (lf 4228341807) (lf 4228341807)) (node (lf 7181475939) (lf 6125039683181291503624) (lf 7181475939) (lf 7181475939)) (node (lf 3318163) (lf 7010528444612839030810) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1597587) (lf 131952938418187) (lf 792724800862027814) (lf 1597587)) (node (lf 8412526040113556504708) (lf 112161729380396) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1663051) (lf 1130500272888872972) (lf 1663051) (lf 1663051)) (node (lf 140203907735783) (lf 6789068428839538032652) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 112711552868493) (lf 131955757768790) (lf 972885278631592004) (lf 112711552868493)) (node (lf 95119232770189) (lf 1144024268729286710) (lf 95119232770189) (lf 95119232770189)) (node (lf 1728595) (lf 1130500274633703462) (lf 1728595) (lf 1728595)) (node (lf 3383707) (lf 909804097522712588) (lf 3383707) (lf 3383707))) (node (node (lf 117110136283269) (lf 900818886352863256) (lf 117110136283269) (lf 117110136283269)) (node (lf 93696104703966975552176150) (lf 119860189937736) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 119311374647496) (lf 6124949611188743929864) (lf 119311374647496) (lf 119311374647496)) (node (lf 3522875) (lf 7969714098252183502870) (lf 3522875) (lf 3522875))) (node (node (lf 1279039888305635340) (lf 1116991674103791644) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 4765294659) (lf 128657491050586) (lf 4765294659) (lf 4765294659)) (node (lf 13134550210374361710628) (lf 7969732104954111623176) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3539307) (lf 7969732118148251156512) (lf 3539307) (lf 3539307)))) (node (node (node (lf 13221568645) (lf 12214919222) (lf 882796793409601574) (lf 13221568645)) (node (lf 7046750245) (lf 16644407340) (lf 7046750245) (lf 7046750245)) (node (lf 8634058124478226456714) (lf 1130507970007253012) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 132507124990128) (lf 7231817308207136849932) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 1695883) (lf 15436144742) (lf 1695883) (lf 1695883)) (node (lf 3154468903) (lf 128655075131446) (lf 3154468903) (lf 3154468903)) (node (lf 1744981) (lf 138000118366250) (lf 1744981) (lf 1744981)) (node (lf 3326223) (lf 7010456383720266088468) (lf 3326223) (lf 3326223))) (node (node (lf 117657878806662) (lf 954873077803057176) (lf 117657878806662) (lf 117657878806662)) (node (lf 1515577) (lf 136355549610056) (lf 1515577) (lf 1515577)) (node (lf 122610245066955) (lf 7010429355525432049672) (lf 122610245066955) (lf 122610245066955)) (node (lf 3408201) (lf 792716004769005590) (lf 3408201) (lf 3408201))) (node (node (lf 2214846491) (lf 8043681221830785957916) (lf 2214846491) (lf 2214846491)) (node (lf 55531042086981) (lf 17047535718) (lf 55531042086981) (lf 55531042086981)) (node (lf 108203214782563847118798918) (lf 7010528434717234380808) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3383707) (lf 828750299346173984) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1122313) (lf 136351925231674) (lf 7231952435987167510576) (lf 1122313)) (node (lf 7046897673) (lf 1117002670830846004) (lf 7046897673) (lf 7046897673)) (node (lf 15906480325) (lf 1130494776270176282) (lf 15906480325) (lf 15906480325)) (node (lf 2040053) (lf 6272631652368769122316) (lf 2040053) (lf 2040053))) (node (node (lf 1187977) (lf 136354743804004) (lf 1187977) (lf 1187977)) (node (lf 3959857203) (lf 1117004870256787514) (lf 3959857203) (lf 3959857203)) (node (lf 9003002018649834406084) (lf 134702523007032) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3326235) (lf 720657311219318804) (lf 3326235) (lf 3326235))) (node (node (lf 31337759285257) (lf 1053959967663112216) (lf 31337759285257) (lf 31337759285257)) (node (lf 1531963) (lf 1117019165116121164) (lf 1531963) (lf 1531963)) (node (lf 1826911) (lf 7453160220494521352200) (lf 1826911) (lf 1826911)) (node (lf 3490133) (lf 7231844337501482516506) (lf 3490133) (lf 3490133))) (node (node (lf 10805805200) (lf 117658213859356) (lf 10805805200) (lf 10805805200)) (node (lf 8412670172896167502018) (lf 1103463281693196296) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1630363545428901930) (lf 828737105206640648) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 196615) (lf 747687705076613156) (lf 196615) (lf 196615))))) (node (node (node (node (lf 1138821) (lf 1026906486007955484) (lf 972867686445547556) (lf 1138821)) (node (lf 55528894341157) (lf 8043591158634331406380) (lf 55528894341157) (lf 55528894341157)) (node (lf 57729259986953) (lf 134699302060040) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906676941) (lf 909801898499457032) (lf 15906676941) (lf 15906676941))) (node (node (lf 1155085) (lf 131955623100427) (lf 972878681561825336) (lf 1155085)) (node (lf 1417261) (lf 17047126068) (lf 1417261) (lf 1417261)) (node (lf 16174932173) (lf 1130494776941264932) (lf 16174932173) (lf 16174932173)) (node (lf 140203773386943) (lf 7453277316283856453644) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 46731190542357) (lf 10469212184) (lf 46731190542357) (lf 46731190542357)) (node (lf 99517816152213) (lf 1144040761672384570) (lf 99517816152213) (lf 99517816152213)) (node (lf 122060220809366) (lf 138002266128458) (lf 122060220809366) (lf 122060220809366)) (node (lf 3391797) (lf 972858889278636052) (lf 3391797) (lf 3391797))) (node (node (lf 120409073868947) (lf 94568469331996) (lf 120409073868947) (lf 120409073868947)) (node (lf 139650796044470) (lf 125358687682646) (lf 139650796044470) (lf 139650796044470)) (node (lf 15369789635) (lf 720650711867850760) (lf 15369789635) (lf 15369789635)) (node (lf 3424613) (lf 7453277323980437848090) (lf 3424613) (lf 3424613)))) (node (node (node (lf 872488965) (lf 954862086377865268) (lf 828753595599355942) (lf 872488965)) (node (lf 6912663591) (lf 1117009267363840044) (lf 6912663591) (lf 6912663591)) (node (lf 99739700883462732043010058) (lf 1130525561656688652) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 131407411994831) (lf 7453151215494289850380) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 112711552966797) (lf 14630469643) (lf 999917870841004102) (lf 112711552966797)) (node (lf 130304007577765) (lf 1117004869988352054) (lf 130304007577765) (lf 130304007577765)) (node (lf 6107586627) (lf 134701315047462) (lf 6107586627) (lf 6107586627)) (node (lf 3260681) (lf 5903633724897170210836) (lf 3260681) (lf 3260681))) (node (node (lf 954862087049461892) (lf 1035926877187244056) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 101717107957911) (lf 125357748158536) (lf 101717107957911) (lf 101717107957911)) (node (lf 136354006204616) (lf 7231754255613330292744) (lf 136354006204616) (lf 136354006204616)) (node (lf 3375425) (lf 6493992586751244533782) (lf 3375425) (lf 3375425))) (node (node (lf 121506840682651) (lf 7822239228152575868956) (lf 121506840682651) (lf 121506840682651)) (node (lf 13624713411) (lf 1117018066544001114) (lf 13624713411) (lf 13624713411)) (node (lf 125909316706469) (lf 6272640657369000624136) (lf 125909316706469) (lf 125909316706469)) (node (lf 3482023) (lf 7010510433512864399392) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11074183301) (lf 131953610285110) (lf 8781559997477323096102) (lf 11074183301)) (node (lf 3825524745) (lf 1117018063456993324) (lf 3825524745) (lf 3825524745)) (node (lf 42336231399437) (lf 1130494776001740822) (lf 42336231399437) (lf 42336231399437)) (node (lf 679987) (lf 693631315408535564) (lf 679987) (lf 679987))) (node (node (lf 1140957193) (lf 15704342539) (lf 1140957193) (lf 1140957193)) (node (lf 7449468967) (lf 1144039661892304950) (lf 7449468967) (lf 7449468967)) (node (lf 1531270608053633044) (lf 138000118644778) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3162391) (lf 7969687075554907602964) (lf 3162391) (lf 3162391))) (node (node (lf 13745439023113) (lf 139651399090200) (lf 13745439023113) (lf 13745439023113)) (node (lf 466999) (lf 1117009269511323724) (lf 466999) (lf 466999)) (node (lf 9224371956933029675210) (lf 7969660047360073564168) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3260747) (lf 7969849206241004863510) (lf 3260747) (lf 3260747))) (node (node (lf 2080595991) (lf 1080973872201269276) (lf 2080595991) (lf 2080595991)) (node (lf 117111747289283) (lf 2031856) (lf 117111747289283) (lf 117111747289283)) (node (lf 130857387704486) (lf 8191120055436793167880) (lf 130857387704486) (lf 130857387704486)) (node (lf 85771235328024) (lf 882793494874718240) (lf 85771235328024) (lf 85771235328024)))) (node (node (node (lf 79791760533807327459983364) (lf 981894679258415176) (lf 7969849220534656024624) (lf 79791760533807327459983364)) (node (lf 1400875) (lf 8043735278220454035508) (lf 1400875) (lf 1400875)) (node (lf 121509793800333) (lf 1130511268944838682) (lf 121509793800333) (lf 121509793800333)) (node (lf 7986798679) (lf 738667311682322444) (lf 7986798679) (lf 7986798679))) (node (node (lf 1204243) (lf 136354877988966) (lf 1204243) (lf 1204243)) (node (lf 12148170915) (lf 117660227125306) (lf 12148170915) (lf 12148170915)) (node (lf 9003002018649834291348) (lf 1130511271360757822) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3490077) (lf 738671709728833556) (lf 3490077) (lf 3490077))) (node (node (lf 48930482233353) (lf 136354072313880) (lf 48930482233353) (lf 48930482233353)) (node (lf 1414162721943142426) (lf 1117010369559838804) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 12913148743045081579550) (lf 8781325793804024987656) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3424599) (lf 6493992588950267789338) (lf 3424599) (lf 3424599))) (node (node (lf 2885984291) (lf 125354795368476) (lf 2885984291) (lf 2885984291)) (node (lf 8412670172895966150788) (lf 1130488177992351752) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 131407411962059) (lf 7969849198544423469064) (lf 131407411962059) (lf 131407411962059)) (node (lf 125353386082328) (lf 765702103586127908) (lf 125353386082328) (lf 125353386082328))))) (node (node (node (node (lf 1138823) (lf 1053928084040663068) (lf 7453250308979743342630) (lf 1138823)) (node (lf 99517413499013) (lf 7896026213243641315372) (lf 99517413499013) (lf 99517413499013)) (node (lf 57730333745161) (lf 1130484879725854732) (lf 57730333745161) (lf 57730333745161)) (node (lf 1957999) (lf 1071931485487693832) (lf 1957999) (lf 1957999))) (node (node (lf 42333143932933) (lf 14362402902) (lf 7969876249829001691198) (lf 42333143932933)) (node (lf 26941055082509) (lf 1117021362528796724) (lf 26941055082509) (lf 26941055082509)) (node (lf 16174915729) (lf 134701180829732) (lf 16174915729) (lf 16174915729)) (node (lf 1148555359906676926) (lf 828739304229896204) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 83418980732527781374738436) (lf 136349911056408) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 9002839869819446395028) (lf 139654621249594) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 48934106505241) (lf 1130534363252768862) (lf 48934106505241) (lf 48934106505241)) (node (lf 3522869) (lf 1071938082557460500) (lf 3522869) (lf 3522869))) (node (node (lf 8043618171440365453450) (lf 1144008873821437980) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 4228325425) (lf 16644751446) (lf 4228325425) (lf 4228325425)) (node (lf 15504007331) (lf 720650714149552136) (lf 15504007331) (lf 15504007331)) (node (lf 3424615) (lf 8191210137324945391642) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1409392645) (lf 1035926879670681652) (lf 828753597881057318) (lf 1409392645)) (node (lf 100066766635142) (lf 1144031964639707180) (lf 100066766635142) (lf 100066766635142)) (node (lf 129206509478091) (lf 1130488178797658132) (lf 129206509478091) (lf 129206509478091)) (node (lf 1080995317913796814) (lf 8781316788803793485836) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 7527046286980976582794) (lf 1053962166686400519) (lf 999917871512141912) (lf 7527046286980976582794)) (node (lf 1062946280693907620) (lf 1117009268034928694) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14295916739) (lf 134701315325990) (lf 14295916739) (lf 14295916739)) (node (lf 3244301) (lf 7010438369321756573716) (lf 3244301) (lf 3244301))) (node (node (lf 30238650343447) (lf 918834384642424856) (lf 30238650343447) (lf 30238650343447)) (node (lf 105015642841255) (lf 16644636744) (lf 105015642841255) (lf 105015642841255)) (node (lf 1558297154224275482) (lf 630578721601978376) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3195205) (lf 6494001593950499291158) (lf 3195205) (lf 3195205))) (node (node (lf 88521223348365) (lf 7527109337371195686940) (lf 88521223348365) (lf 88521223348365)) (node (lf 15235375299) (lf 126459138850916) (lf 15235375299) (lf 15235375299)) (node (lf 1099004218327990436) (lf 7231871349203642138632) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3473779) (lf 7453250305681208459296) (lf 3473779) (lf 3473779)))) (node (node (node (lf 1105927) (lf 981886982408585274) (lf 7453277332776530870314) (lf 1105927)) (node (lf 3288637449) (lf 7379517383576880857140) (lf 3288637449) (lf 3288637449)) (node (lf 182524098150412) (lf 1103489670912180246) (lf 182524098150412) (lf 182524098150412)) (node (lf 2007219) (lf 6789122472035066576908) (lf 2007219) (lf 2007219))) (node (node (lf 3288473609) (lf 2031751) (lf 3288473609) (lf 3288473609)) (node (lf 132503030833297) (lf 1144042960427237430) (lf 132503030833297) (lf 132503030833297)) (node (lf 119311307530389) (lf 1130511270421233712) (lf 119311307530389) (lf 119311307530389)) (node (lf 3326231) (lf 6272613642368306118676) (lf 3326231) (lf 3326231))) (node (node (lf 31338296188951) (lf 981901273039798296) (lf 31338296188951) (lf 31338296188951)) (node (lf 466969) (lf 125358016593996) (lf 466969) (lf 466969)) (node (lf 9224371956382669815962) (lf 5903633718300100444168) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3440973) (lf 999881586957139990) (lf 3440973) (lf 3440973))) (node (node (lf 6375596055) (lf 1117004868243521564) (lf 6375596055) (lf 6375596055)) (node (lf 125907840344261) (lf 1117019166726733924) (lf 125907840344261) (lf 125907840344261)) (node (lf 57731273498697) (lf 7231916385199915925512) (lf 57731273498697) (lf 57731273498697)) (node (lf 102263641554968) (lf 972865487422292000) (lf 102263641554968) (lf 102263641554968)))) (node (node (node (lf 109960357789828) (lf 1035937874786959432) (lf 96764003139632) (lf 109960357789828)) (node (lf 90067113590792198824411146) (lf 8634031088580233429044) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6375989323) (lf 137999044902938) (lf 6375989323) (lf 6375989323)) (node (lf 16712106168) (lf 6789149493632830849036) (lf 16712106168) (lf 16712106168))) (node (node (lf 10134659219) (lf 139653412905062) (lf 10134659219) (lf 10134659219)) (node (lf 12282388627) (lf 1117012566838296634) (lf 12282388627) (lf 12282388627)) (node (lf 48934106488855) (lf 134702925938750) (lf 48934106488855) (lf 48934106488855)) (node (lf 3260711) (lf 7010510426915794632724) (lf 3260711) (lf 3260711))) (node (node (lf 84628054252200188107194376) (lf 15704342552) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 102816351084699) (lf 128657088397396) (lf 102816351084699) (lf 102816351084699)) (node (lf 140202699579599) (lf 6272586614173472079880) (lf 140202699579599) (lf 140202699579599)) (node (lf 3391835) (lf 6789149501329412243482) (lf 3391835) (lf 3391835))) (node (node (lf 12013838499) (lf 16644276252) (lf 12013838499) (lf 12013838499)) (node (lf 56630687899719) (lf 1130496974085505032) (lf 56630687899719) (lf 56630687899719)) (node (lf 9224444023324234498250) (lf 7453367386077380771848) (lf 9224444023324234498250) (lf 9224444023324234498250)) (node (lf 16107266072) (lf 7453277329477995986980) (lf 16107266072) (lf 16107266072)))))) (node (node (node (node (node (lf 155659) (lf 837755301926486044) (lf 7969822192339821985828) (lf 155659)) (node (lf 12013887651) (lf 1144039660147474460) (lf 12013887651) (lf 12013887651)) (node (lf 98531217821735768159698950) (lf 1103489669972656136) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16175177963) (lf 909801896486158344) (lf 16175177963) (lf 16175177963))) (node (node (lf 221195) (lf 1053954470104891403) (lf 7969876246530466807864) (lf 221195)) (node (lf 129205167038635) (lf 8486484157588052852788) (lf 129205167038635) (lf 129205167038635)) (node (lf 1695947) (lf 1103483074513403936) (lf 1695947) (lf 1695947)) (node (lf 2056379) (lf 6494019602851450667020) (lf 2056379) (lf 2056379))) (node (node (lf 12013723795) (lf 17047617547) (lf 12013723795) (lf 12013723795)) (node (lf 1387139475112869924) (lf 16107651130) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 119311441748119) (lf 134703328591940) (lf 119311441748119) (lf 119311441748119)) (node (lf 3244331) (lf 7010591491709087449108) (lf 3244331) (lf 3244331))) (node (node (lf 85231410240267290920763402) (lf 136354877718552) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 9224227823600260169882) (lf 1117018066141347924) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1144036915530088654) (lf 8191047997842755108872) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 3211615) (lf 747682207518474266) (lf 3211615) (lf 3211615)))) (node (node (node (lf 1335435) (lf 11543085067) (lf 7453277330577507614758) (lf 1335435)) (node (lf 1026919682631049378) (lf 1116994973712465964) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 119310502109321) (lf 1130493675819008012) (lf 119310502109321) (lf 119310502109321)) (node (lf 132507192090855) (lf 6124985642184786214924) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 95117487743109) (lf 1035945571099918422) (lf 972885277557702724) (lf 95117487743109)) (node (lf 97318390292645) (lf 8633913996089433210934) (lf 97318390292645) (lf 97318390292645)) (node (lf 131955221430416) (lf 1103512761596231716) (lf 131955221430416) (lf 131955221430416)) (node (lf 3350935) (lf 1071933684510670860) (lf 3350935) (lf 3350935))) (node (node (lf 99516339626117) (lf 11543085080) (lf 99516339626117) (lf 99516339626117)) (node (lf 93694038668630720082395158) (lf 1080980472223924296) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 136903762043081) (lf 5682227753418909384712) (lf 136903762043081) (lf 136903762043081)) (node (lf 3391803) (lf 6125039690877872898070) (lf 3391803) (lf 3391803))) (node (node (lf 15944730714125) (lf 8412526031313100505116) (lf 15944730714125) (lf 15944730714125)) (node (lf 401441) (lf 136355549724758) (lf 401441) (lf 401441)) (node (lf 57731139018789) (lf 7010501413119470108680) (lf 57731139018789) (lf 57731139018789)) (node (lf 3441003) (lf 6125057710773940551712) (lf 3441003) (lf 3441003)))) (node (node (node (lf 9463472261) (lf 900819990360948790) (lf 8191210143922015158310) (lf 9463472261)) (node (lf 3288653861) (lf 125355869110316) (lf 3288653861) (lf 3288653861)) (node (lf 129207314768067) (lf 1103478675661520916) (lf 129207314768067) (lf 129207314768067)) (node (lf 132507192107185) (lf 6272586616372495335436) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1187979) (lf 15301927012) (lf 1187979) (lf 1187979)) (node (lf 3288719399) (lf 1144034164334084150) (lf 3288719399) (lf 3288719399)) (node (lf 14698569923) (lf 1130504672948715562) (lf 14698569923) (lf 14698569923)) (node (lf 3244303) (lf 6125012668180596998164) (lf 3244303) (lf 3244303))) (node (node (lf 84023517546408279781031942) (lf 12482723864) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 828762948696850582) (lf 1117019164847685704) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 122610379350171) (lf 6272559592575707807752) (lf 122610379350171) (lf 122610379350171)) (node (lf 3260743) (lf 8191102048734865047574) (lf 3260743) (lf 3260743))) (node (node (lf 990879889489084556) (lf 7527172387765978988572) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 55530505183301) (lf 128658296356966) (lf 55530505183301) (lf 55530505183301)) (node (lf 61029942616103) (lf 747672311913824264) (lf 61029942616103) (lf 61029942616103)) (node (lf 3187075) (lf 828750297064472608) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1122439) (lf 1053944576715079738) (lf 882798992432857130) (lf 1122439)) (node (lf 3825606665) (lf 8043681235024925491252) (lf 3825606665) (lf 3825606665)) (node (lf 121509793849541) (lf 1130534358420930582) (lf 121509793849541) (lf 121509793849541)) (node (lf 1859763) (lf 7969714092754625363980) (lf 1859763) (lf 1859763))) (node (node (lf 1187981) (lf 1035953267949748324) (lf 1187981) (lf 1187981)) (node (lf 16107577488) (lf 1144024268997722170) (lf 16107577488) (lf 16107577488)) (node (lf 121510599237781) (lf 134701986414640) (lf 121510599237781) (lf 121510599237781)) (node (lf 3195163) (lf 720657308937617428) (lf 3195163) (lf 3195163))) (node (node (lf 18143619751945) (lf 136353669611544) (lf 18143619751945) (lf 18143619751945)) (node (lf 136351858475188) (lf 17047322700) (lf 136351858475188) (lf 136351858475188)) (node (lf 14832803997) (lf 7010438362724686807048) (lf 14832803997) (lf 14832803997)) (node (lf 3391829) (lf 6272613645666841002010) (lf 3391829) (lf 3391829))) (node (node (lf 10805805200) (lf 8486457122796149047324) (lf 10805805200) (lf 10805805200)) (node (lf 117111747289221) (lf 1117021365884239974) (lf 117111747289221) (lf 117111747289221)) (node (lf 61030076604459) (lf 792708308187611144) (lf 61030076604459) (lf 61030076604459)) (node (lf 116557561364504) (lf 7010510435711887654948) (lf 116557561364504) (lf 116557561364504))))) (node (node (node (node (lf 548883) (lf 10470088732) (lf 882795693897973796) (lf 548883)) (node (lf 3557138469) (lf 136355549249564) (lf 3557138469) (lf 3557138469)) (node (lf 40136939708425) (lf 1103500665089097736) (lf 40136939708425) (lf 40136939708425)) (node (lf 16175177957) (lf 1071931485487415304) (lf 16175177957) (lf 16175177957))) (node (node (lf 1269899) (lf 14227767307) (lf 1071957873766481976) (lf 1269899)) (node (lf 1053944578930204810) (lf 128654940913716) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 16040714443) (lf 134700912672800) (lf 16040714443) (lf 16040714443)) (node (lf 2007261) (lf 8191120057635816423436) (lf 2007261) (lf 2007261))) (node (node (lf 7748434236364146507923) (lf 900805692213133336) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1387139475112755220) (lf 1144039662160740410) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 999917878962176150) (lf 134706147213382) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 3506477) (lf 7969849205141493235732) (lf 3506477) (lf 3506477))) (node (node (lf 102814874558611) (lf 6641602571436743295004) (lf 102814874558611) (lf 102814874558611)) (node (lf 11732412989545260630046) (lf 119861129461846) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 7181492323) (lf 6493974564656153624584) (lf 7181492323) (lf 7181492323)) (node (lf 3514795) (lf 765696603746287642) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1597603) (lf 131952939196460) (lf 8781442903887011250214) (lf 1597603)) (node (lf 1026919682631049348) (lf 1117004869317263404) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 58829174317131) (lf 1130507969470382092) (lf 58829174317131) (lf 58829174317131)) (node (lf 132507192058063) (lf 7010429357724455305228) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 95118293049477) (lf 136353804279894) (lf 1071964470836527172) (lf 95118293049477)) (node (lf 130303739125925) (lf 7822338321638029361206) (lf 130303739125925) (lf 130303739125925)) (node (lf 5839167571) (lf 1103483074916057126) (lf 5839167571) (lf 5839167571)) (node (lf 3178761) (lf 8781559983183671934988) (lf 3178761) (lf 3178761))) (node (node (lf 810733704834072708) (lf 981883680853491736) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 93696104730989123407757334) (lf 8486484168583169130568) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 136354006221012) (lf 6272523563778688778248) (lf 136354006221012) (lf 136354006221012)) (node (lf 3211583) (lf 8191075027137100775446) (lf 3211583) (lf 3211583))) (node (node (lf 1279038238836817932) (lf 1144013271868014620) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 5033730115) (lf 16107913306) (lf 5033730115) (lf 5033730115)) (node (lf 1603336999258325028) (lf 8191093033839028895752) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3260783) (lf 738678306798600224) (lf 3260783) (lf 3260783)))) (node (node (node (lf 10000375941) (lf 12214255627) (lf 909818389160575014) (lf 10000375941)) (node (lf 3825606695) (lf 17047060524) (lf 3825606695) (lf 3825606695)) (node (lf 8634058123378647646346) (lf 1130514567077117972) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 974899) (lf 693631313126834188) (lf 974899) (lf 974899))) (node (node (lf 1695879) (lf 15435874315) (lf 1695879) (lf 1695879)) (node (lf 4228243499) (lf 16107618358) (lf 4228243499) (lf 4228243499)) (node (lf 48933972254741) (lf 1130514568553513002) (lf 48933972254741) (lf 48933972254741)) (node (lf 3178773) (lf 7231817312605183361044) (lf 3178773) (lf 3178773))) (node (node (lf 963870385950048390) (lf 981894675969933336) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 3825655861) (lf 139654621364296) (lf 3825655861) (lf 3825655861)) (node (lf 122610245066907) (lf 7231790284410349322248) (lf 122610245066907) (lf 122610245066907)) (node (lf 3424585) (lf 7010591492808599076886) (lf 3424585) (lf 3424585))) (node (node (lf 2214846487) (lf 109961632350236) (lf 2214846487) (lf 2214846487)) (node (lf 97926090784102505085681668) (lf 16108044394) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 108203214782563847118798886) (lf 7231889363602151653384) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 9059893259) (lf 7969849211738563002400) (lf 9059893259) (lf 9059893259)))) (node (node (node (lf 4899020805) (lf 139650460082234) (lf 7453313364872084783152) (lf 4899020805)) (node (lf 10920940896786848202788) (lf 112162266251316) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 13758931085) (lf 1130496975293464602) (lf 13758931085) (lf 13758931085)) (node (lf 2007269) (lf 6493992581253686394892) (lf 2007269) (lf 2007269))) (node (node (lf 11879587985) (lf 139653278687332) (lf 11879587985) (lf 11879587985)) (node (lf 3959873587) (lf 116560715481146) (lf 3959873587) (lf 3959873587)) (node (lf 9003002018649834406036) (lf 1103500668310323256) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3375389) (lf 6493992585651732906004) (lf 3375389) (lf 3375389))) (node (node (lf 48929945329673) (lf 136353803845656) (lf 48929945329673) (lf 48929945329673)) (node (lf 34638576050203) (lf 1117021364139409484) (lf 34638576050203) (lf 34638576050203)) (node (lf 52232909938767) (lf 7969669054559328321544) (lf 52232909938767) (lf 52232909938767)) (node (lf 3539285) (lf 720660607472500762) (lf 3539285) (lf 3539285))) (node (node (lf 1319056) (lf 1117010365801742364) (lf 1319056) (lf 1319056)) (node (lf 7822338331541218279556) (lf 1130484879457419272) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1630361895557480490) (lf 7231979435594699227144) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 1105944) (lf 8781397866791225835556) (lf 1105944) (lf 1105944))))) (node (node (node (node (lf 1204357) (lf 1026906486276390940) (lf 1071946878650482724) (lf 1204357)) (node (lf 99517413499043) (lf 98967589650476) (lf 99517413499043) (lf 99517413499043)) (node (lf 57730333745221) (lf 137997836943368) (lf 57730333745221) (lf 57730333745221)) (node (lf 15906676909) (lf 8191327221019652587528) (lf 15906676909) (lf 15906676909))) (node (node (lf 24740957921293) (lf 136353670062164) (lf 999900279326097464) (lf 24740957921293)) (node (lf 26941055131685) (lf 8634103146174271488052) (lf 26941055131685) (lf 26941055131685)) (node (lf 16174932169) (lf 1130496975964553252) (lf 16174932169) (lf 16174932169)) (node (lf 140204511707358) (lf 792710507210866700) (lf 140204511707358) (lf 140204511707358))) (node (node (lf 46732801155093) (lf 1026906483658555416) (lf 46732801155093) (lf 46732801155093)) (node (lf 101716973625493) (lf 1117021362931449914) (lf 101716973625493) (lf 101716973625493)) (node (lf 1777753) (lf 1130534361910591562) (lf 1777753) (lf 1777753)) (node (lf 3424565) (lf 81370840350740) (lf 3424565) (lf 3424565))) (node (node (lf 837755303000948874) (lf 8412490002516081475612) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 17047216314) (lf 126458199326806) (lf 17047216314) (lf 17047216314)) (node (lf 15369789603) (lf 7453205256490795139080) (lf 15369789603) (lf 15369789603)) (node (lf 3457381) (lf 792718203792261146) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1409359877) (lf 12080701492) (lf 7453313359374526644262) (lf 1409359877)) (node (lf 30239724199971) (lf 8043744281021662281772) (lf 30239724199971) (lf 30239724199971)) (node (lf 99740291179273090748661770) (lf 134699570495500) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 140203773485263) (lf 7969660049559096819724) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 6346382602072256233604) (lf 14630871130) (lf 118754235842630) (lf 6346382602072256233604)) (node (lf 130304007577741) (lf 116560447045686) (lf 130304007577741) (lf 130304007577741)) (node (lf 6107586579) (lf 137999849930790) (lf 6107586579) (lf 6107586579)) (node (lf 3326217) (lf 6124994653782087483412) (lf 3326217) (lf 3326217))) (node (node (lf 7822230220957683957892) (lf 1053941275965161496) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 105015777091751) (lf 126457259802696) (lf 105015777091751) (lf 105015777091751)) (node (lf 1794139) (lf 7453115184498247565320) (lf 1794139) (lf 1794139)) (node (lf 3522881) (lf 6789140491931134230550) (lf 3522881) (lf 3522881))) (node (node (lf 86322065875085) (lf 100066027552796) (lf 86322065875085) (lf 86322065875085)) (node (lf 14161584323) (lf 8634112174264247173210) (lf 14161584323) (lf 14161584323)) (node (lf 130307497435301) (lf 6494001586253917896712) (lf 130307497435301) (lf 130307497435301)) (node (lf 3359091) (lf 747685503771656224) (lf 3359091) (lf 3359091)))) (node (node (node (lf 13221666949) (lf 136351656796214) (lf 972868785957175334) (lf 13221666949)) (node (lf 7046897703) (lf 1117021361991925804) (lf 7046897703) (lf 7046897703)) (node (lf 182524098199620) (lf 1130496975025029142) (lf 182524098199620) (lf 182524098199620)) (node (lf 1666396739890462770) (lf 8781343810401557757964) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 2214731789) (lf 1966215) (lf 2214731789) (lf 2214731789)) (node (lf 7449600047) (lf 1117019163639726134) (lf 7449600047) (lf 7449600047)) (node (lf 1531272257522401300) (lf 1130534359763107882) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3211543) (lf 693635713455046676) (lf 3211543) (lf 3211543))) (node (node (lf 31337759301653) (lf 963882476215304216) (lf 31337759301653) (lf 31337759301653)) (node (lf 3825655833) (lf 117661435084876) (lf 3825655833) (lf 3825655833)) (node (lf 9224371956933029675162) (lf 8191020976244990836744) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3293515) (lf 8191210135125922136086) (lf 3293515) (lf 3293515))) (node (node (lf 4228112411) (lf 1117002669220233244) (lf 4228112411) (lf 4228112411)) (node (lf 125907840311491) (lf 2081008) (lf 125907840311491) (lf 125907840311491)) (node (lf 15503999142) (lf 765686710423339016) (lf 15503999142) (lf 15503999142)) (node (lf 98965375057944) (lf 909815090625691680) (lf 98965375057944) (lf 98965375057944)))) (node (node (node (lf 79174032212100) (lf 13422878792) (lf 855780693203468336) (lf 79174032212100)) (node (lf 58827831877675) (lf 116560312827956) (lf 58827831877675) (lf 58827831877675)) (node (lf 8707854107422429315212) (lf 137999044624410) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7986798647) (lf 8781388846397831544844) (lf 7986798647) (lf 7986798647))) (node (node (lf 1543675923) (lf 136354878021734) (lf 1543675923) (lf 1543675923)) (node (lf 12148170899) (lf 1144031965579231290) (lf 12148170899) (lf 12148170899)) (node (lf 1761367) (lf 138001460543550) (lf 1761367) (lf 1761367)) (node (lf 3522845) (lf 6272640663966070390804) (lf 3522845) (lf 3522845))) (node (node (lf 48932092846089) (lf 139652607197208) (lf 48932092846089) (lf 48932092846089)) (node (lf 105015911276715) (lf 119860995244116) (lf 105015911276715) (lf 105015911276715)) (node (lf 122610245099727) (lf 5903651732698609958920) (lf 122610245099727) (lf 122610245099727)) (node (lf 3490135) (lf 6789140494130157486106) (lf 3490135) (lf 3490135))) (node (node (lf 2886000675) (lf 126454307012636) (lf 2886000675) (lf 2886000675)) (node (lf 8412670172896167501956) (lf 1130491476527284232) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 131407411962027) (lf 8191210127429340741640) (lf 131407411962027) (lf 131407411962027)) (node (lf 126452897726488) (lf 6789194542823244169252) (lf 126452897726488) (lf 126452897726488))))) (node (node (node (node (lf 1204359) (lf 131951864545291) (lf 8191120071929467584550) (lf 1204359)) (node (lf 125906229502117) (lf 8412535047308448284716) (lf 125906229502117) (lf 125906229502117)) (node (lf 12101532535098123534344) (lf 1130488178260787212) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 61030076833839) (lf 5534689831825006821388) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 42334217805837) (lf 14362001419) (lf 882809987549134910) (lf 42334217805837)) (node (lf 11068262641749675245580) (lf 1144042960293019700) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 16174882961) (lf 137999715713060) (lf 16174882961) (lf 16174882961)) (node (lf 3195139) (lf 7453340366678639755276) (lf 3195139) (lf 3195139))) (node (node (lf 83418980840616371656237074) (lf 139648445939736) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 1098977826827436180) (lf 112163608428616) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 48933972287513) (lf 134706147213416) (lf 48933972287513) (lf 48933972287513)) (node (lf 3359031) (lf 5903651740395191353366) (lf 3359031) (lf 3359031))) (node (node (lf 981886983751221386) (lf 7379508363183486566428) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 4228325409) (lf 17047404630) (lf 4228325409) (lf 4228325409)) (node (lf 15772442819) (lf 6125057697579801018376) (lf 15772442819) (lf 15772442819)) (node (lf 3457383) (lf 882790194058133530) (lf 3457383) (lf 3457383)))) (node (node (node (lf 2483134469) (lf 131953476067380) (lf 8781478932684030279718) (lf 2483134469)) (node (lf 126455045701766) (lf 119858310889516) (lf 126455045701766) (lf 126455045701766)) (node (lf 120410282221763) (lf 1130491477332590612) (lf 120410282221763) (lf 120410282221763)) (node (lf 1144046262788374734) (lf 5682272791614206427148) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 7527046286980775231620) (lf 131956025802763) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1062946280693907596) (lf 117659958689846) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14295916691) (lf 137999850209318) (lf 14295916691) (lf 14295916691)) (node (lf 3260685) (lf 675621312663830548) (lf 3260685) (lf 3260685))) (node (node (lf 47832447000599) (lf 12214255640) (lf 47832447000599) (lf 47832447000599)) (node (lf 105015642841239) (lf 17047289928) (lf 105015642841239) (lf 105015642841239)) (node (lf 1558297154224209946) (lf 5534689829625983565832) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3342661) (lf 6789149499130388987926) (lf 3342661) (lf 3342661))) (node (node (lf 121506840682637) (lf 8043618171436002656284) (lf 121506840682637) (lf 121506840682637)) (node (lf 1017928978064244931) (lf 128658162139236) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 9003074083391570215076) (lf 747672309632122888) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3506547) (lf 7010555469509138186272) (lf 3506547) (lf 3506547)))) (node (node (node (lf 73735) (lf 981886982677020730) (lf 792726999885283370) (lf 73735)) (node (lf 7046832165) (lf 8633895980591412068404) (lf 7046832165) (lf 7046832165)) (node (lf 13758980293) (lf 134700241305622) (lf 13758980293) (lf 13758980293)) (node (lf 2056419) (lf 7010483400919983849484) (lf 2056419) (lf 2056419))) (node (node (lf 3288604689) (lf 2031627) (lf 3288604689) (lf 3288604689)) (node (lf 11879678096) (lf 136355549462582) (lf 11879678096) (lf 11879678096)) (node (lf 121510330785989) (lf 138000521019440) (lf 121510330785989) (lf 121510330785989)) (node (lf 3408153) (lf 6493974571253223391252) (lf 3408153) (lf 3408153))) (node (node (lf 48930482233367) (lf 14227767320) (lf 48930482233367) (lf 48930482233367)) (node (lf 136901614297269) (lf 126457528238156) (lf 136901614297269) (lf 136901614297269)) (node (lf 14832853205) (lf 6124994647185017716744) (lf 14832853205) (lf 14832853205)) (node (lf 3457357) (lf 82470351978518) (lf 3457357) (lf 3457357))) (node (node (lf 6375858207) (lf 1144026466007744540) (lf 6375858207) (lf 6375858207)) (node (lf 125908377215173) (lf 1117021365750022244) (lf 125908377215173) (lf 125908377215173)) (node (lf 7047274597) (lf 792708305905909768) (lf 7047274597) (lf 7047274597)) (node (lf 102263909990424) (lf 999887085186564128) (lf 102263909990424) (lf 102263909990424)))) (node (node (node (lf 109960827576454) (lf 131954818244680) (lf 999895881279586352) (lf 109960827576454)) (node (lf 90068884478223274941366282) (lf 1117009267900710964) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7449731147) (lf 1130534358689366042) (lf 7449731147) (lf 7449731147)) (node (lf 136905573990584) (lf 747674508655378444) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 10403094675) (lf 131957099675659) (lf 10403094675) (lf 10403094675)) (node (lf 12550824099) (lf 1144034164602519610) (lf 12550824099) (lf 12550824099)) (node (lf 52232641372183) (lf 138001460822078) (lf 52232641372183) (lf 52232641372183)) (node (lf 3309863) (lf 747678908983590932) (lf 3309863) (lf 3309863))) (node (node (lf 1269787) (lf 1966104) (lf 1269787) (lf 1269787)) (node (lf 1126004372998078634) (lf 16107864148) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 122610177982670) (lf 6493947543058389352456) (lf 122610177982670) (lf 122610177982670)) (node (lf 3440987) (lf 7010510430214329516058) (lf 3440987) (lf 3440987))) (node (node (lf 15235063971) (lf 17046929436) (lf 15235063971) (lf 15235063971)) (node (lf 98530627489893313900199942) (lf 1130500272620437512) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9224444023324234498218) (lf 7969876220142187741192) (lf 9224444023324234498218) (lf 9224444023324234498218)) (node (lf 16644104216) (lf 7969786163542802956324) (lf 16644104216) (lf 16644104216)))))) (node (node (node (node (node (lf 286731) (lf 900805696709787676) (lf 828752498369429540) (lf 286731)) (node (lf 15235113123) (lf 8634112140179386712092) (lf 15235113123) (lf 15235113123)) (node (lf 1646665) (lf 1130511267736879112) (lf 1646665) (lf 1646665)) (node (lf 15906726117) (lf 972852292208869384) (lf 15906726117) (lf 15906726117))) (node (node (lf 352267) (lf 131955086163979) (lf 882806689014251576) (lf 352267)) (node (lf 129205167022243) (lf 1117012566435643444) (lf 129205167022243) (lf 129205167022243)) (node (lf 1827023) (lf 1130507970812559392) (lf 1827023) (lf 1827023)) (node (lf 2056429) (lf 6789167508031340363788) (lf 2056429) (lf 2056429))) (node (node (lf 14161207443) (lf 17047683211) (lf 14161207443) (lf 14161207443)) (node (lf 1387139475112869908) (lf 16644522042) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 122610110881943) (lf 138002265882694) (lf 122610110881943) (lf 122610110881943)) (node (lf 3309867) (lf 828743699994705940) (lf 3309867) (lf 3309867))) (node (node (lf 85232590831888008332066826) (lf 136355146186776) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1564735) (lf 1117019165652992084) (lf 1564735) (lf 1564735)) (node (lf 1859683) (lf 693629116385280008) (lf 1859683) (lf 1859683)) (node (lf 3244383) (lf 6494019610548032061466) (lf 3244383) (lf 3244383)))) (node (node (node (lf 1597579) (lf 1026915279751708683) (lf 7969786164642314584102) (lf 1597579)) (node (lf 1026915284114751620) (lf 109962706092076) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14564270217) (lf 1130494775330652172) (lf 14564270217) (lf 14564270217)) (node (lf 140203907735787) (lf 6272559594774731063308) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 95118293082253) (lf 1035945568885194763) (lf 107759119417412) (lf 95118293082253)) (node (lf 97318390292621) (lf 1116994974383554614) (lf 97318390292621) (lf 97318390292621)) (node (lf 131955221397648) (lf 1130534359360454692) (lf 131955221397648) (lf 131955221397648)) (node (lf 3514795) (lf 7969903243938975268876) (lf 3514795) (lf 3514795))) (node (node (lf 117108525670533) (lf 1026915279751708696) (lf 117108525670533) (lf 117108525670533)) (node (lf 93696104730989123407855654) (lf 1117009269242888264) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 136903762026697) (lf 5903588682303826657288) (lf 136903762026697) (lf 136903762026697)) (node (lf 3473723) (lf 6493974572352735019030) (lf 3473723) (lf 3473723))) (node (node (lf 18143888187405) (lf 8486313007608072929308) (lf 18143888187405) (lf 18143888187405)) (node (lf 1441185969377509408) (lf 125358956118106) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 1603338648727339076) (lf 738665110377365512) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3457387) (lf 6493992592248802672672) (lf 3457387) (lf 3457387)))) (node (node (node (lf 10000343173) (lf 954863185621057590) (lf 855775195645329446) (lf 10000343173)) (node (lf 3825524773) (lf 128654404042796) (lf 3825524773) (lf 3825524773)) (node (lf 8043708269824413548682) (lf 1130500273425743892) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16175194289) (lf 6789095450437302304780) (lf 16175194289) (lf 16175194289))) (node (node (lf 1187975) (lf 15301640203) (lf 1187975) (lf 1187975)) (node (lf 4228259887) (lf 125356540198966) (lf 4228259887) (lf 4228259887)) (node (lf 14698569875) (lf 1130507971483648042) (lf 14698569875) (lf 14698569875)) (node (lf 3260687) (lf 6272586620770541846548) (lf 3260687) (lf 3260687))) (node (node (lf 118209782145171) (lf 136351924568088) (lf 118209782145171) (lf 118209782145171)) (node (lf 855785096552431766) (lf 1080992566852010056) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 121510733439179) (lf 6493920521460625080328) (lf 121510733439179) (lf 121510733439179)) (node (lf 3293511) (lf 747680008495218710) (lf 3293511) (lf 3293511))) (node (node (lf 990878240020267148) (lf 7822320292945868685340) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 55531042054213) (lf 16108011622) (lf 55531042054213) (lf 55531042054213)) (node (lf 57731273252903) (lf 8781397851398063046664) (lf 57731273252903) (lf 57731273252903)) (node (lf 3219847) (lf 7453313356075991760928) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1237127) (lf 131953878056971) (lf 93465468256298) (lf 1237127)) (node (lf 7046897713) (lf 109963242962996) (lf 7046897713) (lf 7046897713)) (node (lf 112713566560397) (lf 1130491477735243802) (lf 112713566560397) (lf 112713566560397)) (node (lf 1728691) (lf 720652913172807692) (lf 1728691) (lf 1728691))) (node (node (lf 10805715081) (lf 131956696973323) (lf 10805715081) (lf 10805715081)) (node (lf 1466419) (lf 8043699252721969889338) (lf 1466419) (lf 1466419)) (node (lf 119311307415701) (lf 138000521297968) (lf 119311307415701) (lf 119311307415701)) (node (lf 3244315) (lf 7453205263087864905748) (lf 3244315) (lf 3244315))) (node (node (lf 31338296188949) (lf 981902372551442456) (lf 31338296188949) (lf 31338296188949)) (node (lf 16644513974) (lf 8486529206778466173004) (lf 16644513974) (lf 16644513974)) (node (lf 14832738461) (lf 7231799291609604079624) (lf 14832738461) (lf 14832738461)) (node (lf 3424597) (lf 6789122479731647971354) (lf 3424597) (lf 3424597))) (node (node (lf 10805805200) (lf 8634031075386093895708) (lf 10805805200) (lf 10805805200)) (node (lf 125907840311429) (lf 136355549855846) (lf 125907840311429) (lf 125907840311429)) (node (lf 1630363545429098570) (lf 828737102924939272) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 117656804573208) (lf 7453232293481722200100) (lf 117656804573208) (lf 117656804573208))))) (node (node (node (node (lf 77978150488493595035746308) (lf 10469212171) (lf 90166933372964) (lf 77978150488493595035746308)) (node (lf 6778363941) (lf 139654621003804) (lf 6778363941) (lf 6778363941)) (node (lf 57730333745223) (lf 1130522262853320712) (lf 57730333745223) (lf 57730333745223)) (node (lf 16175177933) (lf 7969903241739952013320) (lf 16175177933) (lf 16175177933))) (node (node (lf 1400971) (lf 14228217940) (lf 7969903268128231079992) (lf 1400971)) (node (lf 8633913990596238000266) (lf 16107601972) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 16040845519) (lf 1130534359092019232) (lf 16040845519) (lf 16040845519)) (node (lf 1941725) (lf 765688909446594572) (lf 1941725) (lf 1941725))) (node (node (lf 1220629) (lf 918820090991050776) (lf 1220629) (lf 1220629)) (node (lf 101716973740197) (lf 8634112156672061128762) (lf 101716973740197) (lf 101716973740197)) (node (lf 118761685926038) (lf 138004682096710) (lf 118761685926038) (lf 118761685926038)) (node (lf 3522861) (lf 855765300040679444) (lf 3522861) (lf 3522861))) (node (node (lf 120407060603027) (lf 7527046286976412385308) (lf 120407060603027) (lf 120407060603027)) (node (lf 140200551866551) (lf 8634058128869695373398) (lf 140200551866551) (lf 140200551866551)) (node (lf 15504023779) (lf 6789122469836043321352) (lf 15504023779) (lf 15504023779)) (node (lf 3375461) (lf 7453250302382673575962) (lf 3375461) (lf 3375461)))) (node (node (node (lf 7158066364012550996100) (lf 136350984929287) (lf 7010591501604692099110) (lf 7158066364012550996100)) (node (lf 1368103) (lf 116559775957036) (lf 1368103) (lf 1368103)) (node (lf 50032947060803) (lf 134699570216972) (lf 50032947060803) (lf 50032947060803)) (node (lf 140203907735759) (lf 7231790286609372577804) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 112710479093893) (lf 139652338728971) (lf 111057654333510) (lf 112710479093893)) (node (lf 130303739125901) (lf 112162400469046) (lf 130303739125901) (lf 130303739125901)) (node (lf 6107603027) (lf 1130504672680280102) (lf 6107603027) (lf 6107603027)) (node (lf 3211529) (lf 1071933684510949388) (lf 3211529) (lf 3211529))) (node (node (lf 954848892909928580) (lf 12080021528) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 105015777091763) (lf 1080983770758856776) (lf 105015777091763) (lf 105015777091763)) (node (lf 1117012018962530504) (lf 6493884492663606050824) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3277119) (lf 720658410730946582) (lf 3277119) (lf 3277119))) (node (node (lf 88521223397525) (lf 7379517370382741323804) (lf 88521223397525) (lf 88521223397525)) (node (lf 5570601027) (lf 16644784218) (lf 5570601027) (lf 5570601027)) (node (lf 1603338648727093284) (lf 738665112659066888) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3285391) (lf 6494001599448057430048) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11074117765) (lf 1026920779927552054) (lf 91266445000742) (lf 11074117765)) (node (lf 3288653833) (lf 8486529189186280128556) (lf 3288653833) (lf 3288653833)) (node (lf 8634058124478159274122) (lf 1130534358286712852) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 811091) (lf 7453178237092054122508) (lf 811091) (lf 811091))) (node (node (lf 113259362467974) (lf 15436177510) (lf 113259362467974) (lf 113259362467974)) (node (lf 7449468971) (lf 16644489270) (lf 7449468971) (lf 7449468971)) (node (lf 1531272257522516036) (lf 1130525563669954602) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3195157) (lf 693635711173345300) (lf 3195157) (lf 3195157))) (node (node (lf 117659959222406) (lf 13422362648) (lf 117659959222406) (lf 117659959222406)) (node (lf 3825655861) (lf 116561923440716) (lf 3825655861) (lf 3825655861)) (node (lf 122610245001371) (lf 666607516339306504) (lf 122610245001371) (lf 122610245001371)) (node (lf 3162443) (lf 7969822184643240591382) (lf 3162443) (lf 3162443))) (node (node (lf 4228128799) (lf 8486403079600620503068) (lf 4228128799) (lf 4228128799)) (node (lf 117111478853827) (lf 16644915306) (lf 117111478853827) (lf 117111478853827)) (node (lf 131407143526567) (lf 765686708141637640) (lf 131407143526567) (lf 131407143526567)) (node (lf 85770966892555) (lf 855771897110446112) (lf 85770966892555) (lf 85770966892555)))) (node (node (node (lf 1677860873) (lf 139650460115002) (lf 7969822198936891752496) (lf 1677860873)) (node (lf 10920940896786177097736) (lf 8633995059783214399540) (lf 10920940896786177097736) (lf 10920940896786177097736)) (node (lf 14832738445) (lf 1130500273828397082) (lf 14832738445) (lf 14832738445)) (node (lf 2007253) (lf 738667309400621068) (lf 2007253) (lf 2007253))) (node (node (lf 1319057) (lf 1053968765970890854) (lf 1319057) (lf 1319057)) (node (lf 12282405043) (lf 1117009268303364154) (lf 12282405043) (lf 12282405043)) (node (lf 9002984002601856041108) (lf 134702523285560) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3440925) (lf 6789140490831622602772) (lf 3440925) (lf 3440925))) (node (node (lf 48932092846101) (lf 14630469656) (lf 48932092846101) (lf 48932092846101)) (node (lf 1414164371814629418) (lf 136355549642828) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 12913148743045081579550) (lf 8191029983444245594120) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3359063) (lf 7453205266386399789082) (lf 3359063) (lf 3359063))) (node (node (lf 1335331) (lf 1117012564825030684) (lf 1335331) (lf 1335331)) (node (lf 8412634141899923931268) (lf 1103464381204840456) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 131407546245323) (lf 855758700689211400) (lf 131407546245323) (lf 131407546245323)) (node (lf 196619) (lf 6494019616045590200356) (lf 196619) (lf 196619))))) (node (node (node (node (lf 1335429) (lf 1035913685262712860) (lf 6789167522324991524902) (lf 1335429)) (node (lf 125905692565667) (lf 8633886968994110799916) (lf 125905692565667) (lf 125905692565667)) (node (lf 48933166948361) (lf 1130534357481406472) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906480301) (lf 972852293282758664) (lf 15906480301) (lf 15906480301))) (node (node (lf 42333143965709) (lf 981902375571374166) (lf 1071957873766760504) (lf 42333143965709)) (node (lf 26941055131661) (lf 1117018063993864244) (lf 26941055131661) (lf 26941055131661)) (node (lf 16174915785) (lf 1103483074781839396) (lf 16174915785) (lf 16174915785)) (node (lf 140204511707326) (lf 7453313345080875483148) (lf 140204511707326) (lf 140204511707326))) (node (node (lf 46732801187861) (lf 1035913683047514136) (lf 46732801187861) (lf 46732801187861)) (node (lf 1098979476296319140) (lf 1144042960695672890) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 48934106603593) (lf 134705073422430) (lf 48934106603593) (lf 48934106603593)) (node (lf 3473717) (lf 909808495569223700) (lf 3473717) (lf 3473717))) (node (node (lf 981870491076804746) (lf 8633850931400998748188) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 17047216310) (lf 128657222615126) (lf 17047216310) (lf 17047216310)) (node (lf 15772475619) (lf 7969714090555602108424) (lf 15772475619) (lf 15772475619)) (node (lf 3506533) (lf 7453313352777456877594) (lf 3506533) (lf 3506533)))) (node (node (node (lf 2483101701) (lf 12080021515) (lf 7969822193439333613606) (lf 2483101701)) (node (lf 88859811120685952352403462) (lf 117659287601196) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 99740291233317385788735498) (lf 137998105378828) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 140203773452495) (lf 8191020978444014092300) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 7526974222789667537028) (lf 1035947770123173978) (lf 130849266532422) (lf 7526974222789667537028)) (node (lf 130303739076749) (lf 8412670160794827784246) (lf 130303739076749) (lf 130303739076749)) (node (lf 14430150867) (lf 1130514568285077542) (lf 14430150867) (lf 14430150867)) (node (lf 3178765) (lf 6493929535256949604372) (lf 3178765) (lf 3178765))) (node (node (lf 954862087519248516) (lf 136351521865752) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 105015777091735) (lf 128656283091016) (lf 105015777091735) (lf 105015777091735)) (node (lf 52232909840411) (lf 7969624018563054534664) (lf 52232909840411) (lf 52232909840411)) (node (lf 3547567) (lf 7010501420816051503126) (lf 3547567) (lf 3547567))) (node (node (lf 121506572230805) (lf 8633895967397272535068) (lf 121506572230805) (lf 121506572230805)) (node (lf 15235326147) (lf 1144040763819868250) (lf 15235326147) (lf 15235326147)) (node (lf 1099008066820260036) (lf 6789149491433807593480) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3391859) (lf 8191102054232423186464) (lf 3391859) (lf 3391859)))) (node (node (node (lf 13221798021) (lf 900822189384204346) (lf 999890383721447462) (lf 13221798021)) (node (lf 7046750217) (lf 1144042959756148780) (lf 7046750217) (lf 7046750217)) (node (lf 182524098199564) (lf 1130500273559961622) (lf 182524098199564) (lf 182524098199564)) (node (lf 2007267) (lf 6125039685380314759180) (lf 2007267) (lf 2007267))) (node (node (lf 3288473613) (lf 1966091) (lf 3288473613) (lf 3288473613)) (node (lf 1450033) (lf 1144040761403949110) (lf 1450033) (lf 1450033)) (node (lf 121510599237843) (lf 1103483075587145776) (lf 121510599237843) (lf 121510599237843)) (node (lf 3227927) (lf 6051252713483388846100) (lf 3227927) (lf 3227927))) (node (node (lf 48929945346069) (lf 13690830872) (lf 48929945346069) (lf 48929945346069)) (node (lf 466997) (lf 1117010369022967884) (lf 466997) (lf 466997)) (node (lf 9224371956933029609626) (lf 666607518621007880) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3342667) (lf 882787995034877974) (lf 3342667) (lf 3342667))) (node (node (lf 6375596059) (lf 112160655638556) (lf 6375596059) (lf 6375596059)) (node (lf 125908377182403) (lf 2081016) (lf 125908377182403) (lf 125908377182403)) (node (lf 15973802150) (lf 6789194527430081380360) (lf 15973802150) (lf 15973802150)) (node (lf 100064618266648) (lf 87967910117408) (lf 100064618266648) (lf 100064618266648)))) (node (node (node (lf 900799099506311300) (lf 13422362635) (lf 7453367408067613327408) (lf 900799099506311300)) (node (lf 58827831894059) (lf 8412670159695316156468) (lf 58827831894059) (lf 58827831894059)) (node (lf 1695823) (lf 1130514567479771162) (lf 1695823) (lf 1695823)) (node (lf 7986667575) (lf 6272640659568023879692) (lf 7986667575) (lf 7986667575))) (node (node (lf 1812111379) (lf 139653412872294) (lf 1812111379) (lf 1812111379)) (node (lf 12550856883) (lf 119859250413626) (lf 12550856883) (lf 12550856883)) (node (lf 52232775721031) (lf 1130514569895690302) (lf 52232775721031) (lf 52232775721031)) (node (lf 3244321) (lf 6494001592850987663380) (lf 3244321) (lf 3244321))) (node (node (lf 84628054252200188107210772) (lf 15301640216) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 105015911276699) (lf 125358553464916) (lf 105015911276699) (lf 105015911276699)) (node (lf 140202699612375) (lf 6051225685288554807304) (lf 140202699612375) (lf 140202699612375)) (node (lf 3178841) (lf 7453223280784909303834) (lf 3178841) (lf 3178841))) (node (node (lf 11208532131) (lf 128653330300956) (lf 11208532131) (lf 11208532131)) (node (lf 47834058006599) (lf 1130493675550572552) (lf 47834058006599) (lf 47834058006599)) (node (lf 131407411765419) (lf 855758702970912776) (lf 131407411765419) (lf 131407411765419)) (node (lf 126453166161944) (lf 7010555471708161441828) (lf 126453166161944) (lf 126453166161944))))) (node (node (node (node (lf 1335431) (lf 136349911965724) (lf 6789194543922755797030) (lf 1335431)) (node (lf 125905692565637) (lf 1144014372453400620) (lf 125905692565637) (lf 125905692565637)) (node (lf 12101532535098123517960) (lf 1103469879031496716) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 13503516619794991923246) (lf 5682263784414951669772) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 80999653353768227677749252) (lf 14362435670) (lf 972881979022819390) (lf 80999653353768227677749252)) (node (lf 1351106279510458404) (lf 136355549446196) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 131955221430472) (lf 1130514568150859812) (lf 131955221430472) (lf 131955221430472)) (node (lf 3227907) (lf 882782497476739084) (lf 3227907) (lf 3227907))) (node (node (lf 99516339626131) (lf 810742494416699416) (lf 99516339626131) (lf 99516339626131)) (node (lf 1098979476296204436) (lf 1080976074177347656) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 12691760790363645214744) (lf 138004682096744) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3408183) (lf 6125012669280108625942) (lf 3408183) (lf 3408183))) (node (node (lf 1286173) (lf 7822230220953321111580) (lf 1286173) (lf 1286173)) (node (lf 4228259873) (lf 1117018066275565654) (lf 4228259873) (lf 4228259873)) (node (lf 15772442787) (lf 6272631650169745866760) (lf 15772442787) (lf 15772442787)) (node (lf 3539303) (lf 909811792090808346) (lf 3539303) (lf 3539303)))) (node (node (node (lf 4630618117) (lf 136351522578484) (lf 855775193363628070) (lf 4630618117)) (node (lf 1035927981061849222) (lf 8486484153190006341676) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 129206375243971) (lf 1103472078591655956) (lf 129206375243971) (lf 129206375243971)) (node (lf 1144046262788341966) (lf 6272568601973985820684) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 385041) (lf 136354072715354) (lf 385041) (lf 385041)) (node (lf 1062944631225090188) (lf 1117010367546572854) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14698602707) (lf 1103512761730449446) (lf 14698602707) (lf 14698602707)) (node (lf 3293453) (lf 7969669061156398088212) (lf 3293453) (lf 3293453))) (node (node (lf 84022336846697872777953286) (lf 1035927976698888216) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 105015642742935) (lf 1080989268317077576) (lf 105015642742935) (lf 105015642742935)) (node (lf 1558295504352788506) (lf 5682263782215928414216) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3162439) (lf 7010510428015306260502) (lf 3162439) (lf 3162439))) (node (node (lf 121506572181645) (lf 102265050841116) (lf 121506572181645) (lf 121506572181645)) (node (lf 1613893) (lf 16107995236) (lf 1613893) (lf 1613893)) (node (lf 1099008066820014244) (lf 7453232278088559411208) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3539315) (lf 792721502327144480) (lf 3539315) (lf 3539315)))) (node (node (node (lf 188423) (lf 12483354682) (lf 7453313361573549899818) (lf 188423)) (node (lf 3825508361) (lf 102266661453876) (lf 3825508361) (lf 3825508361)) (node (lf 14832738507) (lf 137998776188950) (lf 14832738507) (lf 14832738507)) (node (lf 2056403) (lf 7231844329804901122060) (lf 2056403) (lf 2056403))) (node (node (lf 9731940489) (lf 2031755) (lf 9731940489) (lf 9731940489)) (node (lf 16107577516) (lf 139654621216822) (lf 16107577516) (lf 16107577516)) (node (lf 121510330785941) (lf 1130514568956166192) (lf 121510330785941) (lf 121510330785941)) (node (lf 3490073) (lf 6789122476433113088020) (lf 3490073) (lf 3490073))) (node (node (lf 31337759301641) (lf 1026937269984591896) (lf 31337759301641) (lf 31337759301641)) (node (lf 12416630964) (lf 128656551526476) (lf 12416630964) (lf 12416630964)) (node (lf 14832853197) (lf 6272568599774962565128) (lf 14832853197) (lf 14832853197)) (node (lf 3490125) (lf 999881587628425238) (lf 3490125) (lf 3490125))) (node (node (lf 1318945) (lf 8043735265026314502172) (lf 1318945) (lf 1318945)) (node (lf 117111478853765) (lf 1144042963514245220) (lf 117111478853765) (lf 117111478853765)) (node (lf 7047274569) (lf 7453277314084833198088) (lf 7047274569) (lf 7047274569)) (node (lf 112159246352408) (lf 1071944679627227168) (lf 112159246352408) (lf 112159246352408)))) (node (node (node (lf 109960827576452) (lf 13691314252) (lf 855785088968278072) (lf 109960827576452)) (node (lf 90068884532267569981440010) (lf 117659824472116) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 6375989319) (lf 1103472079396962336) (lf 6375989319) (lf 6375989319)) (node (lf 2089211) (lf 7453232280287582666764) (lf 2089211) (lf 2089211))) (node (node (lf 12013707411) (lf 131957099946090) (lf 12013707411) (lf 12013707411)) (node (lf 12550824083) (lf 125356808634426) (lf 12550824083) (lf 12550824083)) (node (lf 103367511432038939215151126) (lf 1130534361105285182) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3408169) (lf 765693307493105684) (lf 3408169) (lf 3408169))) (node (node (lf 50029725442067) (lf 2031640) (lf 50029725442067) (lf 50029725442067)) (node (lf 1126004372998078618) (lf 16644735060) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 139652943790294) (lf 7010456377123196321800) (lf 139652943790294) (lf 139652943790294)) (node (lf 3473755) (lf 747682205236772890) (lf 3473755) (lf 3473755))) (node (node (lf 11476983971) (lf 8634103132980131954716) (lf 11476983971) (lf 11476983971)) (node (lf 98531217785703672605851654) (lf 1103483072902791176) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9224444023324234301610) (lf 8191237149027105013768) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 774704907143184412) (lf 792723701350400036) (lf 774704907143184412) (lf 774704907143184412)))))))
set_option maxRecDepth 524288 in
private def p36325 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x48c636080c2a45f456467b522da43e0b1c663522ba4560b4c16a8cb0a45733041688cfea4531a0c33f8ccd0a6e2eda397c72f01851f26340867f0c8219742ea47b78f921edc32a4ac58d0619fc3428ac507122bf2879c05321e5489e23684a0a44b33548fe8ca6a447021c0418089185248868ac8ccca43f0b341618cd8a43b00cc01a8c27239e310290dc05d00721064039521985aa335290bc5c104794536241914ca42b17543204ac58d0619fc562472f8d8e1ebc397521399b20c8c62b5169801e030c8b4869c8e0f1e2c38351fd83f247f2908c0670a0e052a907c1f905791d263988748a41b022c3408685054e0a328d2d1a50185482e02782ab241307e411152078d86030a8b5c36d018645ac0c2520599860db466c5203811e45da900c0e305b947fe1e890d2a3fb1a04342808f054a0a3a8fdc1f722f147e607d814980ce05228fbc05d01a6027c03991f58d621aea8f9c0f9027d47c61b6827aa307021c13d462d8c5a460a8f7d14101fa07228f6c029228147ae31685d08e4b1f2439251e980ca011c8e151e780ca011c8a151e1a3c231ba86fc06521bd1afe383878b0d7d46ae07182b105b9258e04580e3056246aa49ac0ed03d9246648c893514f6044c4d449199232044408a89e69233258c08b8918a3cb005402291e38392066a8f0c26918f5477e323863ca3bb097463d477b8f921dea8edc67f0d022f428ecc6c901853166638822d18b11d963e48764a3af0bac18351d585d60dc286fc0e923192b6e86f83890cfe1a0456d51d385d60c128e8c08d0d021a1414651cf811a1a0c34280fd036a066a8e6cc6d0bca31da8e5c0492389436686c8bf2a3931a0c33f90d6a31f1224067517b80be333c665918f03b645ea8d1c47f1969324e12d8c9298cf037c8d14c3d81fa450261dcc3d1876306c0d08c1c9877069c0d18c3a987b30f463381a51841471e0c08c94a38b01948e1c0eb00e9453e033914ea36b0c541114c9585d646d2612cc95184a30a28e0c1f50b9208da8dfcc5518862fec8dec153027d46ee06d80d717d1325614d829719291ac63e086b0a373017c0619185028946de341867f09ea13f42c28cb8a36b0c1489583708e471f2c39151b381de07b25f1c5c317c5309614a8c24a36332dc2e48d06a35f1f1c35c51ad98d6172463a515f8caa457c3c751ab809e02d28d4c7c70e05469e0e581a3018602848d2c6c10f8a1ada8d1c08b008a02d28d0c689008a011c0e35159890a45628cfc47d0902341a352c74901861a9436546a18d42467636280c2a3371f043a146fd8dfa1e2c3a3515981161a0c3409158a3330ec427e8404a32f45048cac0290521464e8ba8c82845b023411651918dae04fa8c7c0f301f24504636516181ce45828c6c04700e9462e0489189890a033a8c3c7c10dad461636b87c10d89460e32e85d0a30319742e8823ca2ff02140438c6c8da71f14369517d808a01a403a517b89fa05128bcc069066a08ea374c7af0dd145de342868103fe0a428bac1b122c945ce3e386e4a2e30b048b6c08f22d945be160916d83f20a4239fc7c50e7d45ae37291698f8e1b0a8b3c48b0b0145963428683033302340cc516381be01d237dc6d90f5e1bea367c7c70d9d45860248074a2bf1f2c3da515d8d0a1a048adc08f05194566231844aa1eb024487a46a38d461bf28abc04500e91e8e3e487a2a29f0cdc0a4422d8d0a1a0c8a74225844a005c11651558d0a19fc19b8392a2a7109403d5151811a453e081819ca29b11fc687514b8d0a19fc1cc514980d207dc11d407b80ca01ea8a3c06903ee08f28a2c019005a088a03bc04b00ed450e0738074a2831a14341913f811a067289ec6850cfe0e5234bc62b0d2d1c8633783d90ac613aa354c6a90e4144ae89587228cfb19bc291867c840308041018668a27719ac2938678a27306040d447138f921c4a89ac671226944de07781eaa26b0bbc18c5133a1ee00ba898c2331f5d44be0278226a25b19ac25b8523025213b238ec7cb0e3944ae3e58710a25312bc26851278abe1a423dcc13d06511de63dc86548ddf1bbc3b3c7c30ecd1bb63bc87cb0dd9449633f86968cf719ac33d46df8e3205ec353c6a70dbd1aae35587790a711e0629d83710e531e043c68728a2471d8c890c7cb0ef1447e07682dca23b19ac33c476f8f961dba88dc68506fe0e0417e828aa233445433451178dde1c563e18714a22b00a401585a08953081c145449f893e032425451138a2e444625684cea21f005401583eca21b07ec0fc8382a2170e0c884c08f03f20a2a883c06501d201d2882c31301fe04b2881c0fb02594406096802904510e0e3428382a1ff1d1487ec7af0db143ee1788316a1f3032c066802ea1ef07ec0fe8668a1eb122c22750f3862a04b2878c48f019d43be08084c8a1db121c2be50eb81ce079a874c0e721cf019403a50e58a6a19fc86b90d8a1c703ec09750e18cd619f286fc67f0d021a1458b50dd80ca03a403c50db81da0b9286ccc0b0a6e304286ac0910766435286bc4870b0101de03280eb084601da86ac45d090a111a869c221043200ba868c6170cbe1964867c5670d2143362f8828ca19707fc14445eb886217aa3c8c7c90f214326218853ea18f042c0cb50c58cc608ec2ea50c3897612f401750c185da0e241b7424383fe090a85fc4b10a7142f6119835304d9) (ReplayFast.packedGroup 6 0xdc3418685240a216c0c580f3001a03e41fe925518ad49ce67184fd18ad49be9198cd8917349bc45c4d09a2ee3422937c4770d422c648cf48b9917244f465ed1c9118122e633f8685072a32f445c9203006e499e6658cf524671a0c33f868524c5477e2448d0e997b44f445c9203006e021402e9233163248fc06186c30f8e1d449338cbd010a017445c920324662c6491f91dea4d703c406752339172480c042805d2466122491f80c324d6121c67c526b8d861f1c3a884891172480c243862ca46722e49018489247e48ca933ccc70d921a844618cf6a467021402e91df81861b1c3d78789006e15c265ec6c30f8e1d4445c92030d0619fc2c0862d806e021468d8ccf0c5a3444461c3b1246523060ea81d719f122e633f8685072a00dc46080f1118611dc45c48c3918203c401b88c319f2121c45c48c3918203c401b81d7118622e658c8cf5116f1b2465886830cba17242ec88b71172033a58cc67f0d02477a461c8c11962021402e8485091233dc67a922b0d920ec42e480c30d8a1f043a183ff082633f2460c0370d0619fc58c80f11182230c0674c9d81e2493a4f8c1a313e12c662448c9d006e1a0c32e867f0bb22c646608cbd176d2c6601b86830cfe2c64932c5c9176d2c6601b86830cfe1a1458c926386da2bf292fc74124a31f1c3a8524f811e033a225c0910895490e16d80ce996b03b40f34c9d806e1a0c33f8685196a2bf41b68ccb23fa092464e52398b8e347a917c0c903d9489606191850281000e06186c10d8a1f143e086ad0e8601cc00183fca4431a0c34092178122113a8c4c069019d45de341867f08ee1602421c3231085346606482dc9a271a0c33f916699ff023c3408685052207e46494037a39200da619c4f523712c6666a808f22ee3304124922483df11e490a8ccc82ff0b1c1688caa806f499401b817f03de49ac316cb19010a07543164b1981a6490a316cd1b059e1a043418d090902024402e80c30d821f1435b86a119c64564242917b186507be01b817f199e02448bb8cb90d4207ba0bfd265006e346c32e86810d0a34440bf80db01a6338c619913d19f2483466785e506da34242e88d190b862c3a217ccb91a36197434086851a12176413fc5c9161d05fe01b8d1124d6499401b8d1b02fe480c9208cce82ff499401b8d1b08fa02140ea805d05aa030c36187c70e0632e40bf8ccf0bca0db40fa827e82ff00dc65c92651a3611f404281d500ba0b54061817f03df093c671417f811e1b0c3e3869d0d821f1435b8037010a01743408685241a0a341488c33052607bc019886d013e10bc0bf800e806f18b401b8b191a2600dc932862d16321b241678091229a075c042805d0d061a0406186c10f8a1adc67f913d19b24624917517b852e45ea8c4c297090a45ee91c886ca2ab03241724cbd8b8632f2689c0d3227a48ba67fc6a10c592c6633f868506da2c6424292628d431a043418091090a03c4928844e806f19fc34280370d42480c93346a18d4218b4341868101221a1468946c9a27a33fa350c0370c5a49948a681d7010a017466a8ca9198e0b4c36486a10dae19fc3428399064245ec1298c5522aa331201bc62d012249948a681d7010a017434186810d9200dc03492031996486406190d5090a332490b844e8d930244340868501a2034c9108291003e462201bd265070e48ac34086830c5a02448a681d7010a017434280c30d821f1435b80370d92344e148802d194f1214227486d8066028a364d265229a02140eb83872456017406186c10f8a1adc34086830c5a19742ec80910cfe1a146658ca90b922c4c0c09221090a00cc91c80a0806f024404286830d021a1466a828d05220a4c01681f9089a329c2288463006e028c61c462d8a6e49bc316924f199a19fc342836d10de21b406780f124bd18b693285371a2a49bc66682cf229a075c042805d01921b2406180db19be44f467b836d05ca341c33f86850c5a344c2e18b128d93499429b926f199a1b243c587b11a2a0b3c8a68d071a2a18842e18d12a4e3345432e867f0d0a49c2937c53724dd49c62ec91b1162549be3408685011e45dc1488cb703f2092464f526d812212343418681089e008433f925ba4b618f2932c48924ca19fc340863d0c8e338c1348d18a4d744f467c526981b6034c61552638d061a049315267872a331a932c5370d0619fc34084890c7a4984931c091089e008492d526189121a0433f863d0c8e337c1348d1299a709a466952598d021a140478291003e496292fccdf01de49761cf8c88a4b71a0c3408091249a112a92cc6870d021a14047828d0522033c0fc924aa4af0ff492ac4f50295494e00f801b0521494601080cea49f19fc342839519ed493624d80cea497039416052498d0a023c3408291005a1a0c246844ea42b122432e867f0d02023c8bb9214a48f19fc340863d0c8e3372922cd1b09fa31925c8c65f0a261a0c33f8c55199e13f45c85243a2b230ca917ccf9185a14dc9175221999e30a429b922095e313f457846cb8d96030a920c36d0cfe1a043428b16a47f486466382cf19fd48f6273852aa477139c299523988a2112a91bc153028148d68ed91cd18f948ce2f2843693e31a0c33f853713e148661669218a42f1b143e08743075200b402e840d242e0ffa58bc5e5162d46463e09190a33f467c68784791a29)) (q (ReplayFast.packedGroup 6 0x1a4901862d0db2036c8b3817e81b71a043418091006e1a1406d86c118e9036e340868301221a1437286c1006e0174341867f18de31448bf8c7d01b6120406186c50f821d0c242922107520ecc639840d07fa13d427e858518f11b9601b805d045a31bc8bf8c7d01b6120406186c50f821d0c242922100560ea41d98c73081a495a36cc0690cfe1a04246925a8daf113c13d86810d0602443428c530d8306740158ca684f71b9468388b904f6480c22791db114e1b948ed92030d82179466546c184d2347a13dc6e5186e08b413d81d918bd09ee22786e504f6310466e427b917248ac22786e5186e1b64360847b08fa09ea360d1d1052602243418685011a067407e80f322ca067c573822d00ba030c36086c50f8a1f0435b86d711ee093c90e809f184e0aac64948f780ba315c6238b9119551b6636c88f68dcb22e422791db0dca480c58c822d15ce30cc34192190cfe435c58c86830d0a02340ce80fd01e608b48cf91db00ba23e404480c30d8a1f0436b8bb7158a17949229237189d2b1602e8c43158a333a5dbcbb718c923e602e8ccd18c23134688808702a613f491248a799be330c2f28ce88dcb00dc372817f090e3072372c44f117248ac62986830d0a02340ce80fd01e600a41168ae70cfe1b942c088b92456113c629808d045a2b9c3418685033a00a407980fd0dca467c02e88a701861b143e086d711f222e4227922b18a608b43418685011a06740798ae7233e093c63148a78cbe144c32e85d9011234546308d11236213f44534c6399be484c62b9273011246e2372c6810d0a0a443724c53806e31ac01b824f18dd22e624486890d061a1445c808d22ca067400e80fd019e03bc07281c89883093c65b4c1d806e1a0c33f858102fd2b9e06c80db232649a247ccc53188246dc91b48b9889e00dc8f0462da43e48b4661444f806e476c34186810d0a1c0c2278c710d9202340ce802b0c5a1794350cca719ed18b6316844f8e062b9c227920311721a82227c44f15ce22e461b48f79982095c68f46d98d061a14046819d01fa03cc11691db00ba022423e85e51952310c62a8153064604fc36c87af0d8e030c06c80d3190245d4614444f95ce1a0c33f85810e0619742ec922b15ce00dc02e86830cfe1a040bf88f70122113c01583a9076645046398c7d235a103424083ff11f21d0c3e086c50186034c8ac8c1c91ef1c0c57388b90cba176401b867f18fa31ac58c80f10b92023c47b80ce91731a24341868511712c6601b923495cf2b9c066870324061a8434186850196067401491808d4300dc8ed8c7d0d424732573c037090e032c8ed86830d021a1457391df18ea06740148291199617943508d0695cf1a8401b817f0e0648ac06591db0d061984340868518c608b40ce8349005203cc07e82910dca03640698ae716321794644917518612b9e32e85d915f22b9a631c03723b631f463591cd23fa09246344c3984761b1419091908dcb11dc8ed805d0dca021c06186c50f821b5c61c85e5196e31845c88c4c987301746328c4f17223302372c4770196017403586e5195231540448323018646148df4c37806e31d2619c1d918ca31845dbc5e518a92e4619191bc9633323c8ba8c3895f333542e48ca895cf19fc6548c5506462b5a562c4fd246d25d61688ca8917302348b2819d003a03f406780e301da072242dc73f0d591c0e2448b188c5b00dc34186810d0a31c4663808d0c591b9601b86830d021a1463b8ccd0c5b46540ce417f83b20774631822d18f101be65886c90d06197434085d919ea17245da4037806e05fc341867f00de25d2216c6830cba19fc2e485d9176d07be8b9874082ff44f401b86830cfe1a140f7926302fe10b48a6917719f110b60f7817f0c5a01a4936842d19ea11e467b442d8d0219fc23b863d24da00dc341868506da498457c885d085a033c24d8ae68c5b1a0c33f90d70dca18b41278cb88dcb05fc316824f234518b645c8cdd02fe22e423c847f19be344c67141ef82fe07bc8a6827b0902342213dc6830cfe435c68d41ef82fe22e413d8ccb08fe07bc6898cce84f711dc92c417fa27a00dc42d920324ce18b413d8cbd010a01740bf88b910b6480c91680c30d861f1c3a886c10f8a1adc01b86830d021b9436488c319ee02448ac848522f630b2372c62d006e48ca316c17f10b6480c372862d19951b961328cc48c5b18b442d9203198e32f40bf88b9245a00dc5629203010a1a0c33f832106722e4462a858501f230ca316c85b2406331c13d8cbd010a01740bf88b9245a030c36387af0f121b0c3e38751006e121c2b8862c84f732f4042805d02fe22e442d9203245a030c36187c70e061b94669827b04d233f213dc069006e0214341868506da21740c5800b04f60a5c24480cf01ca09a461b4cd3a406334a57ec4510941216e0bf885b15fa0db466d4afd806e1a0c33f868515f9336e1278cb090b705fc42d8cff1951216e127817fa27a22e466e88b902fe00dc92a920324de330a0bfc8b919b20754244817f2406491c661885b0826339a0bfc8b919b20754042805d02fe030c36187c70dca337445c8cd903aa00dc04292151986481442d818b0312104420680f301ee067c6708cdb188e0154273812ea4ab19742ec86830cfe32ac9328ce890b7021402e88b9243e030c36287c10e861b0c3e386e504e6) (q (ReplayFast.packedGroup 6 0x1c0e30486908dcb1c5c371c7b30e151b6630986908daf03840f346798a4a19e2361c6c30346068471946c39cc6069477346b983aa018419191f28adb15b4397838c851b16042c184bf0ab108b6313869a833b1cc43ab40dda27a01ba061c7c50dc501d600e8029047501be03a806f011a00dc341868501ba067400e80152286302c601808922ca06bc0cf9175045a00dc341867f17fa2fc48dd8be917da0b1c02f81d900760a3404f86b90f8e1b0c061847b21ae3042146c03705260a5c8e88bfa81bb01bc01b828d00ea01bc06e86d8851b300c06ecc3d051a0194344916301b91b2607a8151027d1b1601583f28c5b023413d407580de02343418685033a00a403a80db8d021a14148407580de036c3418685011a067400a801d23b603b403a803718162fec2f28703182d10b607e802e851b011c04686890d061a148f240dd8392459206dc06f01b603a4032808d0d121a0c342807522ae005402391e281b7476c04680370d021a146058703182e17948cb8bfa80df036c037803717e6472c63791dd18d101be06d806f24061c0c91a40db851a01bc06d80dd19b200dc60180e72406331c67b80690d121a1c217807519320aec02380452342012c14a8c4b185a18b467940dd806e300c073920300d21a1c06e428d81b601bc034842d0d8a0db4146806f240600dc34186870d0a2ff436b82d90736288460082bb03ee1b2236bc03721c91b2601b8c0900d21a0c342865f04760ce48e48bf121b230442898af08d8b0a3403780692406036c01b8bfb01ce333466186890d0e10bc03a82bb008e01148d0804b188630a46128cc90c5b11d40d28453131d0a3606d806f240601a434380ed0e0618b436280dd81ba0a3488f46c5806e302c9208c168c5b036c076806f240601a401b8bfb22ae01bc06d803724062fec06e80ed0d0e0afc16e417f805a0fca06ec06922c1036e037920322fe036c0bf8cf7198e037436485e50d92197434386810c9633f42e88be319e9037666c8c8701ba072c01b8c03240618b433f86810dae33d403183b101861b143e08743091219042e08cfd07fe102c03b8cf282ff036c45c806f01b61b64372836d02fe01a48e148b783ee089a372d2030dc91d46064858082ff1a2434186870d021a1402380452342012c61d8475137a270421889ba81b71c0c06d806f00d219742e8823d004a09ea06dc06f240645fc03480370d061a0446080db180633dc6638c8719f203a423d85370e061b2491f85e5117633d446187510f8e1b0c06180d522ae30b206dc0db00de480c6668c89006e302c344867f0d0e22dc13f8c31038a0afc64f81a30532266a06dc06f0e0605fc07480690cba174406d823c916f03a48be428da2ae0afa037c28d18d601bc45b8c6e91f3122431e48b784a231ea146c28d00de22dc65848f780ca012403c48b799b2094467e48a781c207b2350c0e703d90a368d9806f117201bc45388b700de0a3422786a0916f22dc146c08f0d0e1a04342916f0519229e8e488a69173497466f48b7806e113c5fe46a1806e1a82363c6c70185229e03786d9089e1a2434382bd038a1b941b688a7116e14dc1cf8c8a916f1a0c3428a21073e0a5c61048a78d061a146418c2b19c6068c29b89bc8dcb330c1cf8c808db300dc5fe86a1873e2fd2227c04500ca458a217c04921d109fe024910682ff00dc34490d918222fd49198bfb241a07144f88be880df1a140378681011e0a4400f817f04f703c40c1c487019d05fe381868500de1a040478291030603a40bf41838cba176401b86830cfe2fe460b8c0921b249920bfc01f01b7005c03a40a3a34a028a037c65d0d021a1413d80db246a075467b8cb1198e1b242f285d919ea01bc2e48183161d036e13f8c7101b605fa13fc0db118109ee2178703246a00dc32e86810d0a176413d8c0319ee32c467a86c900ca03a42e485e50db201ba13dc7030cba176421792350cc209ec1a4868506da09fc65b8c611a2a46c41918aa284ff10bc38192350cc209ec1a4836d089e19742ec827f1982179456d427f8d021a141918c5f18ca2edc13f444f8cba17643408685154a2a8c2f28cc12472343a217c7030cc209ec1a48cc719523154191865d0cfe332c2ec8af915ad09ee13d8703246a10bc32e85d9089e03a403386810d0a1a8467b8cb119ea1b2445b85c90bca1b665878181140e468403a46a186da49c4341867f0b020db433f86810d0a2c5c68d8537246510be381827b090e10bc67b836d24e110be3508cf91a360db42f2842e8d4314dc919806f0bca1b22227c0370cba1a043428bf91806302c60b836d0bca176413f8c0884f709ec01b8bfb00ce10b68a191a121d509ee666870319aa11f46548061006e2fec0748c6d00ce09ec8bf8c81089e10b406180d522ae30a2216ccd508fa32a403086830cfe1b143e08743085a161466584f507622be4202442d99aa32a46678537085a332a227c65d1996121c57c8ccf0bb248a203fc04b00fd09ee13d82cd059632c213dc975198d036e24787c8806f44f401b86830d021a1406d8c71011a067401586a1006e036c62c8c710d061a14046819d01fa312c0a980f3003a00a42278ae70cfe022413d8cb1240618b436b86c103b6435c67c46c180ba1b0406146d788f233d2360c05d187109ee22780db049e336206dc44f006e1a0c33f827b0dae) (ReplayFast.packedGroup 6 0x4616081814ca3030de41c8517f86ba43828bec2b501c602e28bdc5890b5145de25f8554826f03f40ca4131826e0054098517587b213ca8b7c35d068545ae25c84eaa2c71814348516181ca12928acc5a722af1e343d24d138b2a085c2dc43f59a2611621f5c3eb00320fd28a6c0e50171450e1d983eca25b1c6c182512b8cca16f2882c55d097213b2880c19121f70bc41c150eb8eca1e442d3864f099d43a625c84f0a1cb087418e50dd87c613c286cc3dd219b12dc27750cb8cc616e42db8057076a0fb2863c4b709d93e6e177831a9eab1cf43844f2387c616f2790d12b23ad3b9e14283829a3f16442fd4d1b8abe11042a94d158ac23442689c73d0eb134460c885549a1f16540174d09824e13c2683c5950b2600ba67fc4b90aa533f6094831c99f3045c0d64cf78e1e0a8267ac2850bf933ce2c885b899d30a141be437385d60dca673c089010e338e2c585ec99c312bc29f4cdf802a088a66ec55f0ab1336e02880b6871b0db41c64cd9862a014c11441dd83ba074c66c41dd83ba3c840ed8f9a83bb07640ea81dd1e4533660eb81d51ea933568d7874099a703bc0c14ccf80be13f43df90ff0289332e01d805f01aa332c3648ccd8da61ada665c1a7013d3326338866d0451331e2cb85fa998b00e420683ff1987216c0394cc19d5a17247504cbd808a02da65cc647091218ea65bc103029115d62ba8cb1897e154a655c103032932a630b8474994f15345784c9f8a0a154a64cc1d9064604fa649c225044e0bcc18c4c2b8c0e30aa647c1950332042c2a94c8b884e01f2644c647094d309e323863f184e18f2385c59f0e15321e32382e4990716843344c818aca1a4263dc087059a45aa63ccbb707d931ce0998565038931c63bc877d0a7131be317869498d30bbc18b4c6580460522631c029025931868fa80a098bf18243004c598c6a1a5262bd14f002a439a62ac01321cd314e2c885b698a31814627c6270bfd31361ca8c4b072d1c1603380ce8d731c148c386b88c9319243484c4b85ee0e0a623c611057d310e097813701fe0c5a620c5970c011c8629084b70e4130f61d583fc987718a40674c398c1e1a4261bc0fb029930ce033918e985b2edc1f84c25891e3092615c5910c011b4636886ba984f165c2ea4c258d2618fa605cc0b023130862b184ec983b3a842e38eaa982f03940df846f016d305601683ee982343dc1134c0f8cd61a42605c6d30d99302627e8144980f1cac32a4c03899a046a600d10d04452ff6349858497f7158c3484bf98052088a5fbd0f704552fd634f871097e71a4c1cb40c381f2072c35d86b7230e030c09f818506422fc61b5839097db1aa432a4be981ca11b405c4be38c160af20dec1bd0d212ede1db83b50cd10ade15b869097231c7438848c3808e439a436c0ef09411f2e8d4872c8dfb1bf41ff46c180d21b02051c08301451f1e06a91a68f8b021c8f847c38112230a3e0c06323811efe23d91988f7b020c8fb47b380a64402364c1cd0d911ec6041886c8f5f00dc86c47a780a646d2039c05d00e50616042818484fb021c13e4187810a061a0c5c08503151006031840087ff018c1ff409f8106027a21ac08908690ff603183fc880b018c202440380c6100a0c4c085031108de0308236828b017c0a2414180be05020a1c05f028504fe02f813e8867022421940a18106028221bc089086d19e63358678845b19fc116479b80ce46323bcc7c30ef11e4e3e1879a8ee71f0c3b9474d8f861d323c6c7c30f25003e3e0800e8da31f04368474f8f8a48c239bc7c50e9d1cd639b87348e571cdc395471b8e6e1c6a387c7370e1d1c0639b87008deb1cdc37a46e18e6e1b823bac78d0ee91dae3c6876a8ebf1e343af46f38f1a1bca3d0c7b30f4d1e763d9879c8ebb1ecc3ae47958f661e5234fc7cb0d3d1cf63e587a08e631cc439e478b8f161ec23c4c7af0f111be63d786f88d3b1f1c34e473b8f8e1cea32ac7bf0ca91eee3de86548f6b1eec32a469f8f6a1952007c69f001d1a7634e800e9633159489646978cfe1a5a254c08f09512c5e0299104888f024422340bd811602f205cc08b017116e633685b8863719c418d431d8ce20c7211dc069047511260488448889b024422645fd8d0217f211fc069047d08f6034823c848301a41204291811e0a42144c08f05110a2e047828a961f023c865428f811e0a3a34dc67f0d350dfe342837e8d2b19fc34a46998cfe1a62276c66f09d9155634185548c031a0430045578d06155a2acc6830ab1154e341855295f3023c866414f80ce053a03ec06500f902de04580b6816b022c05a40bb811602ea0a6c0670299052e033814a8b6f19b42db45bf8cda16fa2ddc66d0b7516f633685bc89e719bc27944ef8cde13ba275c66f09d513c633784f08bff1a042ff46038d02180a2fdc6810bf501e60328078863319c418c431f8ce20c7a18bc671062d0e16342838487031a141c0437d8d0a0df2578c08d218d065e0468196832b02340ca419b811a066a2adc6830ab52b9e21580dc81b7023c06d4adb8ce243ea562c04921b9090e0348242954b00dc6084aa3806e303a510c037181527c601b8c08938300dc60349bd806e30024ddc03717f525d601b8bf8918300dc5fb48bb806e2fc245cc03717e51d5e01b8c028e8700dc60a46d783761b5a397cd51034a34d2385c59d005d)))) (q (q (ReplayFast.packedGroup 6 0x1fb40328aa50cd60334063801d002240a42f88f2d094e128442f812e8be33d140ac85f09e8b019c7af8f5b082621d2796c06700ca35bc7db8d989d831fb42d880cd018e149429385830cf63b040f68f2c9d8303342c1801d00223b04099835d1e893b0603380651d8235bc7dbc1511aa93b060338fb702ca3b027a2c0cd0b063d141cb884b20ae019c0328d6f064637d282bcf4500ce3edc12b8f5e9e5b019c0328d991f6e3cb2814c0c703d93ede063815903da17c27a2c0c700d2019c0328dc31e8a05640f68fb69bc709146f24c878e260c1a462c0690faf18ac2eb45b18b621f5a406c5c71a851f5e33f866b0fae1fb40f0880d019a031c25384a110bf183c86747db84a236823ebc0c703da1fb4034806510ea01c46c98d8b1b36171c2f088cb257a23122d8c67b0a4e19e442f835d0b62321c3eb45b1819a449434a83910b6215f23ebc35d25ae01943eb87db1c323794349839f1bed1f6e03487db0d2641f412790568fb7019c3ed824f1e9641d40ac92c68fb701a4815839f208d1f5e1ae92d7019a01a40338de304ae09a48148f3b0afa1a4c0ac85b120421f5c1c487da9bc701a403292db0d26370c1288de2a5b701a403292db1b6a0e7c6dc52db80ce019412582511b4235846ec83150646351c0a887d6a5af031c0f680cd00d201942f8857d0b620e448928c8725ae3f7496ccd8b04a2363296bc06900ca4b5a643c0c7190d4b5e9568d9a9fbb095c1348fae8b63031c0f6867f0cd6033400e801105e216c418e812f0ac206443488471038917c603480651f6e366412b8fdc8b6319fc33580cd018e01a42f886930bae16c434885450abe12941c1864b25ab0a9416e45b18022007c2d886690a9a0e0c15682270c0e442a2d8c0210022007c2d882270c1616822f8c67f0cd644941be837f0a8a15343488669055a17c4254485f8cf20d2c1af92c910bd4b4e2b08690a5a301a4032921c90bf222c42f889b106a1fb4967c11523ae1c643b5921ea59b3c0c6a382571ded4b2e78e91d6a59301a4033838f05ee0d22963c3230fad4b160388d8ea587185410e912b062d4b06034806705de0d1295fc6150b7d4af603492bb8b1e175295cc291256f0bdc1bf52b58ac20722959c3ab08120ff2958c133025a4abe2b284eaa523011494851538096454a956cfbf049e3ee2955c6332553165c2e852a78d261902952c3b3088d4a8e2a6913ea543080411d529f816a433c05c529d8a6e062a94dc1d301f2051294cc4c1252f0eec3345295859608da949c1b5026d15d62af84390ae94a4606f8078a51f19a4946c48d0be60eec224528b8f421dfa944c73d0e21257e0a58348922b4a244af8915022a278a4afc111022e257a944c931134a044c53b528780d208f401280ce9243248404e890a96cf162c2c68b66a50b1bb40d552838c561a52940c4b70cd149fe023807a86130f1c26a87690eda1e5438d85ad0ca20c2293ec3c724f7162c2d35279897e144a93bc68f038a070c02680b8a4eb163c2db52738ebe1e5a8a1c5b90b6e015c8a151598b1645642f3527185ea048c18e526f87a20f8401746c5802a1b12620c091011e3102936cdb724d340c4933c40d206549962c585a9225b44b43cc52638116023c930c615043a0afa92ec113243d496e1c39124a4b316dc2df8587041617a47aa829ea4af15840e252558a4a4382923c091011a15842ab5245804a08ea627c605189d49061e5923f8f7648e63b584cea46f183434852358c02180c302863ea46718943254ec99dbe3b240d18e2aa3cb479438c4e5d8cde1a4271ecec71cba0db471e52318f2a1c5a916c2e902220c1a915c2e9060d31560628c549c7b022c0468e3d1cb948a61078edb8b1616a2763c08f1d8e48a40d181a51db548a6763808b011e389c0d08e58a44b024433f8eb1873201ba419c6150451202e2c582750bd12006291911c8fcb0244046855d1d611f56400880b0faa045c3f2480b8226044441948018fa6200408a880a8f7319dc3dc521f895a1464268521d9db2350412b8eeaa433008c009812ea42b162c13a9213886217b2906c3071e3b1c6c3b64c738116008c009808d18e60702758c4b90ab138f690283231d623c740d38e3ca40b022c0468f631d8a069c72151fd99920afa8fbc611057947d63d08726a3e71e542d351f1841e45ea763c08b011e02347228f65034e3b1a8f0c0c505c13da6048808d1dc312fc2bb855a989f02440478c4e9cbb022c0468e499c92478477081a51cb91c96392871e9c9339247b451e58ed613428f1c091011a12fc2ac4ecb860e2e441944e499d96069c72451e18342068c7164e65834a39928efc1ff0479477602880b8840b08141038668a3b719a41038382a3a311e41d8840524be10da8e6c0f1094911f623e83b10b9210128e4c5c90805470e22492170abe45da8e0c26904ca40ea8dfc33d029146f61bc8194a3770a948dbc1f9051146d60159193218604ba132c2651bca094c815426584ce09341328dc48a23019c28851b1897e34428d6c58b0b59469e02b8c2c9987493c067808d0705193666183fc865b180c3048446864b0c94326832ca34714dc21951a180a604ca8cfc1d301f20612601c041180511c623880b90c2212928ccc109227d465e02f9224a32b015c017518383e60a648c151938b3219a28c8c0ab0579463624085c307fd) (ReplayFast.packedGroup 6 0x8d41188d97039a003c1fb84790fce050470788cb0daa0f043f191af1bfa0f0c02087df1eda118c69b400f846a019421a810f0462365c0348dc10186101c06680c700b6385c2058dfd07821f3c7078d3707622bf4007423180ca031c20380cd094208c45528c0d15461a42404c667069108d621a806502a240a46cb400f8076020c07a81cd1eda035435d86b7230e003c3a78235027d1f3e06680c7244d1af627e87e689f3076c27e814087830084008845d21aa44141f640c3a052030a118c0c70ace07aa061c4f9018601a47da82571fad046e8d7809e8187030c0e684f900ce01a47a082571eb9030e27c843502ca036401a8407019a031c00e84a1154a114435e90a7023642d42b185670abe11a40cb8e610f9e20240618419078208c435d8f6d1d4508c601a806700b63d748c380f50d9208c400740c380ce3a7c7ab8f9d1eda03d406186bb2132461c64c411b821e101c033866d0d1a4c2462e8d01185e072407a81a702360f1c40950a7819a031c2038aa5094211b423790b51a02106468546bd819a031c20384a109f210d403486bd1cfa11b48248419209d1af606680c7094211440b280d9006a069c7b686bd0df31be40f14f6d834e03540504f0388a6028227cc4f9086922962db865f8cc613c227cc06500ce35a48148d9308fb05443f64435880e0334063806525e613e421a847d09422a94781865f1a9e01944f88f6c8cbf101c55280cd018e129c250806900ce019432f90a71a9a36ec6b38e0109fa171c1288ddb0c8e4b8c2eb92eb114a148c97650a7880e197c78180cd018e1284552806508163db46ab48978ac612dc27847af80d2175232fc56b019a019c0328021003a197c34188bb2442450428984fd0f5e225a781c065003a0044338866f02662faa760cd67081635c223ec4071e063b0420c847d09f23c5406680c7094200dc9818f6d9c324b8a781c40715493b0621a847d00d2412412b90a68947183493a447d88fa104c206843500ce128c0ac8f58894740a47e9447d886a1034209847d00d2412c12790790c8e175c98690ac88fb03340638407094d10d697a8ec109f2101c010801d002210d4273930507e204cc18a85b90cba4c1a21ac06509464bcc033843509fa34f42098ec2886b4bcc25184071eda104c7b6845108fe0334063806900ce3bf4761845d08da129c0ed8f171c720ec421a847d1e0510d6069808900d23bf402d801f0e82466c92891af233a10d43d882cb0bc60a4c1458efe9edb0194228847f00d2019c02d801d1a7a350c234845d08da35441d88d570b8e1efc3a09251086614d429b8d3f032e40a40e44f1384ea4302788c0671d7b198c28944a389f2101c979856b00ca27c406680c709424c1c22e8f112612128c23484d90aa611b40338ebd00ca353c4f892c720524bc40ac8ee49e2301944f880cd018e12849838d4f08da019c75e84a3261214ac81492791dca4b1c0ac92f09d833b040328f6d1bcd3c1e3b6871b06193b062038f0700ca13e47888d4900ca26f47604f11a5b6101c7888f0780ca13e42738f071a913c4603289bd25ed3b060108011260e0fb227cc4f925e615ac2888407019a031c250846925ce3b040328d531e26103478852e789f21a243478407019a031c97384a0a16b01944f886908be3103c20a8df889f3019498884f91a9e4bbc6a944f9a62213e420984111e3113e6979856b0a22019c75e8f1309f217c2852d0b5214a106c85350b5882e42d2988d303262142ae2068413082242aa988d301080e4c3e5528690a5af48c42d744a3819a031c23592d709454c362e487f4a5f3382c2048e009c0f4be4703530b8c624492984c021002219bc33683f0a60f139c971930589ce4bf2981c01d002219c43378132a6030334032802124422b9e5738a20a5ff064495b52fd804200441f8861307d94bde010801125ed4bee3368613219d4be66fe840b1c2d4bde1f883ed0c264b8a85ac41921694bd620380cd018e1282978cecf1dca07049788e30a5e716c446d4f039e36191c1278f02a5e3068c3e852ef881e355a479c5c711e54bb630d80690b86175c47952eb9c36102c70152e98b1e16e2973c56325c54b96331850e9bc7378c6e252e3803a0044099812f25c319c486747c7810a1f1a96fc7130619497e1d88479019a170446285830b0213d429a925f08094b762b190c69e0f3c1c96dc4131e153db6034903304ae422a08dc1a70235398696d8f6d034a398296dc1a70342393286ec4b70ac6437296bc0210022183c30683eea4bf497c21952c7803a433c0cb4d758422474a693c6d11a8234840d18d3e8da31b4469381a51ae91b460d381a11a49046e05086d102354b063078605089141f603885df07f6382a82bc71506093ede30685b6827716242d34139827604e48b44f5f99aa02827adc6150d213d1608a84d49e5b0d749604cc5875633126f0c24504923782760c7ed1136146c43a48cb80ce12dc287485f909608cc46545f182c21f9a2d8d11d0b623b0442f85f082b7056c69e4eb382a2358a37dc6fb02e205640b28eb88df71bec76f815f1d651bee0a9816b1e51051611b86fb0289205e867881690bf03342c0866b0d06033406384a1154a449a2f8c7ed1d8217c442f4e1989ca1a422f8c065205217c47048e191e5a139c6ff840b10e92a9606680c7094e183c250485f9d82)) (q (ReplayFast.packedGroup 6 0x12048e447c5859a1f123e1c4790f851f0616787c08f7f018c3df47bd80661ef2413c5611f6920862ae8884903b00ec7b647b18ac246c23d5c60d19e51b2602f86c88f53034c3d84727810a022463b8c75010e31b49018c6b249231f432e888c8e130bc41be46f18c0e347a371c04d182d12a62fa84a8855b1a1491242a1910e393211ac2350c0a181c47388370f56020c04480870c1620ac1098881054108d641b80850112020c04382350e1222f43788e8b1c9e2074156882b0dc61c9c469886706f21a6448242ad8106021c0448e8b0f56185415688e71ce2339c3d4875f08b21694755481d917a1bc404180890c22183441b881d044a39c240ec60d0c22209a378c8bd106e08d43d584510d1e208472a882b0dc61bc439388d310ce224c40e8d111d5a39d6242844a9127021404181ad022e043c44984851cdf112c22484b91cd30ecc2784d11810a020c3fa828f091a0a2c8ad802d040e11340c888c6851f112c224802d077234441474e559caa22f40418087106e20843068225104e39aa72ac837104222f43fa860d0f561144041828b005a07e41038449091a209c7378e75111a39a245ec837046a3dc407287091f3a1eac228868f010a02248ee80bb0172013472a882b0dc61c9c3bf88d310ce3ed445e853f19c212ac27888929cab1eac30684510172013c04480871caa209c7f84fb58322155a7cec7ab0d1e1a2c34380890106021c30a8611056e0abc4738ff119ce1ea43af84590b4a41a27b8c83701ca1eac228882101723d7600c8f55890a1122756c68f11fb064446bc5550cce0e0a413c211041a209a410c7090f56022404186110c2a239c4108ce691a702140438372910f032443bc28b005a112211ac83710ee235c30688d3046a0894044808701063a2c3d584511fe2221c8be9069008a098c6e84887810e02247f880831d161eac43b845120b623f406f888691fb020c04380891d1602e4022888784b6374211ac8d310ee022404187f5110e0a2c0fc88fd01c63aac11a824b1ce123f604480831eba037c47e4887906e21dc3fa88d311ae18347aa8887044a3dc2443c08301121fd411a86451d563ab414585c5040e221a7b8c08301123d767388235048a3a4a7aac7ab1cab1144726c0b919ef005c14548fd811223f467b8da9049e3fea67bc2450492377a47ecfe7204a096c6df48d3906e1eac43b8451010a020c043848b0892112c01680190a9e0a2c8a68e44918f39547268e43111b1724443c5d911991b8e04180870dc6083415048778c22235a384c7ab0d1e0224041808711a6182c3038825118e084c15087090e1a44843af8459077e0f141e5888d110e13ac43b88dc910f021404484ab097214fc45948858322205a43bc8c710ee0f2c293888c904320843d448818e1a20863af84568f571eac3068613110d1eae3d588810c1e239a3d5c083010e3d74410860f0c1223f44158ce7042633dc3d548219eba020c043888710421814109888505423d546734f5d8c22185c4434f5985ee0d027abc115243d3d0629084ea9d8317748f8464d8f221bfa001c029002a08a2000c003000200243264e9f8cca1752732c5910c0e16e2196c32d0bf93946178837e88030eac2004e0f81ca02ea6fec48d0bee18ea6cac48f0d26160269bc1f5252932f625f85770a1532662bb917698bb014c09a4c5ba122425c2f29060985f0f2c8d6405b80b639947b84c0d82de34f25f7c58f0ba12bf607482e4954b0e0c152910a9547366c69d8d711996355a4cacb8707962daa479c10b2545232e21392909143037c65e489183f2089a40bc4b90aa9204e3348bb70ffb166c01747f583fe0a2a2a8c10b0aa244fa3f9c69507291f9e081914e8fc71f8c4c6821113291f8e106820f13491f3616e861105c91ebe07d833302911af60fb823e886b0a1415d415f9aa6057c75f40c38a322dfa007c00f0186101c35e840d082610d497a87af00ce019445d930e8f5f019c2348f588d7b101c06680c70942003c03380650186101c55286bd08d23b0235ec06500ce2fbc45d869088fb159c0e4443580ce4c2462d400fa05210d43d781530f9a030c209840d08fa003c07a810f080e033406380690d7a129c25084f5112e14cc2d88fd32096076c23f80d9049e465c83c82d30c8e42b23e8c56309e11ebe23e843501861ebc0a8806520521f9c2058d908f5f11f400780c3086a101c35e87d10a6616c43d7856b1e211f4608780c700ca007400884b709e215942b1855d03ce1f440cb80b70da11ebe20380650a461ebc3f18aa50fea16dc3f983c70bb6380235ec6bd0a611f7e25784ce88fb101c00780c3086a01a4032847d0fda054c3f387fd0fbe204c81488f31b15204e20380210022204c95e83ee9027101c0a987fd09b20334063806700ca1144409851320521174253925f1b29204e20381530ffa1f7c29847fda6024c24010801107e20fb497e92bd00d201943f387fd0b8e40a46c547fd9122044c40b47df880e148c2d884fd0fbe22842f087e780ca40a46cd47df819a031c1f184a08d7b1af42d8447d88fa10d23e7c5350af9144631285d687ef153c0cb43c1844616f211ac083011239fa118c4c90cd1016e0d381a11ca1003e21a800f02a6030c02d856b09fa14443f3405b801e10d40a985b10ff9003e21a800f02ae1fb2007c43501ea030c087840700ca) (q (ReplayFast.packedGroup 6 0x115c4d8ca931786045c526821306ae0c3438b8795235a0f1c4d849b3a41a3d5a4d8c4971679267e3b686e102f505de09e876d0dc205da4c7c29919c51d7e0f0892e8eb312fc2854457804210ac3af928324be2874977875908ae26444f389e51366278c4cf82130b1a29a222bc0210ebe4bbc3ac925f0856263c4d88a3116a22ae45c18213013a28a422b87169363497c2158b77136228bc109809d08ae1c5c55a8a2985d2286e1a6830488af1d7422b49d985d20d3410983049363162c5148a6f1559263e01092ef14ea1d66010875f143a497c9418759149e263c4ec8997140e26dc4ff83cb04261624174834d225a16b24c7c42b24be28744d8858b131e286c08a8909042630bc939878e936328744f9498f8b16263c4d88a6f842629a6174834d258e0c12527c9a3143b158447e8c6f051d1d663af80210eb22874215925f022e2ef45af83cb148e027422c875b15961c5460946f58796027437a4a1d80421d7c3ac8117143a286e92f842b149e0f2c67c87170ed2135426985150ca612b465e830706160d341098a1a949f162c342842b1456084c5b1866b090a112434a83b90776186c33485e705ce1e9438a830a943b10ac3af928324be00843ac811714d2287404e819f090a1124016802b003208ac05e8135041a388a50eca4f25b62872534cb67258e29a2502c7a1140928766098a1c94d3304c5584759a50610ac3ac8a6f142e2a5454c83cb013a162422c875b0f1a1d9c2d385db153629a488e86790a2a4444540475988562a242c58a6d0796285404e84590eb249ce39e92bc940b186c2f349dda4e649ea4d6c34b0cf521de02780bc8ebf1d7c5c0476181d20b723afc87711fa1d84505802125de008443b88fd0ec226b4215899b13ba281410983cb185e1d7c3cb48fd8ac223f23b0c76117a1305e1dc92968ec30084977876108562a4c5b2809d182e2f0a67cc75d08a91d860108a4c8deb045c22c875b0ec21d9c37a84d319f212ac0be8554982f084c1e58c16a5df3d541e0c02d00320f028c8c0f105b933de8c88cf705420644976c133038d4bae25584d090ef00842428876a32300a414543c187760ecc1e04547809e02da010c6850122274c2a39191181e15241c0838305ee0e5c63784490042490c06780e5057946465bf8bcf232210ac5eb925f152227ec973d28325c7045c5e48acf0b1a0d34963922aa5b71634963c7170f424af62f3861b0d294ab63cb87990e361dac94ed29d06154a8e15d82bd253f013c94a529d8ca6134a94ac0e5016d4a063b584d4982f30bc93984588a8f274c60b8b7f0a8e2e0260bc28113a6464494a854725022f4454989fd085609cc5e18ce30f4a1d9c38a8117223a19ec28a8c169c9b0bdc72652998776168294acbcf253a274c1409295232210ac1398bd71522497c4fd811717922b3c2c682e9069a4a642f6529d84e646442158bd724be2f3c548929d022e27ea94ecacf17820ba41a68ce325334a24183475f8ebe1152940d29525020a942dc83bb1ea94a5694a802b1ea94a562c785b90b6e087c1d990f908914a3e108917aa503192c24286408a8f1a143358699181e1a541ba8547251d497e1c78698a4a70f2c88851918ac231de0c88c7693a7274c92990b50122124c8c8525393a6157c3428c0f0872024446d9191a486464406746ed8dda3382913c6850d21489633f8668a43f121425351fd83c225da8f8c485242d39a6048802f025a39a2216c09109d613b41d9842ca39300ac90b51b180320ecc6674d098ac60f946844ccf89e203f409649d393a6333a7dac6910cd62f5a667cfb523622f546678bd2a36346c45eb868508be303a8e0c515223946c685a8c6f0d320dd48b8c49b1985450601580190265448e00c82288933126406750b5804242d2889c6630ba14346260802ea1830da464b50b5819a485a855c38f0d353ed62428fb4a14f1dac3cb50a58fe61a6a834c48d1f694096945853e9fe30eec7f3c3b30b6d3f76148820703f216e27dac291005a485a7cec3db24e93dc608181969edb03bc2534eab86ae3c1c2684e5581e20b92726c66b0d0a19a248ec117022a247268fc3b9005619ac342851325320bdc0a44ccf8cd61a54246921707720eec6674d17a1de19a2688c02f05fe33ee261866899cb162c672927c99e712bc6709123099d339e26181470a25333e342866906ea1a62376c6ed19f1274e4e980b3199e45c421c8ccf24a63272672d1570bd9333e2af819121a21552646c1f90b7931f61e3911298f7125c53349d393a6157c63bc5550cb21a0c3484c13869a48aa5f5c21f0b7928063bc87a493a728042af868306f21a44335869916fe19ac14083790326118c21c843d04e60244215845105262384067802f01a203c407780eb0932126c01882c10c7a082c0298c1317d6274c54f4c75822a045c4894c6d9e0e1352622c205052130d60ff829094030a44014819493a7045c6368a010b1617b43d2878d0b5a0f1c4e94beb97d609a46224c13991a33ec68b8c3519ca304c68e81d1058e017424180a2940319b45004c6d8cd62822635c66d0d21305e268834b0ca60c1a482c685253d239e03591c0917b075463d48938d1647f2073c0e700f922367ee92ac910b076c667438d859a0e32440c66506fd10d6305843490cf42ac85241d783ae4a7241bc66f250111c607284709057) (ReplayFast.packedGroup 6 0x175299cc60d265b4644325475d8eba4cb45e95337872e446a996c5610d0a48da95ec48b08911d763ae8a90a0af15ac95e475da25a1d745eb9325159e0ba452588db11be4a745e992ad266a05f482b932ca66b18349918a6f05fa0bfc93753258cda4c92999c58f0b754cc630692e8a65f18342df475da65e44b45b18b3b175e2f3c1e1875d26361f7a82bc77d041a415a3aecb6308621d72600c05718014cbe94e8b7e8ebb11543ae8768a65b2d8c98a8baf21922f3a995c1c3038e038405c5329895e4322993c017005a0fb2992cb831a3e2f4c1c782f70d0a497c892862f095215f42848668a6474c6488585b8a64319b42c78668a63f2d941e18b3ca63b16542c992ee8f6315dc3d8531b92fe147459d4f11831a064404685950b2643e478892eea63319942ca8b66a62f04cc4535315975e12bc5bf531389a62dfa988d2ad126d4c3e2458582a61b031406584a6a613023400d92f4a60f00a42649226a60b4b8c1be5301a6022dfa981c08d004a2d9a980cb3b0a2e2e6a1a3c14b068d4bf622589a589162692788c5811e21033606380cd09494bde07182e0a5eb0dfc1c0808f25c54bce046808f07014bc606281ed18e54bbe971802f031a2d9a976cead031a052c5c152e7819215f2971c2fd05fe00ba96dc08d0116071a963c1ed038925ae06482e092ab25ac2188954914f070c45381c6a3e347c423a52ad869a2b3a94ec6850aca48dc5e9912d2276127a94bc35f21c14a061de802e97070bdc1c78b83069149ce2be848f224942ae34282f721560e3c926c37d095219a291bc66d246d48e61d98448a44f19b434282fd0b2a19a2906c60d181d46c626c911c94df16dc53785bea2e312dc29184ea9f3b184c7ce512d8cda184c50350eba1ee088a85ac2f706fa0dfc3fa818d12bd3ab617b838f06fd39a61398d1f85ee0e3c1be4d0f8d0a00bc17e881299f31c4c3b84cf787661132646c4b719191dce3b9877c99c718449134ccf890a32f67f8844896a348c48bd48218d0a2d42010c021104239d485a866f0c1e158c5038485242e00b40158019077239a2410c021097215742aa882123623d540108821097215742aa843901221174667801124993236291850a98ef00ac00c812c97bf166c3344b838fea0df25b3c28b07052d4617b8836953b08e42ec4a958cca0df24e9c7150f1a0c2c4e985ac950308345264a0b966a4a0c59e4a01950246b24e9c3bf021e13c23f1c55d0972115e02b83c180a613c2010c7e316f6008422b860f13a60f044e987e314024a0c5c04a018856280430d8b790b1a179c3d2878d1361280634a8b8093a7274c22b49b196ee3b04517498f94160a2a423c2f707091f8e01088470fc628044e9898e8fc726c4423925f250600843428a950cd631bc90b844b07720eec30789d3140e19a41738a8d177a1f8c38b8bc5148e1e547604a9593622f3a52bca5724f529de1e3927d14af48e43cb4a018c1a0f024d8ca010c1a211c0108c6f13620f02500c84724be4a0c01086850856295c4e98a770cd631bc34a92170c360ee41dd866905ce347c5b38a010b16179c3d28715042229ee4d683048fc729ec3f18a9494f7045c1ab830694032b1c5dd8ba7172619dc2c684af140129de5488021108e295c92f9283216a10ac2428a7725c627ea53bc60f140e196c8b849d38c1e274a52bc8470042263e637844a88b31d743d08c2f131e11623a3c78b0e8d211e01088470c1e39d250bc11509a1282e2ca8c8c908f2f5c335884708ae27f4503c685219d27fe02b83f093cf05f413983829363274c22549a9879643aa423cbd1108e00844d483c1878247c24d4c4571362211e01089d31ce9115e73a802180421a2c347860f108e115c5c0428f8d1e3ab414789a5891a1a5222bc45700421a3c345860f108d24760a48512908f1a1434c8c6f0d2a112494683b90aaa0ddc33446f584e6338a22bc0210c1e18442158457108e282c307868f153a24744d286f516bd26963068bde923b184452b48478042184430784571526211c4d289a904260f2c61787970f321dac38d891d253926de90684d4935300843068bc2934b00843078b64932f045c95691ac90e34a043cb48478042184452644578d1e33dc756402188ae279c010899724be10e404888710122211c9264871869a125c24d8871019d00864cb89e708ae157c34a861b25060084342842b142229ec53c858d0bce1e943c689a518d629da2e5c3fb0bbe172a4d2d2831d8229e24cbc4570abe1a1463584570abe279c63b925f2506008450b89a51352265c4ff8a07136e084c2c48a290e2e1e542d485db092e27424d2c55f0d2a186c63b925f085626945c1858b0bce1e9438a8b5113252e0e63b8685181e280a5a8c213152b28a44da49a5a50610ac4d2898d16a2269a50bc9e708ae00842158a17152a157c3428c0f179d2a6633a82e917ea304a54ac55f24be1a1460792e6940328042f34a5d85d219d434f4a17a4be4a0c5b38a9914ba285c54a82250482083c2ee82331fd52d9e94186950c3610ac50a8a8915162d462c585e70f4a1e347604ab98b7e16e41f38d0e90e3003c43849e793ce2e0254dc2e906092a06918830c94df199488549e78d0a115c2af8c6b13cd29a65eb8a4f8a5644724f3c4570abe279c63b89fc93b32b3c4ec8a4a946304544864a1d81524bb24f3cbd10042))))) (q (q (q (ReplayFast.packedGroup 6 0x29ee17888d9179a2d84684897d17322df49c48bac943b470437a48d98cd61a142b3934517aa2f346008acd22ea2a3c52482131452447438b8795235a2364400852516fa0f1c59c48d98d0a159c9a29175151e292410988d90cd62f546008acd179a162c46a8b99270a29ec50e8b7c94f70ba42c584ad0cee195438d8a7aa2eb1a142b393450cd62f546008acd149225f49bb8b1922ea2e649b48b39027a0b7c16c85e11e954dde3428567268a34245d6897d179a2df425793770cf22ce4992c3c70a3a4c929bdc7990e0242f29bbc6850ace4d146848bd511aa4ddc9bd8a4ea67b083c26790a7235934264be8a4905e219ac5ea8c01159a064499b910b17324da416f813d041e0b647994a018cfa0d2c5004a1d8aca064425c8a1d0ab2342499e53518d561e3a765c387021e04f4765533986ba4d4267cc0cd15120d3417484ad0cee064499c88a712ee34540878519027a15ac1838cf909fd4c3e99b930e9e7319ac6008acb12f60bc406681910ac24cdc88588a723b62e5c9b48125098a04f41f98f38a63310c498c456f8d8e1e242b7538d97622d9437a8b8097eb2ec4526858b15a22e745fa8a92946f28f45158a37145d4e2e087817d114d28de51b89252713146437a538796b20f145955385959a2eb45478b9917eb084c17484b10cee2fd451453838bba17845058b351b2a175a9c0d2730d314dfe33b82e917e94df6057847ca6f7023424c53798aca04a445353778cd623441789370a66f19ac25f819123b60bdc3d8856123c64cda3bcc2e90cee1de29bac565096e148c276812126e705242875369a30a053401482ff16cd4d9e2b39344a6b30d7433d535182520c629a5c10f04160c728b8c053116d28062919171218e0efc0878a00a6930efc2d653458c1e303a98bc58b0bd14c3e987866709724c5a8edc68523b62d9a987c561032234549878558a62f15840c8910b262e2b6c1ae9340a6871c3c3cc533d887a4b8a99cc4b926794ca651492311db519363268270a64b178452b51758ace149c09491748b9b08cc2e65323a24a4c7e2478698943b159c98f868526062d9c1c18017003e00a410280cf0972287298fc5790872155a98bd31716cd4c7600b802902651dce3b984fe8933124424c531999c24a7694585e6a4f700b4264525589a6429c93d517b8bb645ea3a5c2131535107e3a5841ea3ff064445349e793ce22c2679c58b05e21594094831d114e082c0be85a911621e3a37ac43107961f7c679876902fa1e8437a83829e23159409484f3063a015c5db83ee94df0d7c92a48d18d0a2d9c1c1802911a10a861789303032215845b38383002e007c9b382a091a300b426482049163448439e934a90ff0f2c3ef90a70b5d1d761e58a56819b03345eb80cd225a4a743428bd117aa2e04906856117622d94218875d10fe05f498f91c119e521fe43f80cd17aa183498c8a6e90ff1d74066912d253a3c44527475d819a2f5443f875d26dd21fe34280cd17aa48342b0934326711d769ac91fe819b03343ae82f10d0a2f4c91b93230ac206dc992828f86ce0c62066c0cd253a2df4896866d1802222c9a8936e819b4da4066828f225a4a74178930326a64ca49a8932310fe22c4468817d26394ca61788bcd175a2d8459c83c3086244749a4851502fa33ca066c66d180219ec066835ea60f070c0e290b5809a04ca066d29d051e19e485a911d225a0bc4981935316ce05f4066935110fe22c498e88d0819b0bc45b3817d26a64c0c28a912d179a2eb45b08431260e33cc34783bf019a4d12983c4af179a0bc45b3817d26a6145489693290efa1d9c268810f229a46cc0e450b5805a4c1a147c66d18024a740c8856119324dcc147852b252d0a3e9b9912d0d0a19b42b08691051e15ac2d8929d267a42d29b9d12d0d0a19b42b08691051e300491b8acd032232641788e510706053c16f86930fea2fbc5cc8a4912fa2f1c09e82d904663cea9b8cc0126df0d7c33d536d822a26da9b5c5b700ae088a9b4c67b0cda30041af524d8d0a49329b3d14d19a6071228bc517165214644a748878192160a150c5610aae0a8444392c6851f15840c8828f0aad4d461789323031a4c0c34291ff26a14c76994877f0f4210c4306911d0a2a33cc1df85b70b0e4c742f393630b614c8e3069322a6cb147453353638c3615ac34a53618982434a9afc10702994cd62609224a3ff0bc49819353263a183499a8fb723fe16e29aec48b089547fe0c691fea6b7130433453558d9e1d0228bc5170a3a25a2788c2f126a64a749a4818d26063c449aa935b26b3007c7969358a6b70fb486985baa6ab13049aa535985164d5e1cb8708a6ab19b43428f110cd14d4e092822106394d46336920d0c1a06dc865831d0cd2164c8694a1b85d2083450d534f8ad616c299ec1910ac24cf29a6d32b00a2071a9a5c431219214f43279056a6934c645b3910b002e00b41f685baa68f49bc2db5345a63a16da9a1c58f05ee19ec2ea87f5066a0df299cc685241a159c94e93392686125432053438cf60bdc30690cb149e3934254837d1b2a0cdc2895341872e0dfa98bc01700524c5a99fc3e10b7526ce08a89b2a67b199c2638b67002e4c5a85ad2f103224c6494e866d0d0a19a491382ff24de229c8d085ba98030bdc1c78b831a3e497c89290b5095214249124a6f94de30042dc533b83ee) (ReplayFast.packedGroup 6 0x1dec38b887f0f2a2d8c3738363235a10c480183bf078208aa1d7c2a10efe0bc45488a4b05ee2b3c22c87b1173619dc1d746e7a6ba247234fc5e7251614f21d7c77f0cce1594173858b0426274c3d282f705e20bfc17e82a1019a0dac0c88559085605342f392ad0aca162c0cf83050e2e1c443ca869f1db646b41d783bf09e213ac093853106c608ac2038f751e6a467c373919b231a40023bfc2a1179e162c22c8a010efe159433782a11496084c5d78bd717a621fc5b184310ef612dc51b91db255a05f446c477b975e162c5cd877b096222c25acc6690ffb16643fe4b5597be00ba561c19106fd2a061e984f08eff0a84548877f17ad29ee02b83ef147b00b4113477f8542116409483190cde1dfc1b34a37a5921a1441b84b70aca19bc9818d1f17061dfc85582070a0e049c2758bb725dd236651b877d0f4a236251bc78d0e2a0c34182810f0ca24d24278477b97ae1dec5e94a1d827a3ca2502c35b262128060c8866f0972476a4f3c521218d236682b853c8eff15945c192ed096e431c28390aa88b30a8422c8bd68deb0f2c4388c2e88b3116429dc0cd05422f0222cc6f50f620a845bf8baf262a11641508bcf0b16237c46c8a91224a1a6430d856b223605f429d877d0efe1c543d089d91cd217a246cc6711ca205f45e9912510fe186c98c8b6288b30a845e7858b16fe1bd43d893151496237c46d838f159e1164548821313b20ba438b87110d3e1e5433a8c2f17a62f245b188d18c1e1cda22cc2a1179e162c5bf86f50f622ebc525867117a621fc5b18431079623440be8ce10efa1dfc3c6845891a30bc498a8bcf0706442c139831d0bda043c3d2876726251cde315928304f6192a35bc7370d6d23262bd86948deb0a8437a8bcf17a62dfc548858b11922e6c25688b091933ab40c8877a91632b3c9bf89d88ef70e3c92f91250c5e15f237ac2a10ce20bc43bd8bcf17a621fc5b18b7f175e2e6c37a851912fd1d963c887651db64d2c268487f8c1e281a3bdc2f1054206448858ead0ec30d9c56d47338cee2e7230ccf1d09a50ca6256858b247d0c1e8538c2e854319ac06686191786300415093750c3203345df82a10cf22ccc342936716b62ddc1e183eb177a4cdc5d3843117864bf4522897705b201c483b87611bf50a8630c80cd0d0a2efc9b38b5b0cd62f0c6008ac717260a842b28733151221fc5d39381070e12c417480cd069a19dc5de8977027a0ca438f87130ef60c1c9c590c890ff186433580cd17863004563873315120ba41a682a10aca2e4c33b88c90322446c4bb8ecb114d1cce30c80cd17862efc150913b16662e4c342936716b619ac6008ac7148a2ef49bc897726d2064409e82d900e22e9c97e84311e921d846b542a18c3203345c9866b178630045638b7705422a241a682e9136625da150c0cd0c322f0c1509381070e1a145df936716b62ef45d3843125fa2e4c5bb84ad0cd630045638a4505e223444bb9369238205f41aa813d05b222c47a487330ec60b7407483a709a205946b542a18c3203345c98b770cd62f0c6008ac70ac233e430c80cd0d0a2efc9b382a08c9b18ac2e84619819a23643268619266e21fc5e88bb1152619e410889e70aca28024f3cb6517aa2f445c083eb095e0f2c21891ad0f1e448429c856b00420f2c21882252015186632688d90cd6033434289e70aca1a4430c887f261e2f445b28bb10afe2a4c2188021227608945408a051679282e91891ac940b178480849e78c9a236443f930f17a22e045b28bb117ea0bdc50e487f8c9a19ac9b8477387963422326c8d905e21dcc99b8b190c9a2f444c08b81271a19e428e8b3c8c9b1dcc58c933711b219ac0668c010c9a291c5bd8b5f12f62eac33c820f166e14742f0887e8c9b0bc433c83eb0c9a28f45158a2f124a28dc513464da5fa279c3268ac293cf28144ae8957129e10c42f0927d19ca279c3c74a059416281251bc51d0de9282e218820f05b2282c59183cb185e402c3c7910b02fa22c2505c3c500e2402c83b827f1bf528165a78b1d095e4c92326c96f270e2cac1aa820f05b246b42f080710c991dce1788a3726f204a499c9185063a1dcc5238b9712f62b2c09e82d922762cdc2f08a7a8ee70bc451b8129063a082c46c80cd0d0a19ac2b286910c324de40c8817d0ee62d945ce8bb1149a15fc21884b10a7e1df43c691ad1d820f1489d8a0a8ee70bc451b812911b20334342866b0aca1a4430c831d26724de48c2819102fa4e0489d91491e2214545ac8cf316ba1dcc5aa8b29140a2e325aec2f1267204a418e914922764de40c88a3d16ba28aa679c2f1267204a418e914922764de40c88ac3155e2d769c18cf296b34de40c88957129e25bc502c5e119e51dce33b858b027a2d64258877316ba15ac86484310d2a28143bf4b5996560b649c18a7b80e23d2c13f8d70946f23643358a3717a2291c5bd8b5f172e25ec60091c1079612b456584cf06aa19dc09e820f0ed21d8c79c87950e3a4e042d683870ca20ca251bc2f111b245d451b8981173a2e0428c938c946f0bc446c9175146e29ec3358c0125fa23449b4817d26ee47045ac84af0dea255c5aa8aaf16bb19dc09e87730ad64a0c1208b5d0bba08cc7a347738ee614ea5accb8d16b212b41e5933ca6ef2d3c4ae8b7516e22ad421882d9027a46447a4517591b20a82684c3c71639)) (q (ReplayFast.packedGroup 6 0x59e176837082b7059c0ad4d3d9a7a4e7c6a3415b83be1bec0ad8eb2a7bf015c01783d727bd2d5e04380851c892ace4ac8b57027a2aca9fac02b07dd322e0758c8aa7e718542db53f183fe08ea9f7c10302954fb60239102a7d7011c09953e993fa07844c053e787664af230fc5c3080a1d1c30f48e18c0e23829f2c4830c454f8e2208cdc990f0454643522b822e48aa9f0c55d19314f7e02b822a97232e4451453dd8472088a9edc5990ba94f660949134a7af198c2aa855907764af29eac6830ac2303a4cfc99f09a94f4e2458446a71b19c49c6533985de4ce29e8d0c309d518a624286290bf511162228552a79f130c28753c3a1ea142a968c0571b2d45862319160a56715dc5d1406780ce4bd4081802ea49317242e2908aa3ff183c30b82dea05306d40cb4659a49217dc814906923fe19643468554a3ff19142fb848d20d20a440169127089140a672880209e63080411f4f2d88fe4aca75bc0eb00ca060a666c47907620ff2103d15b0512081c2fd4c0983b63022364c81d199a1b226a7c5f70c7934f60b281591d6d23862c885fc91b7189c32548d58c4e17f240bc55d102d226e2cb8cf4911715848ff48758bee112242fcce30199212e1ee8fb6906b12fc2bb85128fdb054c0a88d9a8b6319941a240c783c23c92007c0c700d2019c00e801111b616c49e1800f10ea19e444d884b1e5a20d489d87ed03da222c099811525a2235442f8eb491ab019427e81591a9d217e03380651a7a3b0a425c8d511b64f0c00788750cf2226c2d8856b109619ec9b790290fda04f4798885f25062382798c06900ce01946ae8f471e4a098c0b28f31062a3ad269ec2571a794f361768389064d4f2e31386f0a79319bc33484db06394f1e1428708a78b33d41428a9499eb182c67a53c386ae0d4c46d88351e5a212a9e0c3dd24e90e360ea838c9e57054479553838c0a4e0a5fac0b317e927662b089d8a77f19fc91b50698bee41a2791c6131e452d762b08b5c9a271854689516b8aba45aa9dec0fb029546d601691b48273017c09c4f2b839a3caa9ddc04922654ee602a910f025d1bbe0f086eea76f1e442d753b58c1a1cda9d9c11723ad44e689c911723ad4ec631780ce887310e42a946ef895e044c26886ef22714ebe0af8f091bd2054c7a753ad8bfa2c3c2ec52c7811a022c96353ab8116024423a4e0790ce381a9d4c14725c942ee0a3850ea167051c1a24e15a17642cc2098e14a74f415c67d53a5811a4c2604580c517253136046808f189a4c229d1c0df01714e862c983d70b6d4c6698c85bea73f05940a88d60a0030fa4800539d897212f489f4c6b8c1a159c635539b8392071407e91a0a7330154099539785f644fa9cac595266d4e4e017818d25e9415626083bca027404c70b824920a94e4653a87df15054e3e14882bea5df0884977537f8392071408f937ea71b0bbc8c9538b84ea0a7a9c4d0071d360a64830538780a6088a759c6fb1b1e3acc6a4528984ea4bb494485e8a70b0f5c25d84f0a70718942fe537f811a00ba9bcc08d011e0e0a963c0c5258d365e0488d96a6ef121c2c15375818a0b725aec18f16b94dc625f8668a6d73afc3485369851a155a9b0c5330a154d2e2c8860d25d218948dd85fca69309d41b7533d809601ea83bd077200545d62c885b923de45d2919c60d24654cde30685b8a64b19940fd936a9adb0bc418c415f82be05ac0aa8d6c99bf00a466f51ef80ae16da75fd1ef0389365e1d9802e9aa7365c7748d5302b23afa98dc23316f13cae07a81409b2f365c6b681651e55365e0a881531b2d4c661f685930b7109f62f2827ca62b488403753138772111a988c14b06892c6e336930f0cda33ec9b04adf96360e2456f528b8c0207e4945530f85de19a2977d0d3225a4bba981d0570cd14bbe08f8318a5db08348e952d7868a4b260838668a55b140c87b528b85121802904c5b90cca164c2ca831d230b047c01751758b22180490485b8a25f0d9c18b512d85e60bd4017500187ae400282bc2f920ad2fa60288be8a2370ccc33450ab8a0a19a283bc0c90c812e8e25f8ba2a0eb1224250505785f600ba808c4870941402e83a8df7049e411a801c4a10912192a800c1291e913f9e18f831d05de0d9a7bad31b16fd3d26938831d05e600ba79ccb6508622ec25c6c4cf0fbe12b45c64f3582520c7a788c42122393b2e6f59071049e40ea734c4c305f619a26ebc565218600bc09084ec9a13199c1a0494987122522000c0630001274e1ab89d299f30d4c1ad894084cb0994135826704aa36d2679c0ff020219a2672c60b0d021a42600c2fb06812b6656c901f04ae375a5fac56719512e8e2b08552972f0bac1748aa0972707b40e04b83a6ce303c2b0844696bf08cc5e44b5d898e155256cc25104d236da46bc5910c160a142fe8ad90322158446b83810d26313256cd12d0b22182c14285fd0c0212347f38446946f029c15e4a0b83721a42230c4610d21280696b830493b306442ac49d386b624da46ccad9174604f44c348b18b16179a3bfc5db17cd1dee1c7869688b30f2c22c4309822a0c2229dd343054511661e38b208783159427640cd819a14ea1d7d28b21910a860fc912e819b0a840668bce86c7282c18240cd85422f5c15083af175e1dfc1788a911496084c22c856505ee0bfc17e865b0cce033495689d917a6) (q (ReplayFast.packedGroup 6 0x9c009808f011a11fc27e81391b0637441b682cd03b2101420183ab080e37ec1f88c8d113d076604680911b06023c6e8808b1a6a1d048d491732306467c6d4819f28161cba09cc5c1011602343df874122e6076409c8d2506da03e40eb41d98f7e1d143c484fd08fe0764047808d1af614dc2b941398b821efc8cd847f03b2018c0658081011a0b3409c919d01ae35f49228c270bad061e2e0809101160204047808d1a6237c46bf8dcb0282359409c8df4828302440658027262a0314046828d0b02160c2af8679094104e60e980f9076211e427e8537110a1efc8e887410e8a45cc92890fd03ae061c219814104ee09e404b809b027120f633d808d011e211c1ae886900260094114808f011a23b44378841042220f2434c013004a08a4047808b1b4a031412e8dd910a7521c16e483d9aee0db46cf47fb9ad21a5c3fd89030cf60c0c34b8907018a004c0478025011a08a4172835f108e23fc6cf825d1b911fee34b808d120619ec41e835d1ca223a401181490bc2214c3fd886910fa0e2433c8d65027a22aa6b4cd691bbf19ec46f4da7811e023487d4d699086369c6b441ef8f7e07bc0eb4da7811e369c6ef808d1af63824012823b0baa19946fc4e098b820c8419a83370bae357c34980f9110a374a6efc907018a004c0128ddf0bae1754349862b0cca0b946fc835d24be08a447fc08b011e0ae441688ff04ea21a26fcd3790721377e01291789b4f00948bc8091018a36fc2eb862b04a20b946ef4d699ad218ac4814d69804a45e42eb4c419a5a367c14d8dc8920f165ca2348438122023c0468e051b9e3604a3e884311d6369c3478c411bf224042f289071c1a1a4c70488bf0fca157c6b488949b4f51fc4838da70d2637e2a45c36d1bdd522611d85d4a9070cd41cb547f811a3604048947e9bf302346c0808f1b9e006c01380131bde4bd41b6886a9b4f023c6e780911c0a38342e885e50b2e24026b4c889290637e2421c67b01160314009808f004a210c1ae82291b4e35a415c94878f9a0afa6b4d37504ba3772421c025047617543328025047636f40468d81011e373c011838302920e446b48def06da210aa3ed47d290a177433d8013004a08f46de824b0466369c427835d045152162ee88eaa907009c009888907e610c43f288be9bf30f2c6fc5481897e156aa3fc5571c1222faa3ec8f511ca008c00980250bc208f443d8dbd0cf2092c0a588a90fee369c6b4813d04524d644284ab98c262ae2a3dc02d00560c02a3cc6130b6d51de3088c0e8ef312c421887790f4a179a32fc56307c6197c7914bdf8cfe2f7aa3ac02b098a065466e54738156185c07882c0a8e31644015828505fe33d46158383091a064c223546f811e02446154beb8c2a0fa45f54435850a10d4a36c2bf01c602daa35c595042e3c8aa34c37b0cd14d0e2bb869498cf0a9c63342a385464d0c2d6546780ae08a2a32c54f0af92916544820f14291e7e108820d1489194632883048d531aa43cf4c858e7e1dda0b7d46502da05a40b7866b0ce20da464286a117fd5196335897ea8c7125c1f85461a88225e242dc85b1999457e8af85a6a8bf2c8c08b89cca8bb10a466dc0e508da336a812c0210aa527a62bd8c6e8d3f27a408a89aa8bd71a7c21885eb0c9e409234fc4310d3d516e1428287044d173633a85cca8b318143139454a8af1834a2ad41d0c95514e4d28cbca8a318c42fe544f814e0b02640c66f19015136108932886771764950833b0cd1512e1dc854b242d5126679802ea4b7186c92d544584025112a20d44112f9511e31885d0982b005c60a5445867608eaa21c04d017951064bf943f8c9a195c331862b0d2e19fc33d943d8bae0cd4950543b805a08eaa1cc2f3062d50de30a821d25d150d630a85b8a867158c1f184eaa74f4e9c01754318c621a52413c441104d50be247848b198d50b631885d2a85712fc989542984660bb41934de3a852378c6d75429a852093c1248ffea8533fac12d902aa84f3f9c1b4542584ba09146e254238d1e0712a10c1f719b1507e33786830aba1a42a0ec27b0d294f4634782bca74715949e84045808a4e8a154c2a905bd506e98a83b300dd4d46257858b0796169c2189350a82b015427543f78c160a141c0837d0cca04241fb8600a707165c9c1507fa0fe50540d28f66a79b184c2df531f8aca13c27a0c4b71e8142c63128cc6a0ff069ca0a5053834e06847214b87a0fe171c8174a2b9742261428c8b868c73114c14b8a2a84cf18e498f863a84b319d411993cc849b0964133824d20e2091481d426784ce0974125901e84cf3fd41288fe284b30964133826104aa3f8212cc24d048e0964815424d9ffe3fac1269006a09b158c2794f6b878a169a72fce5f209a170c8294e5f8b8e17148584e4b9c9606940d08e5e9c97392c0d38f6a9d9f3b3c7185417a82e3892769ce351da6068c77454199d9a068c7714ecf9dca068c76754179d8a068c76c54159cb606847234a97841a083c54b5413809243aa5f3cbe10bba2f9aa08c5e117c1503e92280cea81b093c740540b862a1eca3a7c20104790fe603183f90e9d502601383eea80f03e40a0540599e604b2a01d0f719b150061bc8c8e9c13382429b8e04a7ff056476153fd8a6a065a9fdc20505114fe61d8847907fd4fde0198072a7eb121491c539f80e2355a1b8c01527e9) (ReplayFast.packedGroup 6 0x15842c181eb0cf204bc14685e1108a215c71e880683bb07643f28c65072e006c06580c5281e02440118013011a17042ef81dd0ab215842c181eb0cf2211442b8573025e38f20eec1d9019612fc2c1418584d2095c33d801b01960314a078091004a02340c292470ab6155c3318667218a1a3c201864111f617740ee902d0b86408a0eec0c503d631941cb801b0196503c0458023004a0b749c790f3051a43949b741858036032c062940f04ae1efc1cb8091011e02340c28f792036406429b885d071221220c2c01b01960314a0782570f7e3194046839703ba0174048808b010206147c08f7f1c863c7c7be847b0826034c27e82cd0d4a33320c2cc65072e095c00d80cb018a503c048818520823cfc81f853709fa104c439867911311efe1cb808f011a407482281851f051cbe12b826904c63f82372cda70da3022c009808f004a0ae4397822881334bb4372938a8017026400588df0046004c62a935923661b423c3c4e70b7d1d56320864a8da331cc09686d1103220ec3fb81110ea91b460098023025a009411e86d10ae6022c0118013011a44ec09981c110221b46045808d0da220343834785a40a505c0d08747834a395a311c0c505c9002e04c800b018a188c172800b0132188c31ec64717dd188e62a808b011e188c3069331057a51bc009808f004a088c9ac8da7120221ac418827505b23722311cc550e5e240c00980250cf60d74111863d10590266005862301321d1c9ba475583c235023a3c00b0c2a498c9b7808b011e215447a8361107e281433a82330e8e0ba49798387057e0c9c1058b908e8f0e44012823f10aa20fc43588f5069a0e245c3409998aa0262383ce611d9d0266005809907221cbc6d387068e5f022c047861505791c1e0098025044618f49b788308dd737742e38db48c7b022c0478c410c7a34a414a8d2e8c7b0a5c14c8da08133026446f4623804a18e204cc0990c4518e62c794888c47023c046838110c110ce306864a828351bc06581408133002c62a946f019610cc311809902832fbc30f860d0c790266005946f028202644774623811e02346e7948b1b0102662e380988c3f163c2ea914925d110cea3780cb0036031488e8699224a503c95d863b0c1a10cc33185030b6e108426c852a8867447434c9125019651bc00d80c5281e4aec31d860d0cf60ab4048808b0046004c046835f03da10cc8088cdd25c215f4291812f0ae63b1c72486d106da34fa2b9c8190bbe201a219d263223a1834892861b0cf651bc048808b011a125c33c8421270216fc2ac83150ac210cc36887ff10360b6413a925888670244045808f1a8a35446a38d210c723532146c08b011a070442788151c7a218a005cc550015035e047808d071e211a005c28d01ae002c42188cf290a170c2e383210116004c0478025011a19ec1ae823d045236746d98d791a56371c0f98299086636e41c687cb0f8910ce19b86931aba10cc6e1428d80160a3447d43859b72092c6d2428d8bba23b20c5c08f011a312a0c3c7db1b39035e005884301ae0a3404cc025047e032c047808d1b6635e404c8641080619941cb8db9070a06161b6886e8133009411f80911b7e11e40458d2b011a35e40478db300c6061c6e385c311de17fc30586091052220c1cb8185013a026445e8db881af009411f8091011e035c0c58dbf030e371c2e188ef18a223c20c5c0910046023c2e388e511ea214488e818b09ea05342f087f7027a357c6b58d73059611e41d885e50c461d1c8c6418b8b8e02440138013011e22a433c852310f60fc42058dcd1bf6380c16584790762179430f40d781ae171c47288f5031622a433c85728317171c428802309ea05343fb813d04a223c46b08c4f1971035e012823f0046035c47a8851223a062c454814d1aba04f43fb45738bc221ea0c5c027002619e4291887b07e2102c6dd4185811a35e401180f90292357206bc025047e035c6328d5c81af009411f80911b7e0ec423c808b1a5602346bc808f1b66018c065808101f2074c2198dc30d2636e4166836d030a13d42be853503161bac374819d0d8e10dc06b85e3197236d20c2c08f1b6602346bc8db906da0b340e980f9012236fc23c808b1a56018c06280810ae6101c6668741233645cc8ce818501aa067c0f28d8a8ae7009c00988790bb6103c20588eb114637046dd852307e110ce0468d7903a602446df83b108f2009c00984fd0a6e15cc3c38785233649441fe8433080e102c22883ef1b75100e0658091011e48d20a0cc65004a08fc065808f0bc619040a08187051b171c47d41879b6617946e34141804a08fc0488df11ad636fc72f832310a1002e00587fb011e02340a0866507060e520a0c5d500161feca418dde8273032c2c1409589ce0fc2005c7fb1086018c048808b0102009c009808f011a237c41e8c65030e05040ee81391ab2348c6af8d6f1ad614dc23f83b1001610cc2288453223a359c21083ee80170b3429b836d0eaa1d4c0ce87070dd21b2c0eb8189012a002c3e241d98196160209cc83d0cf631940c385c10116008c047808d027234e46c28dd306da0b340ec8741235245cc8c1919f1b5a067c0d290f31aa907660488e11076211e40468d85011634e403180c5004e004c20283ff09f6101c2058e151bfe0fbc1f8845109ce355401d81ed0f8e366209cc5c10122)))) (q (q (ReplayFast.packedGroup 6 0x7fe2a5832d2895051619a826b1c55001e0ff93f1028a001a0a1c2c3059e38a471d80f109124622003c0e9047a439c70e804b1c5e17040038e211c720c846458e35082a057471884fb028643fc20041459c720ce471591070092098471140079c7210bc4728e22800b001400381449247248c0758d209247098c71c4909820a4b22483c4131c71240e03280e9019d23fe04382cd233923ee16282cb1c52327471348f5976e4652478ce2b06723872476c50727dd23ae71188e984ba38a2472c25d126a38a22a4c48d0bee37f4224844b005a15241488ce3051522f614280210916512a455c2511c7122a622e93f49147002c71c489fa366388244cc9351c41224e71c824b04fe388a446c5c90756120420248839e42475243ec2b117d121ee307927690e7033c437c48718dd21a6029812e90cb41fc764486396260e2456b485d95a60e2458648599292250a42bc85710b2264408a898c90b304440898a1090af248c4848117123d1b4625886d090a300b4101933707e51ea61d5918c80231ea464580108f532144008866f0ce24fac3d448538cda19c40fb82288f8326545ed47a98cd619c41b489d310c605bc6764143839a13ec0a140118022216232bc6710cd60da2207c66b0ce2274a008c865002105fe02b83f2802346cc008416b8cd619c41b489d3192d004600880d901a631fc8d58c1e803f015409a40118c8e195c2e8840f0c8e19ac0088069228e328c652817f1936170c5a2401182d6103c3238853054a1ea40bf801f002233223d4c7a91a0a215c68e8cbb19a2342c19083ab0dfb12043e085c90df91ea6335885d168905fe24a87a882d7191c33686570ce205ac2e8817f047a519c429cca304ae32420bfc66d0cde005c0bf47a98cda19c416d86112486493c35dc08b0f960afa0b5c40f10a219bc33886110526114424b846d10a60a946518c2300661ea435d86b102d64e6461f485190a219c433589d306d219b40018c9710cb19c433589d306d2098c67748638cd619c41b489d31891214600a82db10a1217642e85c50b8e343242eccbf0b8632ca428d0e710b105ae335867100e605ac13190c0881f214442e8d051a02103c2098d031916301242ec66b0ce201dc1b4885c90a719b433782bf10a627fa42ec66b0ce2274c6758cef08262ffa428c66b0ce20da442884190cd619c44e98cee90a3214442cc66b0ce20da44e98bfe90af19ac3388361140a33ba429c02d0032224a428c40705b601f2006c00d07f9213e4279007207609246f5484f909e095c1258da2909f3f8c1318db6907b09049f8938284bf097c7f5826b1b39097e12f82611b8920a648b89e5022a269a40dc81b105234bc1288d2a9053095c1348e7890373a54a068d3a84cb099456c8eca8f032034302911d105244dc41e864b0f02322c9f488488e5f15140cc46eb8c7a21243758aa30e5e093c40d472f8e5e3a02375c6eb04ae09a479d8ccb1cf11bae37582511aba332c69546eb9a7a1bac69781a7122d212644692d91b35211699282249087322c0c3484181ca11bc808483d8d021814406866b0d22121c07890110abe160241dc24b04ae36c2416c82d1f4a095c6c4482d84c6092c6c54829890e4f542c04781a23a1e043408625105219ac3a748298a0614aa31ed2cd0c7a355c1278efc90373a546658f4a8e5f332c7a346fb8212065231ec63d04a2350a0c3cde30df61cbc0c3481195ea0e245604781901a121c408911c8df7378c12e8263049636d20adc1810f01055637d8eb302b635040aa8d5a80ff03a403f481981d201f240ad14307d520462918582901b313c3139459269e1a52403c1290aca4b6a402c6630c991ffe30987fe900709d4048808b011e023404e8e8b1c8a10c40c0886480b7016c76946c38122022c04686c310063dbc0d38e4e90070244045808d0d863b423ffc56307c64eaa3fdc3dd1e811fde42e8859086221923edc08b011e311a3e5c013004a08a200dc7e50036022c01380230026009409781330ac24dfa3dfc08b011e2f8a3c2c63b0d291b46218929d0a711a9634180cb012202349b4463d84ae09a477b42ad86ba0ab406287cd181d15ce30b90ce830b19942e841418116023c8fb400b8016031404580230026023c012808d11be050412b818b030a4d6436887cd057e19ec114893518e604b431e88610d4a15cc3ea8ef5282e3b641b687d31df6056419b8eb48ae7095c0a080c5030a4d64368893518e6004c011812d0f9a4474012808f01160afc114863d0d4a062c95d8861011a1f9429385730e0e060420988728d4b02347b192051d8a05943e9463d818a0b94012863d047906160a09359018a0b74135826304d20174048808b0102004c0478025011a088c0c28ff51ff63dcc7fc8e6d1fde08f419c833508f20ec420980d30b823ccc7fb83ff03a60b34352440383c2044476e41dd83c20e9a0ecc0c503c9050633d801b01960314a07808b011a095c0a0911d03b20e4434c835f051a077420183151725100e062808b011e214c39741dd8046004c09781dc851b032c3f285230af9077606281e5011602343c2839118ca201440187d307123cfc0a98efa83b319ec6d3835e830b03140098025030905061cb92f30281061616e82230e5d05061cb801b01960314a0780910046004c012808d18ca06140ec87e503ba23ec86281410ab2) (q (ReplayFast.packedGroup 6 0x57c0b18175181907be07e902883b7076c82e82991ffd076e14d82971fe505c632382e2800f118c7ae914c8003001c69080011321040e95a913e80d30bc418e400181e20002002c545032d00060008007000900067148e39001600040818e2500d238c42e1801d1c75040e4728001800e3484000806904ae3892000c00b000e34840008c1b1832095c131826b1c4a388c7159189229207dc23b8331020623d47178e31198a05c444c400781d638e40038e3b001601948c741d78096439a003ce390802001c71288ab112638a2003c00723be451c0eb40079c72186c00580650002175c003804903ee00bc2cc85d0800f186c2eb8e391c46075c00388e883af38e403b8e23131a38c42408e2f08160eac1ff8741235203ac0058e2711d607cc8c48485092a38cc170829304f9061618786688307012403d417182b205c447841458b2216f20a1c14b0292141488d410381b2227a060c60b058101d6209918c803b03c48c74005865a38e2000cc1b183200ac71881031c3e0424085800108ee120423f84791c7638dc719854f05a6485a000c0011c4a001471b81031c3e0074455862d1c51002624594648003001471b80090206387c03a8e1d028603cc00e80230052334c2438e21019e07340758d2102b2000427a857d0a9e38cc04486c08003001471b81031c3e38c403a8e1d028603cc8cb8001011210347198e2f0a9e4352004c01d004603440c14005805200147128261000a389400480751c3a076c71884fd0206387c0858109028603cc60d8c19028a46e404380891c4e38cc1bc8c350bf219a2004ce2d1c6203cc03a8e1d0182302436d8749230e001471281db09fa017c0a18145237223fc00441458206387c0858c1b18321d3c2e08144818300140608e24800b01d470e80050646075c71640059c62061471d85c900ea38740ed84fd028603cc0a280052371075e0c2856b06421a541cb4185915638a403a8e1d03b638c427e81031c3e050c0798237030a46e40eb83210646388471680ed072206340f241858206387c0158029010e022471381851c65075e4558e29046e01d470e81db1c6213f40a180f3232e46e40ac8321064634844518e2c833b17dc1484185891a17dc1488193242d040e0818e2503ae0074011926b030a122471d41859c62040c71285c900ea3874079801d004606140ce80d1028a033c1918487090a38b471b8e3317e207ba0ebc8ab1c51067603a8e1d02063894718848103a6050c042805f23b21e2c2e48620830b38c424081031c4a172403a8e1d03a602140a180f3003a008c1908145237213f44558e3704f638a20a2ce3100ea3874079801d004603440678487090a38dc4428e3282070dac71c801d0046040c23b8144820701d40be8103046e38740e980851c62017c0a180f3003a008c36390fd0182302471b848f028b05140674103830a1744331810c818300a413040758046030403a839d1c49030606480c11c5a01d471289491a42315c71582551c71030603a8e2500c2040c70f8085020a050c0798029070e0754060823707361ba42028477091e12343658e311c6e38cc0ce853703ae0ec41b682a9086d101603a8e2500460e7671c825104ae38a44818d20873703040818e1f03aa02140a180751c4a018411b86c70046007423b80cf085e38dc13d80eb1c52093c69042d38be619a211bc01d004603448c740c18206387c0ea838700ea38940828143003a008c0148e3b046e03440678487090a38c471b8e330b9214dc06087ad0ea64f943e182a98bc60aa471340c1890e38dc2428e330a6e03043c48570846f38ec0818e1f03aa01d47128061010a050c202919d233608dc27a8e31111a20ac7178407267a241c6904237880a38c40a780751c4a172403081031c3e02140a181d523b21a8c1c38107020a00540148c1b18320c8469b82370cd2389c0f888ab2572388c714859128b646ea154c37f052101d603a833f067238b4715839b073a2264714414380520b4c0a1823a828b03c4075832d1c51050e1548e3b1c62051416980f30046306c60c832105f618742e085cf0c6218cc4238cfb020e131c70e85851c6e221471985f70286389a30ec2d306d700a411e42a9828a0b4c014861b059e0b247138e2906d608f4663860505510dae0a282cf1c4e17e430d82d30052174411e414585a600a411d8e310056008c00e801505a6051471d82cf1c4e30d497182d51c5a0de419f810d098e0b2471487f5054a0c741b58e33242e22f48aa436b8056008c00e801505a6051471d82cf1c4e30d497182d51c5a0de419f810d0986131c70e838f0642387c079836b0afe38da1b5c53709fa221430e8b8e828b1224169801d004600a4067836b0522389c16182cd1c5238b44818d21124638e4711814522910dae011801d05a600ac00a802918363064971836b047a211e2e7866886d700ac011801d002a4b8c1b582d301e600a408384c70216130c70e92171c3e38cc42385c11c620dfc0f78bfd1c6d211e11f8641071e4ae442342d3803a38941698e3b091223ea0a1c143059638924d3c5f50cd1265624685f32385264671482691c71228e03280e911460b949d8839684fb0b3c13e498d81d601f24a4c2571c7123962e38e30885f11fc7184405890238c2200c5c31c6100260048e27080a17048ef432d84d23482130c3210475) (ReplayFast.packedGroup 6 0xa145f14875891a21d26afc193098e0432686c08f21e1270e68689c29a8716241088d4297f719bc5fd4d5b804232126acd0ad20ca1794854406580ca011ca244d5589f640ca081c1030381354604382c32339353e07884a69a9b021c0418e8892b718544ad8d1324dd14ee16c820f0a7535261088d3f16a317745a84d47a85e15f26a2c5db0b123daa6a1c5dd0b5534fe1ab8d749a77066456c4937a23a145449b867a9a7317741854d37925e4d9453a475f8ebe268a698c1670e4a0962200c523080134be4628bd29a57415c017859f106d34a600994089a4b12342234d2399b60b02690c08b0571256e4ad85b695b319943318147021929f60c093b3222e2b624adcd07043e16fa496cd13268d10be217895b022e24b249bc34b259644a234fc9370d3e044c0888a7c926f259448d8117126d347608687fc82db05b44c441678712059a686c3891371342e1ac89809a0b3bac6a082691db9340e77587ed1e5d1bee37d91190329161617585849a030bac9324cff8cca0bec9a34ced9f0e3de41278d7a86670ccc2874ceb83c226fa64cc4bf0aee3264655850c85a315dc44642cd85a20b3480b4cd393ee07844bd4cd1a4f2141c65591769997189c9a14cbf8cb619843338c44953f06542ac4a078b2e2a7a4b0c961140d10762b2841c932b0eec4ca4cbb887a51d212cc35304b132ce12d94248c5318143144ca5900e4bc216bc24f05ad2b5e0788ad6873b185c1ce4ca3867e0e42150c2ab054105c607881709503158c5404c9d8b2e50b264dc0d327ed325e2429160992312346a74c8d89ee3cb246ac60511a9322629090d8988f009c6234c858aba33fa63fc42724fd31960d7845498a7181c6294c578c0a42c25abc08316ad313601391b4902719fc4094c4b80ca4eea624c2fb25ad2e0e308938e91cf4b045c148c5918a1cda16bc2d711cd311e0098c4c988319c49874c278d064dc2611c0532265307e0e9940688cf01441d9846707dd001607e81b700091ea620587a89837049c09087fc98330e4434b43b78a460edc33e485f8ac2217a606c611190130261aa83891725281e50380cc980b15dc64c86990fce49e2503c617140d1ee61c387b897fb19d4a144bf18af231ba5f0c5651e81082611c820897270bb43dc4b91a52205525c7c28107052d5625b850a96270f2c589925296370f8c2514b13a3e61da2586c5df0466413a57ac68309721f8c60844d5822e135256cc11703510c2e2d4923106152b5e2448c8895a70d040a44aa3819e15e462c4a9f8c62331c301860b161d29e6335942b0cd129ce2cb859b052128460828300941b0f6c7db45178a2e2c8c4ae851b16e128162b184ea812b015404a4a018a1e03ec9b949ff850e0822185c2eb061527960c88b6693bb1d3c1a249a19f623cf40ac8db68f5f0d7463443b7896e431c275805507de00ac1db83b30a1e453c3d7806f106d26461778b1a92c3182450341458c0e0512193c675064d252625f8d1a8ca3084c3c887130ca216a212ac2370cc64f8a123c255048d24e609384e7250124ce283814e9247199417d82f924de3eda483cc770b42445400b812c8cab1624339865491f70bac50048f18c6e1a52475c3db279915c6245857091d30d6c1a9893891cb005c014812e917b00a4016932715720fc2455c125023e1ff2451c0551859227e18a91a0905320a444f8113022e24ca44fc961022229e244cc47f09ee0ff4449cc850a3d22361c88698910b121422347bb88f6468a35cc053009e071a0fac1f50d721f12354c10121a11736a1486a90b990dbe2f491f506dd1e8e177938d16a9116e1e285db13ba116a3bac611283d1dc6683821d06591d6e10e8f488e9b399c2298fd28bdb013494a445581fa065a05bc04d016d10765eb841d0a462e7220ec56316ca10745eb8527167910765e884f513fa157426b85630a2a101c22a89810a6210745d8450186ba44d220ec43109622f2c2c683fb0ce6107429f817d03022c243a68ad1027a14043b887750f4617b4139838305ce1eea3a6ce4d27d207a43c58fd4883b0fec3be874d00e2177c20e445597a2138c2b1855d0d1e49d479c8bc3078a11542c5875b0f1a17847b543ff843a1a3c1ff912b0639061633881850cf5213e26384c521a5097e338912d262a19a212ac84f04aa097a3bfcb4b0efe2f82123c84f04be094c1238dae90f700b4144462184221884186483b8c2221ea415c37911e51f0e0148015044d14ee29d85a88f5b182c14282be8f170eec22647898ac64d123a9c6050f56015c62946e98dd2416480a82491c351ba641d8dc704c63fb2240c12509011b2e31391248d8f1a048b146c1a25a0c72351c5bb0cca0c722d3c3cb0b4d18ce1f287d08c5b163c99f4621a46216aa30ed08320c20db47cc4585842249922b8c3b3242d120610d806888ef044c08a89a2885f10bc4ef811114e510be089811513410a5624284630895076e0ed8e951ce60a54747416d941a044454f40c381862e6a0b0c2f7272d057e9d7815f02c23ae40b68d6282c305840ab8d48880b19b47ad4401896e50ca1ffc3d707d213a47a4439d8d06157c1cdc6710d210dae1ec904c865b18542de42d3831a0e0c15581c08553082c8d6427d802a047c995426b8c160a14300426182561f8c03442378882317a0bac21b02560c7205ac0e50169058e3428c8082bf))) (q (ReplayFast.packedGroup 6 0x2aa42578765166e189c48ec695123a15f23b2c3530bba08cc3b2871f064a04f44a7491d819221ca151cb391676133c3358b33163a1dcc5278eb9123a35e44e68a27166e027410782a29d731ec446dc80d11b535e666585690d8d24766d382f10cd619fc3089477118a15a42bb8ccb097e497c91291151239236e46d8b1c801f003c6bc4d0d801e34326bac00f1ae935ce0078d729d6b003ca2a4d1d801e34726bbc00f1aed36a60078da89a57003c6954c23801e308a4adc00f12b524b6007892c99ff003c67f4c1b801e306a49cc00f12711d6e007875a87ff003c1ff4923801e248a360c00f0d81213e007884e8ee3003c3b848bd801e22f2354c00f0d511ff600787fc96b3003c5ac48ab801e22aa12fc00f04bd1e8e00787a29877003c61d4eb3801e462a47ac00f11e93a5600792d0803b003c00e4873801e21ca744c00f2605341e0078d069a23003c6884e79801e4ed2739c00f28ad39b600793de9ccf003c9d14e61801e4c1272fc00f281d395e00793b09c9f003c9c94e49801e48226cbc00f1b2d38ee00792ee9323003c4c84dd7801e375a71cc00f225938de00790009c6b003c7a44e33801e415a24cc00f093138c600792e29c5f003c97a4813801e204a687c00f1a1d2ae60078ab8885b003c2164e2d801e49ba626c00f189938ae007924e9987003c6614e29801e490a13dc00f04f5389e00790d2819f003c067402f801e00ba712c00f218533d600790c499a3189c1428cd08ef72aa43bd8b348013189c67a82850cca31441c180090d29388e30888c485470b642c582a299a3214c34a4b4185e20e3c8b743599eae0d647834a79822e044c49549958b3a4cd2468c61707351cde3858cf4899f1cdc59c84cf16762fc4335867f19a2157c5a084bf0aee332c9a18699250623442ad8995089229e4289802b237d334639b84cf19322d065278b3a91a3065426386fa8e6f2c8c59c8b3b099e2b84599867f0ac251dc5138737166e003c43c8b4316822cd44688b1c9683083c16c8b41185d1cde00788790ac218146658d390e6e2ca453384ad0ca932662bb8c989547003c627849b154532666688c989a7319c4363436f84ea0dba603c337029d29f66478556899f2c8c2678c0715c22cac4e68a6714fa253a603c4cf16762ce4570935918322cac5998b35095e162469c818115520bb433a8c0702cd34e64d782ed0cea2fb412c4d31830234c2267cb3b0cd6133c59c860f0cfe4b842b98ae11666003c5338a27042634e439b862b1c434dd4325465585d62cd432a8b289a732cd44a78589022a34e232acd3f0e36195270fcd3f24623b026cfc66505e60a2446a4c258c12514253ec35903c229f25a5cb411db52d1e30b80b3057d133e2678b1c96873b0410782d91683367c3cc4b3f8cfe081c62c93fa899f2c8c59d84cf1666203446dcb2b0a722cda429cc5111b6235219dc00f25061a5c315867f0c0a165c62b9383285e3164223924f0bb24eb419d801905b6214c9254b2f94ae1f12592d16d05792c7e00786270f8a313ca0e4a57801e5072267cb1f099e2cba458c4ad14ad133e59f8b4b099e2c9429cc431079612bc88e85150fbe1da43b187a1224222c49b18538899f133c5a34a0788620f2c9a8936322b1133e612866318b2133c3188a070ba5133e58f8b25184a2d2c2558b3f07962d0c88e85151682133a68dc02924f53166989854b18b130965a58c250b2e346a612cb1f164a2d2c59f83cb184a2cba68dc67f0cd619a431885d9288a4492612cb43223a14543ef8b418ed21e5409d46038b2e18c430148fd8cda23f2593c00f27c6346c220860506f217fc24d90f0952b0a1454a826a846f08dc1bc93e2846f182422082370bfe165c61248279a36209c331855f088208dca00855688b32c9c22c8b40888b003c6b98445005d3456334870b801e1c2a44dc631113523f62af870291b716749e947c58c0a236a35fc5770a190f4e00788fd1a2a0a046b9429987a6281201ec03d053207cc04f86bf0f893876007812523093856007860b17c60a1400e85fe921324240a54e1187560f32704c21d058137fe3078bfa9ba3374418e4dfd825233f4333931e9bf304a467e866709d937d636380cc9be33cfc0ac8db88277177409d4de38aba43a26efc82d1f5a366c1248fb89ba721240d3881a9ba3199c2784dcb8c2a32026e4c129263e199c18c4dc18c220e6a5edc25b1b81056e258815a968b37245ed85e1168937262ef85dd1681371e33286610cce4a842ea4dc3a7f618026dfc63117dd229630983e30ac622926dac10b265536ce1198dc49b6308cc2ef8dc49b5b177485e44f38aca13ca6d4c66d0d0a489c6884da58b2a07dc2dc4a45871e1b2a3cfc79f1489368606280789b3f1c3c9c54d9da8222d2a6ccc1c1019a44fa6c5cd89218e4b7434792e907dd36261f883ed0c264ba21ccc69507313616629945a9b03020c0448e4e8a97152c24593129aff369c1ca4d7d8cf614b23a6c74d1fb1296616c8a589af7021c04180891d1535e686184f09aef4d6c9d340c3818625fa396c353157d0e362668898831307541c6836d0e5a45cc0c44d758d0619a46b9c4c7098a00ba6b7c3b9271934763318d1c9ad715a43484d6983661a42171c1f7063208a208dc11b0e8103b607682e29acb09ac2468cf49ac7139c0984d618c16167c14185fc97c7) (q (ReplayFast.packedGroup 6 0x431267ac02d19e944ce2908b54a25b329c3344399890e12241cc512b8a424332894c3dd265d37d63428df4a237086c05282c0a0a7002c4394dc78cb6371a7b1cebd1f6d1d1ea0b90530e8e3d8a88bc1f910f1442e33282f305ea441e7168fb6a1ff04a44f34d5f85fe357a87dc31921e30f7c1e78e38a1d3148425b8a0113cd436633382f526e5434e18b831f024a38e2868ce1d063924ee1b38d6c9243248449d45d38c56174a434c31706321f0c434487985e621e2867d33b19e93fb67f682ba936f045c4db50c7a77e2f5a862c2191c4937e62b28129270a37e427684bd1c4d430e30b8bfaa183163c80d50bd87ae0bcc59b492b8cde24aa85dc43104ea027474550b18986389a854c055025d41fe2c7800b0b6e175411c8ef69fe719b42d98ff2808b1a8402281c8a0cb0f54a3c505d81c602da82cc8e11856415e31a84469d970e3c68f91df1d954116679812ea083013c02981c8a05b00bc683935aa0530cdc34c502599624a349a1501d898642ea77bc3d71ded406e1f19478996315dc65850199ae6154a80ac0fd2215382630a8e08a00f164c2ca8b36925b185449650018cca1974331866d277a27727fdc0f105c13bde2c783e91ded1d6e59b875a9ff3348c2df4ff7801638b468385b69feb27d40f089789fe713643344fefa57a00827f6c54705793cb625b8f2c9fd7002c2df85b91fc30fa46834f7d8cca3df27eac66d0016341c47a8fb69f07060c99e85be9eff389c2c989909efb4c942dc4f738936124c0674f6ba22a33ca5f4cbe903913d760058b2f8c4e2cba7add1151cd1375e1e78dd69eaf35cc2ad4f49805a00641134f43896e144a79fc81709163cca79cc9072809081e10385fe9e6712e42ae8a9f01fa1562797ce250cd13cb633786690d1213b278fc66f0d0612e43344f07968200ba77bc66f1c4a3a2277ac495093a033a76cc01704360c740268b829da7113c15f4ecfa5062f5a626c01918993b2e177834918934fbc728442d968210b259bc12b166d2fde08881e11dbd059e15d816705792d3670e81c8968350542764b3f8d1e192a551c4b915452cde091802e96674fbc1a44b2d871e4bfa572c2390ba92a8e33786830fc62fda532cc492621289e2608b58943b03f409749d1849e35c24e5c2f109023b9c0c687369393031c5a649af82fa060440b8b2a8ee702cc2b381c48df7183c970435595ca0e2455542a3857a43dc0b3c04f0451031e59d8b390546059c063838f0d2e1b2c40082f7071e19bc33f93810972393488a814b0e9e0d22185cf710691098692f838f22fe2d044768e50818f2cec15180c7252e148c1518b3902ce031c33f8354818f19fc1518b3902ce2cec1858df50cde157467187e509720bc41308af525421e24334831d03d249c41db8c370ffa031c4e6430b96760a8c400816716720a8c33f830b06ab053c6fa81e906be0d5450e89cc86170c2c0b38b3b16720a8c337867f05e237d43bd87732216476c03484db22390c2e59d82a310022cec59c81670546184414682410cde338c2b18cd125fa19fc606814f061607a4063cb3516522aa44a78233027a031a185c9af1395059e59c8b3b02ce0c2c599880d0df618ac34b867b11d30cd42eb46fb8df62b820b3cb3b26de2ce44e48c1906162ccc570816715461bee5138b3516862cda0b3cb39054627244e282d10cde053c5f8855d097219fc0b381e9139a1bec2ac93d711d239bc33483111439059e2ae8129114e05f40b349c9929a2cec40082a2929b22341c892728cab189c3028b3e86df0e241b7430b8cfe0a8c59c8b3b0c223034599828d0caa15746e08ae1139a2cd44a7830b14cd1956308867f181a2724146865515c10a3688e9283051a231232ac9cd0caa2cb4532894d061708442c485dd061519564008b2914ce12c432a49cf8afa22324e4c67f181a370457089c90a0213948bf49c998322cac4e68b351a622aa24e2c3910d9526be4e289cf135e27444e4890d086204f41198f42875f060425883ae9beb303433785651be9351e6a392829d9315746e0453fa50a14fa1d7c3af24293b162bb8698967f2cfc429430b82220c2a133c2672249296e3c7873d262d24ae25b8b5886ab0d5c52d8355125528764a78b291552078450e4eb9861e23d2755ce6f153d37462788dd1097a12ec10d8215005d36b61b888f49af318c434d41a5834a1ef26a1c57b019d2a6687b822889e713c454c84f295870bdc1c78ac327012c7617282b8953312dc2984725825235b20b3cae1129e2aa459483550712059c3928b92946318c48ad491d81c60b9246dca79146121e6472831c8ef7065c22a87c300d10a8e1518b228a77027429d4765a462350a151cb3b23820a8a267c20f1d820b643cc87011b590a8e59d866b1672133c15187650c1e2584599887914ce2314a2f8b35123a236c2c48a6728be2cac3bd84af0ed22a643ca8aa9071e1b2c59b82110bba3b6a48ecb29095a084475548db8aee157c66584bf20491dee5338b2b28be44a23b9c627189e24723b2c2a316762ce42678b3314ce2c743b987650ef61ec42bb89cd28be497c26a8aa90eda1c6c609477b91b62cca3b2cb2924a608443b4876d0f2a1c6c09d8a290ef50a8e2678b391b4e0a8c3b289e90936033a3b2c2a3167219fc59d84cf268a157c6d3860f118a0bc49c08387071e2ccc59a8b2b1652) (ReplayFast.packedGroup 6 0x4c1638384131a4d4c0e8cf8611037e0b0297fd2631a0d4be660a8bb70b414bd61c88266a5bb4b749dc52ef8bfa17fc2ce8446a5db130c284914f0d314bae4a3838912814b8e679802ea5c30bc40348ee7036a1eb2793c435009a1eb26c6cd3d1dba36340a98f26a5bb0f5c59b52db89d21a42118cbb704614b662968428a5af10a4969c5f1018d345e2d08d168747424c0f483a31fb530ee61d85fca5a3009ca3193aa90f71c2c43d802e8a87150c34a50a5a7a6429265dccbb0b42309a966c57d0f094b2e31892c98722449264cc55d193119563138ccb0ca94aa631386558caa1a5284fc609213d06a60f081a8932707844c946258c4a4aa2961c1e113f52d262ed87ec88ab11545b34b2196922c842188b30a58306449a052b9996e4d0295ad109213543c634784ed0cce0c7284dc39706f942661e78b3687e3139c1f84def9cde3212681c983170a2ecc58586ef14052b7656e89888fdb340c3f68d569bdb37dc7e781651e1d317e8788c5f1bda104c84c4c5f8832102c6f743f19c1a0fc220bd09b082e317a84dd0991bda104484d51bf87d246fa94eccb71266205a20bc417081237ba90fd21f08e93f166c78fc51f854a1687080c2a07f17142e1903e877b199c1de487b90f610fa940cb0907122b4270dc2bf037e0e6a55bc3c5156d2e96a3682ba96a72d4c5c283c3078e2da25a9c3c5078e2d4a2aac5551c36156a56ecadd027a2e92381c6810e053f162068fc4a13f1a045fd4c5f9be6103484f48c98c6a232221fc43f18bd2e2e1e58b8aa4fb060c93f831c96b72ddc1e18b5aa19f0f141e38b4e9c93087472450b19382102c3a14ee5a6e600ac9e146e78dce00ac2264d4f8c92353a771d0e5043a1994a1a4ecd849e41e2681cd0302ca4ffa433c671244a4cd485845f19c0e219c2f890ce9ba7374c31e4a0f941e33ee3838d27081a392c0008ee303463b32513ccfb144e00ba771cee3081a3b9293dc6810b2e20da22dc09d08b540062c79000a4f315942b383eaa4ef04344a881b31aa549ae603810c8fdb1fb46b8508d8c1a16542de43239ae20c8c6e2502780ae0fba7fed26b16752dce71c8b729fd3158c23a4c49989217142e3908c989340cc2e1903c9563301c6244aad955a2ac26f0c5fd0bfe02443854dab84661d1a5edcbdb1bc236ac1278ffc97b7409c5ed8fe8a4e7015482243f180aa0fc2937c40d209d37ee20c8dfaa2c3014c87b86691846164c11350af81a6036472d4e1b88be3d5251eca3d07e12a965788aa49c1b00ac00c812e9c0b19c4087831122c1380e3388da705e235d26acce1b1ab237ee20690ae9b9f0a948844dcd9c3637342058dce9b9b373470185e51bf5373e7028e0d0bca373a70dce131baa179470d50cf90ce4be285bc663219d42be85b90af0bca419a935c97f0a362e6a92cd27f03060c7a922cd6d24b249121dec6650779496633285990b362dce59b831895772dcc09e8aba9697083c5a5524f822621c61e3887124f9438e18b831900a6438a84bd08d207a171c84b524b847a0d12923ccb914ad491626d8668a4871bfc1384c43a5860874621831ea40b1a0c902465f9a0e38cc41b400f8cbe1ffc1f185630c264e148f8804f001e51ac05a5235a3261ff47445231a8c226023d8c7b105a148b6047808b018a0b9415e46bf897e1afa913c64f09a53c4e7898a48a413023c04582be8d77184404786baa40b185433692d2a3fb1a0c96951f58fb638a4a2780ce8d83085436051f387c6378a1ffc3ff24c608743b890e5270a0fa471c51e385fa0a048edc455070547660668aeca3ab014c44850bda17a4b0a649c80719252a6e1088a9aa18f159c86351d18b1e20da8e1c1e113f142f685e831694730b6451c4dc98a664dca403cdc9100e0f5c71d5159a2b20bc456d8d6d16ce088450e51bf87ae38e28dcd0f5004146d609381211a0d3cd6119903499273cd40948dc900ae324a8d5d115244946a67b5812e8df719fc37d51a380d232fc18e519f8cfe37028cbc52d2125392693186150b72199472448db94f2236c4ce4e49a6a639228cac5312125401e33f8c0c9e473c8c3ff90070cbd1dc69388771065a19940ba475ba4c618549d08d130b7e0fa43ad518fa3fa27ca8c5c13d1731272e6d389ca87a7491c1e951898d0a4b4a45ec025117921460fb885083ff122c0ff4ab9a0ca2ae271bce37218b201c8624df9900e37e28c2c59b1539460e1a8922c9d7f1a2475f50658b2641926c0c0851b012a0625d8a8081b71a1c06d82be9273136c49c45cd8cea1732688c6851a211e8e33887a2934f19fc4d34af58cde2bd2169c2ff05a522f600b88bc90a3005c42841ff877207fa21ac60b086945768ae93fa80cf4bcc03351758c0e45d2473d22111cd0ffe93183fe8ee3498c3b850d3a8de09ea730d2f31cc138ee71d90d2988701546214e37900e38da8bfc019016201548f850f1a14237dc206909c85e7199c18882f29e7f3ccc22481371e7d3cbe5db8e3580aa0fca409c67f1e5d13861ef83cf24e219c48788e3509c2204a8bcc4b70a424dca556c3c715593cbe3fe8f2ea2ef166499a51738d06478c25f8b58a2df2bc49a04d0f8ce2369c687457180de15c428942f395020bcc59b86331c71458e25b8a01219936d634786870cd233cc6da5161a5d619a287fc56521fd456610c8878a18b04a46fe931f0442)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ae6168828f0cfe0d9c1788da70ce22b6c6b6805303f21aa4448866922c2164480a450d95e23dc428643ffa3b624ea191c3231bed0e8e4cc820f14050b4614782f11b4e19c41d182d1225e06442b08383221a1ae46ba8d7313b217e44b0924113c90b461478da70dea2f4c7118bd307fe0b445a2849d20a50b4616886f5074615748cf8be5042a0ffc14783671ada2e2467c81e917ce3f2c961898890d319fc5ac47618cfe30e237ac3ff0dea0a3c178836710d11bd61d183ff15ea2f9236cc55f0db10ffe1ff860d17a50ffe14783a317ca08741ff941f06ce45621ffc28f05e219c433f8da707462f9442785910cd10e8e14782f10ce20e8c897820b0ec20ffc61b8bd310fe401c73a8367029e14b40618cf9211e35b47a78b69021e2acc46c86f512c92da65b48bb308622f7261bc215051e12041788da70cfe19c4773818d005e1c2c60b826a87ff0a3c1ff83a290d710a44354761851e0bc41d1912f043a0ffe5e98f0901990e8e56e828f07fe2f4c33f8dff05e2476c61b8761062a0a9417891db27e214b40618cf920de40dc12883a299072dfc5e79255178130de1478bd307fe19fc6ff82f115ba4cfc480cf0917a50b4667c82d08c6f18dc2eb486b8306115606393010a52381a1ffc28f08aa21ac56e91e317120ffc2b4919e87ff0a3c1788add10d62f9418a845523c62e24338867f07fe3cbc67c852d01862f04480908497130bc46d3867102ea048c40943ff8ce2185410e858f07fe33cc5c44a5b94b63b6a435c455051e0bc456e91db10d647545f2c761051d21ae147886b0ec12b7649d828e90d70a3c8a482f10cfe19c42c782190cd232745788b668de3127472b44e185ca3fb222ac28f1b4e0d9c56d84e108aa087467c8ef5168a21aa002c37f000a1a6222ac28f06ce2b6c1788d6d23b607e4029889108aa189c37890d51b09138614783671ada30dc56d84e1043a2f9c67c8add1ea11386147836715b635b417891db00a622440fc845509c2181c6d3867f0ce2361484c8d6a89c307e40298da725ba3612147c4e1051e2c5637d8bd2962343dc641427d8d724caa0c7c561031e09f231ac635019d0ca617683cb06511cb6338821504360c3c6ba44e1851e1cb42708b0b8ac23782360c6c1005d2bee30591fc89c31cb414787b115f6324c270852d01860d9c67c8b7f17822d8c52583cb041e42148028f4902fd1386396828f02522bd427048b196fe2f045e78b9b264a22c257dc28f0e5a15846498bd31a724d32577d3bf17a525065f28bdc8f83455c3e040b9817247744a04a078c2247d24a0c04f1bf90c7e5758b1115de2bec585831f1629201e71b88071bf243141878ff28e5b2f4c60c8bfd051e2f4c37d8c9306ce281c67c872d128227a42258bcf16c62ebc2188acf1e6a2f224a0cb7f179e030c5e0858b1a062502649c28f06ce2f4c50388df1cf238ec396802d005600648838f750a66496467c83671bd240dc12b9092940f401c64942d18186281a147c28f05a22f4c60c8d309887445c1484bfd938a2f4a5d0c67f18892afe71a817f06391d6e10e875a9457199468e428f851e30645e943bd908e4492147cacf051e28ac1de839d1a610ef655f8b0707120ef255fc367188528ae1478bd3233e1574698472d847e1af4a1c43ffa4c60ffc10e836721790ef61de82ed17822dfc55f8b63079628ac2c4813b0f1e1c745fe85dd0e5a457a55fcabf15ab17745e44abf877a2dfc5b1932513521c7c5e482ed0b122ff491f872d895a1cb2503c367232d21ae1b38ffd23290ef61de8abf0ce62b521dec6750cee2e8218fc5dd140d0a3e1478d9f26990a3e1478bd3277e157c698400fa3e6003a147c67f0ce20a3c3338f3105ea0c7c43b8d9f17a60ef40a68313061e396c885839110aa207c43581d91c79396e980852919f23a621dec60d05ea507c4018e751c4e46fc1de4d9f851e367c5e9431f851e0c7c1889214863f0d9c18f428f9cb60d9c1478bd3242a125c67c85292602422459d8bc907f62e6a90accf9288627ec5258b63013a2b3c5e48233048239ea72dc367051e19fc5e98cf91bfe292c0f4944316c625fc4fd92c3013a396a3e0c20f0f824c3a8abd15724291f0676087c0a69b292c9a2cb07268a2f3a9a3c0f10941441e6839106a68b2f245a18bc0a24f0fec5864f09a3221f121d7c3af178134c64fd8b07175e2b3c6988bc89d3307a474c90371e123f240d389b5046627d25f2c5dd17c925064a08982875f292c5cd8b07175e2f3c4fd83af16c543ee5e38ec11491415e095892a9e6744fc9a64de1a33e2f4a681cacf17362c1c33b8d02865319dc19444e18fca44146f184e10a61345e3fe93c89577470c4be496595762592681cc09095a0bb45f64bb99c1a239468b4b9f8cfe449a5c4c2310b792d4e5048b1517722e243778986917f1b1c5e9445988b24c0445f8bc088b32d4c22c4b8b8a4212dc87d84ee92032e2c5b748bfa61e1e5c5bf876b22222e6a444cf3f182e3cca401c901103e21ac4188889100622fa5c2cde120ae18023eecb9f1306340c28c8b848fb31f643e98e3d0fb94cfe4728454a677031c29985f0a357130c8d5533592662232725ce4b28320002920c56103220e0c9eb82811ae925064a0894705da4902992cb6307962dfa987c5ad235a16245f25241928225644c2896d12ca19d42c484ad2481) (ReplayFast.packedGroup 6 0x1dc62af87608ebb165c9eb85438d1e2312270c52d05ba230c270401b875e05fc1478bd305de19fc338854300360e743ae8b1f17711d762a18bd302fe0ebc8cf88e50cfe19c40a286ef8dc62e0a00dd19f051e07a4177856917e2006c3778e290f891bbe3088c431db22e922a1c3af17a6150c24b852d02fe49fc3ae454382fe0ebc472828917a619c4377854302fe14b433f86712352011c3aed19109c1150e95485430d8d1bbe5e9860d075e0a3c177817f03d219c49df8569003616fc33f80551dea31e226fc6ef13310ebe5e9867f1bfe0a3c0bf8bd305de180c26f86710cfe22243ae83ae89bf04ac33f8671233e18445d284df18891d76338867f051e0bbc30188890256048c9df84df09d219a43b886b99006341a301c12b024619fc3388c4f0c0a1c2c1cd84df0cd113b633f85970c0619a2262c6150b1e49cc2de41458b2249cc0a243f383c251021dec08f0116031458e436b804a009c2d041a18ce230420bfc28f077a347c1de828f05de19fc33883f30cc61ae40bf81a10c2e0c7448081e917a613146ff839d018611640cc8d53156602ac43941a187e62f4c402817f17a6068424b849b00f9068633883f30cc62f4c27681a1098a0ef446a86b9018607a46a993451251068627683f302fe1ae40f484b9209a0dac0cc933d1ffa2d147ed8f191f46385c0d08165122513b61f98663077a2f4c46a817f0ce2003c3b0855f08b23dca262c67f121111660118027099105fe0bf8bd3100a0fca1d1c62b0c1a388473c417f87e6198c1de828f05de05fc89a831d07462f4c8cf85690e5a15040a086470d290e8e10a821b0cc612ec25c84bd1c4a43e4062857d094a23540a08cb90d2905fe35c83f30cc60ef45018aeb09da13145e988d50746082c0bf8adb08b10e8e5018aeb01860fcc33183bd0d722f4c46a81e90eba25041d189831252251c5a1898487474b0c5bf8ee91f56044c1d1475d818622c2276caeb14060fcc33184ab077a2f4c46a80c30fba2d4c2768bc90bba1d745bf4aeb94060fcc33183bd09722f4c46a83ae95bb0a3c177831c95b7472c2144a0387e6280c56d88df109d2b6e5e983f30cc64cda559c05b1225280e501856915dd280e35c83f3077a12ec25e90591406200c7134a038cc643c42dc4603a862152c30146b99fce0fcc29684bb09ae136425e86b9043608546e8919f21f2022c04880c51952129235cc3f30a5a12e4298866314062acc35c83ae95670ef41f9866311aa2f4a501c84b17a522fea37863490d7198c1778671047a299237ac23d13111ae624b8bd289db28b45b58b6d16862baa1f9c28f05de19fc33883f30d722f7c8c98fe709da44d410d8bd30c560e7450144ed851e1bd445f86b90ce20bbc5ef8fe7044e015c27646b9917e0fcc61086f50ce219fc14782ef0cd23f9c87b886b226a086c5e9839d0d722c445db849708a91ae62ce8c4f0c4e1ae4017486b844e18cc024805710d513860618bda87e722fc37a86710cfe0a3c1778669077a0fcc7f384e103d2030c5e992830d2e2acc89a821b233e1844603872f120234746a9808b00b61f4a559c28f07e60ef437a88bf1fce138406181e90ce20bbc5ef87c3044e052c0248d532881276670380c689db0bbc3388bdf13b2089a270c6710cfe0bbc8c98bdf226a441427784ed00ae0fbc347822714062404315945d09c203c415e4965a5ce15f4065887287e722fc37a86710cfe0a3c1778669077a3f9c87b896515b6086c5e9919f0c2215a4480854307e64b6422a45438c4e150c62849658cfe0a3c3388fe721ee22fc37a82ef0cd20ef488284ef09da2edc02b83ef0d1e1684113890112ca51745594901889e240222ac07b08a90fce5db83f3002e168256dcf49044e05fc4ecc04925ad22fe45f852c920309fc15e48bf877a0a3c177867f0ce23f9c87b88bf1bc613c43e8868f226a24040ba89d92326280c315929f1567395415e4a038d2a1ae44f2d0f90af9276633f828f0ce243dc29886f505de19a41de89d90b42009c94f82bd1dea39524ecc59d253e0af44428c511ca926261a492110d3125962ce8627214a3142480c8bf09e21a3c33f86711fce43dc37a8227002634bc33f828f0ce23d241778901162122fe33f86711fce43dc29886f509c60f7c6f082268deb19c433f828f05de19a49908595047a0a3c338867f05de19a437a88bf0b6608848e28429127717c459d48bf8d4601dc14782ef21ca46440c346f5851e0bbc87286710cfe19a42c8852d0a62003c1ee8de317a61274401887287ff25cc2188958877b0a3c1ff8ead071e0ef46538698877b0a3c17783ff071e44d455883491d9619fc33883bc87ff0a3c177831d03f20a441ff828f05de0c7415287c517a51ae6892819924d50ffe14782ef0cfe19c41ff8ecb071e3ab49f783490fea1aa62cb912d1af10ffe480915a85a307041bc9124851f0a3c1ff82f115ba0b441c181b71bc20a3c1ff82f105a22b741c181b70ce222fc06642d18d720ffc1478da705a22b7409282810d52047c0948dc91dea2f4a1ffc2d1051e0bc41ff84bf0aee1bd41c18cb70a250ffe14782f107fe1bd656e828f0dea0a0414282d11b4e19fc33891f917a627a48cf86111c52033c88d83670d522b6c10e88c523522366272850e8deb0a3c1788da70cfe19c435c838306ce2b6c6b6805323b603f450e84b922c1)) (q (ReplayFast.packedGroup 6 0x14bc01187a31cd2051c9728ef50a651e8e33f828f05de006c1188bd3100e472c29793bf0ac244d44b28699066e030c29680230c1a3bd488790cb0be249da297c01b17a64efc2b08231043a1ae435f828f04622f4c00d82190cfe201c17793530ce223d48838f7f0a5e060c49d475d862a086410e82ef0cfe19c47bf886b22c11afe04580c503da366235cc231051e006c177867f0ce21ae46d38ead1a3e3b2c1428287031a477c4ca8f7f1c3a0a848d98d1f071e0b4426f924c8d7308c400d8bd30df634e431385610d2a1f148dd8852863f44fc13e4231851e006c177831d04623ab468f8ecb036e06bc0da831f019a467c14782ef00360c741188ead035e06dc0da8d1f1d960c7c354c38f04cd0c7e6d38671050e26545a6423180360a3c177831d19fa19fc338831f04622f4c98187db233e184470d82db0ac20a445d08d1b077b27a40674231863e006c14782ef063a049408f867f0ce2182c11886fb0fb6189c8fe870b0bf619a41dc90a48463006c338831f15f6006c14782ef063a047c092831f077a1c2c35486710c1619fc11889951aee0a0c5a38b848d530a3c177801b063e0c74092811f25fe4cdc5e9431f80360a3c177831d024a33f433f86710d722f4c37d86bf1e5e1aa41b5831f0ac22fc481280cf093a115218fca4b16c60c7c5e78baf0f822f02354c6710cfe0a3c177866909562f4c35f801b19fa1bec35c831d021e237c262c4c50d511afe00d828f05de0c74092811f266e237c68346b9803619c45e986fb1a7215849544231851e006c1778cfd0a5a0c74092811f0cfe19c4118845523d210a20bfc0c501964a1c0bf46ab976e2c42354cbc1264a320a32acff31bc513b62cb8c2509d9180e99081a0851735cc3d141379a0e35d200dc28f05de006c09b838f1d5a347c5e986970d32477c2bb830a826f006c14782ef026e0a2c5e9869719460cd432a8603233e184418b821b0d5204bc01188c48d5312dc46c4603851e006c09b828b0caa180c8b88137051e0a2c5e98697066a31a232ac28f026e0a2c5e98697066a44d2301c2ef0cfe19c42c791d1208a49cc11093328bdb19fc89286990a06211a145c1370fae2f4a101c08b17060ef20bfd0e7030d04de09b914702fe04dc56e88e5047905fe09b801b051e0bbc33f8837040608f209bc01b051e0bbc33f817f17a627a409b8315068a051c8718837096e37fc0fe860305220a2c308821d06d638a42f682bc85170c54029867122c20516062937521ce099209bc17f051605145e9867f0ce204dc8d48013008e0154215cef5267504de0bf828b051e006c5e9813711d614cc99b932f275242a209bc17f051638340a2801b17a604dc4f48449277e3b842b4428b828a2f4c0bf801b0cfe19c425b812b17420a2c30890c317490a2e00d828f17a627a40a282ef0cfe20dc145836b019e03c40a2828f00360bbc33f883705160dac5e9828b03d225fc961842b098b3bd45a2442b9f7e3ee41228fac85170a3c00d8145193205fc095812305de19fc41b8f230d710516147801b17a627a40bf82ef0cfe19c44ca8c4f0c4e332c06786950ad60a2c47281450f8a0b6c1448c510856292c5e08bc90d563b02145c2ef106e167c59b4255898a1c2a0bfc01b051e0bbc338817f04aa439418e821b042a2f4c8cf86550d7e15a414580271ee50a2e46f828a8cab19548d5875d184e32ec354475d8a661bd624b85688cab26546278ccb051516a60c192d2851719fc0178d3b1aed09565e9825505164d3226fcd0925da0d22145c01b0ce21d7432a425580360a3c12a86bf1fce237c1454255851e2f4c7f391b70416006c0bf82ef0cfe19c428a87bf0f863d240ca8255162212fc28186950c361bd45e08b53160e296c5d7827509bd095600d86710caa3d74313825518a2235434a842b0b0e15ac5e085a90d572dfc5d7878f095e1aaa3dfcfe700362f4c147817f05de19c430685330f7e309c2bb8b9f19ce1aa23dfc28f00360a2ca37849710051d766278f728deb2b545e046ef884216fa26fca251466137c49446bf8aee1afc81491348d5315dc9a1928d032a5202145c67f1efe34ec4c8417f80360a3c177867f0ce220dc64c84b702fe44d4872831d03fa34ec145919f1bfe1aa48668bb71d2a23d4588808f18a11aa64f4867f106e07f425b85210dea0cdc28984a10d260b6c59f428b851e006c177867f106e0c740fe86710d5214841458897261a23d2354c2ef063a05d487284b7193219fc41b8671219a2edc588819915b234ac262c0c505ca1efa0bfc01b096e326414782ef0cfe20dc338817f03322b647f381fd098a089c7a48b110c661952262c9e9051e19fc86e8c891efe0ebe06284a082ff006c25b828f05de19fc41b8fe703fa05fc113863300ae4334145c521093d05fe00d90dd1912127a00dc6710cfe0a3c0bf801b1b4e0bbc7658c4d071e3ab49f7834904722cdc1a183151a3e0ebc14584c501fa00bc02a804709c314b4061842913b10ebe33f86a8803705fc14782ef0cfe19c45e9801b00a60c541d7812f208a438c01181012002068471189dc875f0c5402982ef0cfe19c40918dff2622180c8a381f711124a0c62689e480370a3c5e9817f05de0ebc472801b047a1a5c19a8316803705fc1d788e517a6006c2e98597026e1384377919e89c305fc33885d32506138406292e70eba) (q (ReplayFast.packedGroup 6 0xd9c490860d016a303c2b28a4e82e348bc43640b582e202d4486923d122214aa1c2c071070a1fb2488c67109c646fc1eb83e907c613647f986691cca01a46838f55029e4ddc647810c9217374c488890a924305c499e89211c924bec40382df264e443c11f8bb3030d2f6e9178f6c924305c448689211cca0c3c7f9852a924305c4486923d124214aa0b8c171218a0cb6295890c82e305c419680b5121a314c3518221061e2f547db86631a0e14ac6f1814f021a4ad40cc4921801e127a48bce2509dd243688e8366816b0d9c12080b522390cb6872821d0cca0cb205acbdd016a05c618a93cd265e127a05acbdd17b6053c351821d044214ac40388a503d202d424f8e7302e22f7c40d8dd312422434488c917224e24425efc1e917712f765ed852b0eb646fc1f18ff3093e39cc0b8818697b749fc0c1933d0d452ee66c687ed0c7a2124134825102a235725d9c6711d711dfe3bf8fca92a327544a88bf714d52e7e02e80631bcd2e2656b8a56970b43b49668b6d89121a525b5c4890c7d2da617d911896bb0f8c9e64b5b99ca2c425acd03308fe40e24c8d13500a60864599899094a30b645284b5387ba174c2db4b4d8c2e02cc2b3936a80b7392c02d84090e0d2cce33686630cba164c35c4b2d9a2600bc10f8ab88d7338cc35c802e964f185410f83e90b7d16f630a8595042e16f24b2c66b12c92c7625193312576015c9ee4b159c663fca585cfe10ba52bee0f089ea95df16dc2dc80571aed2bae11e8d1b0e9d0f561ea83e71c652b7603c824695b7048c82b49ad935a04dc1ad4a339466045c4cc49ff847227fa56cc211041e284a56ad14726212ace853925c86b70d6c1ab892e953b487c24f491f841e084448f4a9b83022a1a54ac2fb21652a0663b8a8094cb305c22649398a4224e4501c12707be4c7a4ffc66b09a7198c3338a64860f0c1c26949e585ee33a2354c9890d5127761028ba493b3157425c8bf11d55262617b838f19d1261617b923485171a0c145498394e630d42ea49658cfe15ca4a3c6810c1635bc6634941871e3d6249dc08f1a4124e66eb8e66925306341c148fd8842424a222c56116ba111221cc4b90af210e2478d1c9227d23662b381c3273a1f42458c57911e12226611886b805a448a352ccb702920bfc1bf46099d0217247514441a1421724823443f8c120a143d680b1015610fc0458e31198618d421d85fe846f157c352844104d62a54331823690274ddc64242fd85fa204a118c231271d134e1e584d2800b0e3c17b8f41000a4332429c01b15210d6608a8358904f19ac9ad48138b3e27fa1a6c34d153512ee17790d884c3098400d41ff8cc607fa21fc59d087d0a6625d829890231a046e14805824224e2401c6151ff11dee3bd81988ffb1a0447e47dd8c0a351a222c7a3088908de5938237104d10be0cf842e886b0be467f417f802605fa1fbc3f70d3109f621a827d1e4e005400c8de30f8a19940cb8ee68f8b09ac6b284468f83184432547bfa19e2d6a3d1c08d0122155a3aec6830fca12e474446c59b2e406235fd2e71a191ae60a389dc8cbf0bdc599837e846301341184619993215dc6ad46038cd231642fd45d38cc646d498f45a987d20f5c32f434798020d1a2a1c3dd266514be244864089c3185497444c5822e1864915445981d20b0222ac62711c110ae30a82c0867731dc79f430b90220d541fd8862851f15a4202427d886a01443d6423185222e92104c30b06fd06fe33285930b2a43420c7cefb1a96092477841458d02345209bc01b17ad01161b3831a803719c433f828f05de006c02281371b4e0e3c7568d1f031a051424082811c9e1ff44098a27176e14b4a1b92d723962cb4177831d11864b9c92f4145871e4c2c066413780362c5400d8137161604dc022801b028a2f4c4f492830c220cec8fa82150522237c30889e91a8638a451b4145826e01145e992830afa032c7114137808a0a3c00d81450ac2063c963813717a606fc1048125115622dc2e942098ac24b1c5f880cf250619fc13e854d034203bc82041bf8d2e0bbc18b831d066a22ac2e9413785de19fc33893532642163c09b884f041228c48c2414591be011400d828f05de19c40a2917717a618ac0df88ab153a38720dfc045028a06fc5e9801b1fce150c18f41bf851e011400d82ef0cfe005408f84c30c063f9a0a2c04517a625949414045851e006c177867f0ce208c435c80451b4e0e3c7568d1f1d9606348ef81f91efe23d435489891dea16a2022c01b162a1ae4118828f00360bbc33f867117a6451c022811f02520c541a2931113d20514797842b042a467c3088291037e24049e88e2906d642ac96b442b808a006c094867f028a08c45e98125021e1ae411381a1004a12ac2624145851e08c48a38045062a006c092811f043a05143ae4045851e006c11886b917a619fc338852f008a008c00a8f5b0f86401c3628ef508a90116297828f003608c435c8bd305de19c4022868f0ac21594215821b042a0a44480845913d244fc9848e29146e033a22cc67f0a5a116461692d688b319fc270866908b23bd2270c36b1de910ae00d80450aca1584297828f04621ae45e982ef1e922afc35f842b089e1a846cc40458a5e0a3c00d82310d722f4c177867f0ce2467c18f8f4915ea2c4455f8045097e1382297c01b051e2f4c33f8671100e) (ReplayFast.packedGroup 6 0x35d40fc8c3a83f718346678c530d4a108424292a5045a1d6404884850c1a333c2c88e6518a64a941d9805704be11146298e6500ae164434081fa84bf213c12f41fb8a8e38c40fd45478cda4d7c33441fb83f62842222c6a50c1a333c6298421223a39941168485254a127422285911096108c02b83b3012219b42a386d31d2a35cc6ba8d5f04be1d943068e6511c2191c15e88448ecb21d48dd864a8da739940fb81f904322384323836504c9151e1d985910d0202443368cf31c4e4682222c05723ba151c10b84448d4b18346678c53090a19b434085911cca4a9440a84b9045a1a9440b46c78d8e1b4c70582511b791b4e134824f209d1b1e83d8ddd04ae408a352c66921ee042474a422d8d4a08b43c08bd68d4b024477a46a3a0161a8c134825720411a8e6ec82511b7108b630686a3045a189c869864a8d4718347f88449257a123434d465b8e9e211c1988dc68b33018c0448479233905768f486c70b321d940ae825d04a247a48e58fe506721a8a2cccc8b0eca05743bd90df04fe166419c86d30d4a092c32d477b991641cc0b491e91e011d960ae85d106cd05764d68c8b210205a40ae8f051e9a03ac3cd46d3a08605a477d46c79e1e05a464590a28d8b07240e280fd27d51a9680481691de11a8e77881511e6d196e85181691e1d1746645911c8b3316640a8815d1e19166675d81691ea5160e7de82511f65145e1ae8f9a88ff015c028938e88331a140c58984816b02d40478ef4816b02d48db80cd163e2f5a05ac08f0cd6106430691b70d0a21fc06681630b22314c3a990cb1c9a450c1f68c57228a0bc441380b50cf5106623f8224817302e420584191b2511fe23f92d503f20a2433580cd10fe1814801447f9122014c28093f1009e012402b80f101de44248db81c106f21a9436588491772254c230c3a118bd105e773866504d50fc60c891fd0cb60e0a1d7c7651a7d0e166a782c0865b013c94f847123f90c2e1bb9198801b1b4c39f84fd08fe003427c42e59a3643da0d0c45f08c104ae3388bb7157d016e02d812b0d0a19fc32e839300de17442ea848d28764882095c36700b604ac0d0830b100e163c1c282e4861704ac1b381a100b60cb418593a5075e015c4a68227116e07f42ea43afa63e198c1c2430b9b8e33f2159c2b305bd06861b3805b06160e14331858f0b320cb41d7805707de430c0d043af82560d9c02d830b070a198c19684f10d1e1f441d7828d093d0ebe095830b03d2060c02d91490bae2b5c0a78bb913010e1685b8184861704ac02d82f39b8e0c72172c6a3257622f411d412b825604a419642ada7e2426a095d27f062a0d9c09580250026008c097823b223a1394156818682570c54188805b121a14ac938812b1a2d02e67e884131b21016e02d866124fa1a1433f83930eae0c2c4f8405b80b602e49d2831502fe079606293750fb60b9205cc05b1b4e0e44011814d002601ec012823f001603140f280b9062a016c06282f305ca05fa179c36700b6369c012823f002601ec1798789063f032c1d742f3818a07941c88023029a002c009812f01731fb43ec405b86ce02d41f880b9062a016c9b3832d181a159453d87c31bc637d418f405b81720c54187836707e202d402d8ab1065a0e1417980c703d21e240c186bd253e218c5dc890a870b3b2457a42f38f120bcc338934122de065c3bd90f7030a00ac2d088851c290bce150909a80b702e418a830f07e202d41b3867100b60bcc02b8bb7185a1e241f742f3830614ac3c48de303d221745ec405b81720c3c1b383f1016a19c402d91a70f120dc460a88f480b702e418a818306ce0fc405a82f30f12441427784bd03d2066c5ec929f1242016c44683931386105a179c0b9062a060c05a85170be207a4063835507263f346f98f0d02ca253a05cc36707e202d4338832d05e64d9c6fe8129181a159493886c7182a01a479980b917e221b45f440b98aca04a41c281c90172014444386c4870b48bc2c18dee85e726341968bdd06ce0fc405a8671121a2d6c034885909c6336c26c8dc11e622764179845d093621cc0a788130ce23cc41c2877b02190e1603481950709276666d8371029a06541c2880d13b22484446438593020e4c0f487ed260a270c1c2485996b601a40f4832d17ba0fc405a8de310ba1f4412084bd029a21645a4c18710c7191c52b485980d207a442c485d9242053c44688598726317c42c8863169221725adc90d065a0fc433884e509b619247988186947b305c7aa4921a5ce404246cc52b0be10fc605a836707e223644908057129a28f411381fd17ca44724a6c30f0ce208542b98dac92430fc405a88d906ce248418e911d17be14aa490c671062204a445148d987e219c44908183062a2f742f8852b093e25848d988d8924337f419643f1816a19c449083f100ae0c3c61683f1061e248402b80b5281619c44a682151c4a2d6c610849e929b0d9c338894c97cb13640c2494d80ae46c460843f1816a2f744a68921267a0fc45f288bd047e145c295901297cb0c745efc2f3093d0fc61b383f122392d6e2718bb716b52f7605a8bd9818e2cf2490c90d124214aa5c2cc17088d25362ef85e117b1248605a89212816378c5ea849f213e2e12490c9211bc601a44a68bd49243243433884db09ca1a443388f3124fe127c8ff81869223113c22c807c816b)))) (q (q (ReplayFast.packedGroup 6 0x4cc2428704826740d40b9842300ea03ec210903700aa101c0999285206636dc01984f50976067418b8e7b10fa0992189c4f51af905ce33d817285c320ec60742cd8066486c81d42b1862631720b9c17300ea14ca0b9d03700ea43847ba411b918636da03ac2d7023601d481881730942404424482b118fe49b434a8b3c856340e48199037081213dc5aa8b2882e701d40c490352062046c01981731cf6114c4ab41738066046c0c4903500ea0ac48b582cd02e60b8481b8cad195e1b8c27584d326be355479e42e192aa259a166c40720620eb426584f51e821b8c73d803f08a60f3439c873f199a40ca0b9d03702e6438401982d7163e12944b6848720720b1e27b9032856301d48188189023631fc2938db72076098c7f18173058e314c15842c7a06a00cc6568959130e114c2188e7b12e632142bc832c856340ec58f8c9d17cd05ce019898080eb40ec03a848500160b5c067407582360b5c819903507620ac481d84231b6e101c2739037099600cc0b984a5090e122481c903d09ee224c03a417382e6191c13242b182360b5c27384a1091205ce81d90e10bae31245e4411ba066046c81b84cb00660ac48188a0522d610241d584b7113205cc81c84910af90ac608d9037099600cc23683d908ba0f8c73d9035076201dc6db84110562031c44c84f526ee40e2158c4110339077e60f8f7a833b216c64d411b88a2132c0198c7f09ce36dc8188039023640cc9368e110e621ad464d86d71cf5046e8188c7f1b6e3ec4933811a82e740cc2048b2909ee43b481c411b81b200e4019807320661abc39d8e10813f14cc2b284f2806700cc03ecfb105ae07b201ec7cb111100ce16b80331b6e00f479e815111863be201ec0331b6e00f477c816900bb40dc21382d700f900f60198db705ae1e6a019c11b00d6077c0b99037138e2d6401e903903a2059477c89a101f6036402e82d7195a32bc0a584f50a0a42ac0198e7b01160134683809f216a14844448adc813f022c8198cad195e0c5c87b82a118220ac447a9017203e40c4936809f1aa100ce6578cad01f6052c85585051ef640e406c803303460b1c7bd8317033a002c81d42c7806603ec16b887f20621adc7599034833b32b465790f7184623d41dd90310d6e40d208dc06b03be05cc81b89c716b200f481c81d102ca3be44d080fb01b2017416b808d27de2b4c27a819d1cf6020c08d819f1ee246f429a90170ade0b3c619903c833b02340da81ef019e15d405b411ba7de141427a8cb7206603ec0358033031240d408d887f05c240c466684531ebd046e27a808d206632b4657831721ee014c7bf88f5182240c49368293023630f20c4c2d71d6500f603581df02e640dc4e381651df2268407d82d706da39ec1638321067a0bdc17c82ef10fe40c4170903316b200f47bd915119564fbc7598ba2807b00cc81c81d101b2068c35b803d2069027e8cd8c3c807b02440be902f006640e402e803d013e405c1668188813f020c144819d052640f404f82d523490b8607d887f24d10b1e03581df138500f67bd902f20720b1c818805509ce04cc18982f11c723f8c1d483b3007a0ff481a90170e8214dc65f92510bc610da163cf7b205e00cc041903900ba0b5c35b8c3d206a1d048cd91af11fe467404f9017058e0b54149901f207a1964170436d80d6077c0b99037138e40e40e881651df2036402e880483130db4042856d03112016026808b0cca271c4d080fb195a32bc4e18909067a0bdc17c82ef117e13d48179293025a04cc1d4903316b23dec2738805010a49b41fe919b11fe467480b82d5033a40f24e3cfb1138e36da4f8cdb72066104c81d49c79342059428389c693b30de480b49c7a77a3be216bc0eb1b6e03c416b901e93873ec46db89a102ca47e477c489b9b4a08ea352c1bf266d18c600d8631113644943528390933b19ac4b0428b8cd60d741778c69226a014c1458145097e2b52145c35d05de1a0c3359235051645cc4ff498583220bc45c78e0292a74ae4289494d9de6355c1248efc917f38cc1a0463f8c7e22fc31d494b8cba18542db845d01b9251e33683db81660f6c75f857287b7159c3368703128e48bc1ed866d0ae6419491043db81de0f6a4a3c5670c2a431ca3b93d5227a4194037922f242d0f6e5fa83db094d17fe6ca91670bfd235633286cb06ea2352490c44f030d242e3b5922691b7236c4ce8a7914c5236e46d89c70222252a45ec0330076355a3ddc843062a2ee20f1c0d503c51ade1d684530f761adc0504891890e033a443c6630cca043243fc4e7273121762af8c0490b3184415d484783d203341c84827802e318a2bfc5350afd20560d18e9a902728cc50c47dba082088a3abc757152e084450c45318a62212c2964757952e294a1aac0190d0a19fc03d83551d620064015802d1b2e42c44f84355803201ec33f868522960d543ab47d9804e371c513477b8cda40b2392cb192672016c39243b78aca0eda3b2c67b0035026616c80988cbf344c11e865e8a8f4d642a347598cda1a1477b82f718f10f9e2c79065218251e41f385d527ba362204cc20d01311b4e1c791248d4b0d742cb86810ce244d46b089470f5e014c971454780b619ea222c0131b41097e1fd86c6845b087c10b802e83f718346678c53090a4a9435281fb18a6399402b866d01221644491849d0c1a) (q (ReplayFast.packedGroup 6 0x6262ee85c11702278400d87af04822ad44ae81e9263607847dc417380d210fc9708f268237231412040ed92ba2dc455a813d01a7053c7a340a1924e0834498407393a62f3c5258b0701322a42022c07301a626b4006867925762f242e3804504ae379a039c0a11dea01cc069804504ca02840768d1312d603c438240ed8142034c54a92bb00ba03b410f8b33125903b6069804505be0992039c0d3135a011413289bd257601740508991152a19e42d88345125a248c17c8435044603b434780530fb61fec03940a1808a034c95d89ad0236003413280a128de034c95d8cb882370244005946f011e23bc1328cb918b5034e02e804509ea101c0fb811b0b8218e419089ad173e05cc046808f011602440058e9b1bd64184848908b1f32034c9fc84790e8a466c87e929b1ea20cfc84181d511fd05ce336811b0b1e01740fb8639008a26b44de8e690cf238b42518bd28237451c02ec05d0cf22f5a02ec11b266e165499880450cf2006c11e805c825f006c1af411b8cf22f4a07bce89254103563a7818680bb0da412340458cf2472c022805d011e022c05f8615057d02fe005808b011e47840ed883080bb108c02e91cb1cca19e433685bb0b7e4ccc95f86630cba19942c985950d1e1feca13836906ce011c70e801b0ef6051c50e874f16ce02de1ca834880bb26b48e5805d084616ec99985950479017602291cb1cca19e495d805d03ae4afc16f824c80bb2f24064863b016d01168e586790cda4cbc99b933107c21094331865d0cca4b9402e8d07275203ec0228f3106ca439c074824c80bb472c306802300b901f65e48adf00f902de00680a1a492425a03ecb87210501de56f8fc080eb42b47578453217101ce34f8f0a80bb16fc2dc83e103ae031468340398b063f3a006c00d00f900ce24792a6803b0de4148400d837607440c4903500723be4019807520620104006805d003a101c2138db72066036403986b10b31007603a9031031240d401c8ef9003a39ec229881d235e01dc819401d80ba01d4819801d119649b200ec00d00723be403a9031008206ec0e88189206a00cc06a859923361ac40398ccd003a36da03bc00d031240d40dd847b03a2022403180d5240d017681b805d0eee00e477c81bb00ea40c42668033058e028428f405d80ea40c40dd873f0339003603b800d1b6e40cc00ec1bb09ee0172006c0bf00723be403a90310082062481a81bb08f600cc05b840700e61ab48198cc5001a3cf408d903b203e002c00e8c48816f01d4818926700ea40c40dd9033006600e477c8041017e01cc3568189206a11ec16b8cc5001a170479e811b203e04bc244864716d618fc0634077817e00e477c8075206201040c49035006601dc6db903324da05ca03bc189206a01d481883ad037600e477c803300ee101c2139033071a40da03bc0771e7a06ec2b5818900723be405b80f301ee3dec0ef915119562e8c0a540b780ee3cf408d901f016e405c1678ad7207902de03b8f3d0236407c03a90310376062481a80391df200cc56b903d2066068405b9037119639ec229903b103a33543d441a180723be40cf81a718ce39ea08dc2d705860b2480b903d011e30ca03bc075206200e477c81bb1e5601dc6db811b1cf64a4401c8ef901ea062481a847b0066101c0d0903280ef43f435980bf00ea0b34818407580ea01dc4f841df811a0b5c0678489207a0b5416789d9205d01d60ef80750376074401c8ef9006600d406c80730df21aca0efc0391df2067c0d38cdb1cf506ee0dd903881ab035406c8e7b252236da0ddc2d7090e40ec00580ce835f17dc8ad41a38a6a485a0d0c4f909fa1b6c3a48c3c833b3234819417390b601ca099c01d0bf504be624903a8237073401c8ef9034e00cc79591870dee078a061c53521a902de64693551805028620a903a80eb01dc6db4039995a32bc01c81a1207600e424282d7094a02dc73d80a1033e04cc8188173080e00cc81983ab00ea40dc63f8db719361ef435682930e7e463481e8647203e0a6c14b8fe3016a405a03ac13302e600e424282d70a2a10a4870879b00ea50ac287407580ea030a05bc039090a06ba050c03905ae028423180b681430b5c08d8e7b025e05cc203803319361ab481d873f00d604cc81882650142191c81e87a92065028607e8f7b02e6101c0198c9b0d5e46bc0698133206200fc01c848505ae129422880a10346079c7d8412f80d601d4097403980ea0b5c0ce80fb0f3600e4097c1df025d00e6099903105ae06743cd8db7007240d40b984070066067c0dd8e7b1936034c2298c6083770674189903701f6484481c9035206611e481d82d70f3636dc099903100661b8c0dd81b51f623dec2ab80d90a6e331462482650c8e25c2189c2d7033a1e6c0998515085205ca0d7c04d08e21b8c6568caf0d21067679e9035033a40dc0d7804703bf014c123419d82e6101c0198c7f1b6e40cc189819d199a39ec3a28265048e43f40ef8962862701d418941af835e13d428a8075250906be79e9035026640c40b98407006640cc66687410e8a46bc87e8c1f1ef60cb40cf81af036a3ec473d803f01aa3c0a196c03302e6101c8198ccd0e8a43f460f8f7b00ea2872099c173080e00cc2108423206e36dc81981331e7a13ec0c49035033a333473d874519b643f40efc1b503bd04ce81d800b05ae) (ReplayFast.packedGroup 6 0x17841fe43ff8cf244ec5798189136625121fecaa1289a2c0c1eccb07101a2c221e6cb070b16062488e851505862c4c570867915e50eee41e8510875b0e3458243aba8ee288a161c67b0b46101c4a2866b03121474161911d03120f1c4a283ab00e217846d7915320190eae0c483c70a2a26b44a283ab14be2e5c9b643ab83120f1c28a894510c201c42f0820f14460eac1798631021e21c458143aba5020e4c84e91531bed0b0e5708aff03120f1c4d689450416060c1848a5f061e01c42f08743234e3802126caf30c1a4d6452f894507564ba4126820b07320b0c58e43aba6b2297c4a2911d15e618341cd913b0732082c377439b96022514579860d15c23e0c83e439986b2062219dc189041619e488e867b15c214544a28183135a0e641ae8a5f022a31b41df83c309460cec57443998cf22b844a2807103062a841c68b010d7a36c21c6c60d0c3d0cee4a280711602177c19d835d15421af46d9433b928a062452f81151aae04c4029889f128e2fe2161c33b0ac60b0a19dc21d26de44ec570860d2742087410f88611c6625140c1911d00e20e343419205067619521c6cae927422c0c57b844d0862384c51085df20fe2c021a9c35321850dbe28e894486a719fc584426f95422c042c485df04de1e445828d451db616ac5748b03078e1a040768789160d09be1a985df04661bfc137807112890db63048eae80830da4925403b8076010469943519fae3f4c2068d9a868b18d439b415b8a4e056c5d787e51dea149c5e9415b8a4e2f4c24b815b0a6a0db4290852717362f3c258834517820dbc567838d15220d445eb87dd1792162452e871123061d2c4fd900714950e36293813686df149c1b7813715210dbe29383451782148429a8bd70fba29145e48d49160d056e1b685210a4e2d8c5cd843109620e341b78acf026e2a445eb815b0c3618ac36885e7179215ac3d0867324be1ed41758b0682b7449434a8387071e15ac58390bf05d6056c3c189fb0e56401c9a48a4a86df2f5c00d836f15210e3629385870b16212c5e0436f85d20d4433b84b108621de463887b70c3615ac38f87b90d350db6293897e86cb18345a941e783ce46e21a2c59110950d061b48940867f12941cc9322867b19ec11e8241066a36943038266865b497c1c782f7064e0d244768880864f39341c782f709be2024083895e862707a43af8fd685af236c31e42d5941227bc21889da859f0ffc4c342cda3de16e2164cf99102a3f2a104c2f704110b1e2c692888587252c202429f8d0a0e6a14dc0cb0c810a5e4ea8ae314d6471c598424da69648ca0f3c1e70c1e157c341839b049a48dc112424d849a1ff41268297049a183c99b85bf0cc622a466e4299949e0da214bc193011a2ae2136cbf304f6192a126cf730c1e157c12640a1923e028212cd3ef11da327a126c0130fca4b42117c2991e0d07de1b4834083c7124c0f141e78abe1a0c91b839d0d763dca0f1c49b1c55077ea40856883bb4a4436241d58cf2447428a8a89031220e453f83cb24a61da454981d50f2a2a3409d8c2f1516388c3cf41d59526203454741d19a3238aa0ddc025011e004c048822b0c1618020d3d42b0a150676a3b8bd483132dfc07681bb16fa07445bc818916ee06745178d130c2a223c11e8b81034239cc7c1862f034d07460ce8a2f03122ddc30a888f03a22df20d3ce2903a906260d382110b462c8c2f08b7d170206745178b7f223a14ac591888f1ee627a41f587bf1c52077480640ed911e06745178b7d0c2207440ef8b77156a06745178b7903121c7c389834d01d906265bc81df16ee2df455a819d145e078c076ca7501da06220f1c19d145e2de412c8aed0bba0d4c17482112652079c5bd83871702235467441df83c6077c07641e796f24c6c19341e396fa06745178611156a0d4c974931b048200341af8b7f033a28bc88e932f1c9225748a989e103d207844168fb883bb07740efc19d145e223c5be861103a107760d381dd12ba2de459181830bbe01c48a38dc483bb069c5c08183045e2de40eac95d164601c42ef8b7f111e44746f2852b16fa27a47b9886d074a2122076cab506a61af498d800d16f20674517835f043a086c5bb85dd03aa2dfc33c80ec83ab2de45bb85dd12ba2c8c03d80711b8907464628b80834f06845be419d834e2ad40e88aed05da2dfc0ea8b7716fa2e044068b7b0b1606741b741d597022df40d38ab503a22bb4176888f101a39e47398b7b16f2186c2c6836e83a32dfc5be81a7156a0a4c44782d903a218340ea8b81101a231412080cd263640ac4f0911f1f7207844ae41d596fa07443068b81111e06844628b230bbe2de20e8cb7d16ee07442f081a1164507465bb820f16fa0b640d38ab5052607445bc81d50f3248a45c0880d16f507561078b7d05b2069c55a835305261cd4380870f0e3609b414f8a29045e09cc53a85110e1203344ae838703ba27820e8d37b1361069e5be81a716f62dfc4068b80834f2dfc0d389ad013206ee9ac8a74834f2df42f1829323b22bb416c8b8113c225740f081e9111e0684130838f224a2c8c53a81311cae01c4088840301d235020d0c88f1de906262c485dd03122bb45c08b7f0f5e2ad41a983890b9a067630d92c88313177433885c103124b845bd8b81003625941308241169e2ad498d8b7d10be2dd497e843120a1))) (q (ReplayFast.packedGroup 6 0x6c1ae867f266a0ff41ff85e1231e02e21ffc7ed12250ff63068219044216dc4438d071faa1fb43e943d980361d940c1830f062a0d7433f894f018e4474306821904424cd43f685b7110e3f52184c30906064a5a184c3090a4e14940c4893d06b22af2184caa90a2a24f44d683d90a460c240c443d9935a2aa42958ad107b22abc1e288fb01a637d456643d9933a034c5cb91d324ca1c5c5658795259645ec56443cda0ca21aa1ddc0250026088a1d6d125072219ac671868f1d6906163038591059a3994340866d030a087410c84c30982432c688887a87570844186862112161c621cec21d0f5d0e6e10893b6873332749f884ec86e74e9477a435181720d421abcf9d1ce9079e0f38fee81330d5c04c403b806a00ea158c0ff05610dbe2cd8ae486a7199c26f433b8cde1d72195c52122c50c4e342858f0cda185468982cd1a22289c17b87d8860f0d74400805a84f341dc59f4277854a14bc325427596be2b3a0eac4e307d506062b1843928e6033a04eca8f013a18440c08a8b107223145494181907206042ef832b151d0606549818104ee2a3a0c0ca91151e20345468a6d151e027430888390302514c8d9892f1dea299c7c180711c26366c3af8431240a2a0a0c0ca8d0b1a29b45488a8f151206040c485390b4e0f2c54187970ed607545338679223a29fc28a911083ab062404e8611080e4f544978d37249e268a0c0ca91151e0274803913b0ebe299c0f481810c3229fc1fd831283032a345368a8325fa10c47ec40bb8cda19fc2c886270c0502765478a91013a2034549409d951e2a3404e8a8b0176034c41c81d503022a220eaca1515220b642d18b4b0bc2299c24b913b03aa29b20c0ce79152502ee04e8a8b15262a4434b838f26dd027613c8a8915261834548818104ea033405d8a670bbe02744008189026224bc7c18477273d02765338a1514da268c04e8a7f07f6383c75140bb942a29b44d1809d152244ec4978189026211dc000849d017509d654888391ce6186c546858d142a034c8ad82750bd21e943c9830714fe0c6c195cef514cd0c6e33985ca860f183433c8a67125e3e0c2ef80711ba90606548911d0a2a20e4739861b0c1a2a342c68a150302125c53385df060e034c8ad82750bd2419c3d283fb0ece29fc20093911f0610346ea4307907239cc317911d0b82060433d867f0cd60d7c92f857d0a061d3c196427984ee29b413c80d3019a268c546858d142a177429d4279951a2d0c50a427790723dca138c3d124e9060633d885d223a322c497860f107223145458a7f20fa31ea04dc4b71271025e21881812272220c8eb81cf0e2e1c4438c87a122421c8c37990c90a7a0dcc0d6864f096612d413b82790136025c2f3848322d109bea3d8994849b329ca34420f9016496c9a441bf8fda0cdc6f6409f813e07a203acf1b1d5e3f7c7b080750d9103b68328b2c81a72c1458380ed049a083c52f81bf0cf20eec1c6913b15e62c0c57f89450312034c1088115095a0c1c57440ed837e2c045838679049a083c52f8b0701da2512126cb05041e297c0df826f160e19e4579824d128a0e641088afe84df06fc89d8b06841f06fc4d6826f154209c457f8b07160a19e40698af315d219dc1078b01223a0eec89d8515160625140c49253079a162c09e83cb095a1da43b187950e3a1dbc2d684ff049615ac19292832501083e58280d315d206fc33c8af30b8216242ee820f03122c4c28c894484e32c1c1388a2305b209bc55081bf10c20eb433c8b0115e608cc5828241128a04f433c814f2366125479d8f250722240c1d08df084e306fc30a821d1c92344c7718e6511d608c2137d359160d06fe4d68b0704e209bc58281bf16024cc419d8a4e837f2b842ef85c1160a06fc4a2826f0c1a09c4570807107363e0c19d8dae837f2c1410581bf14be0cac18d826f0c1a09c44a393950f5616fc98c8051170506fe195820b04de21840df933716090cae105826f06561834582432b937e0d4c138818915c20cac1df8945022601c4675899e86a709c40c4836f15c10cae2df826e863708345114271960e2c14137860d1002093430f820e84df2c1c5708aff04de297c138831b161226b44a285e110c201c41618a230c2e2314582431b95c22bfc1378a5f04e226b458085890bb60844584894500e20b0c5118965137e33ac0888621078e4b7c0c486dd100205ec28d8af28587084416c8651248509c65848b0715c22bfc57483c504de297c33f82c3135a178410885af0f321c0438d830d128a01c408a827103120b642b283ab16090b0e13789bf15c22bfc57483c514be26b42f082110b5e1e6438d830d02222512137cae115fe17844a28071160e09bc1ff8189078e147458280d315d226a420f426f935a2b841ae826f27b225140f48ceb00e2363c0c182c284df0d745708aff0bc226b40c483c704de421a161d27f0a2d09be1ae82ef135a19c499e89bd1146469c18d40ed95420d3c11986750b822e5c579813d06561c7c64380ed041f2c04550913b10022b8457983fb04822c32069c60f10c2034c4628b0881a72a84583820f15c219e45798945027a2c0412082330bba034a107c3fd14be2c1c20383531446083c137854710020b0a1a9c5e107b22c0c1fe8a5f073a2bdc1a98189095e0dbc53b43ff9002151a1fecaa1160e2e5c1a783ff15c2) (q (ReplayFast.packedGroup 6 0x113c86f81df01823fd48c782d305a101ae00d876506ba04a4069944105e6031c03586a121be49fc4618679018a0e440bc85d503be22ac1f9815d071226d2063c76500360d7417994410442073c0c4812901a6145401d867f02b2031c33c81a12592173c70287630e3a2b346048b988343006c3b2812902b2031c33c835d05e60c4401d86710732061c31b81e5023e049486d8869111a273c48e854d0a8207120bcc01b06ba0bcc08794410442073c0c4834b0252145401d867f2592173c702876d0dc205e48c58acc82b3006c1ae82f306220884338840700b6053c0c383910bd9053e01d8e548253006c33d814f04c20914120803b02b2068401d8261048a0904110801b029e2f1c566823302b209540948bcd12fa073c0c48267070e177415091530d42412c7dc83cb157626745b042a18696061c6598dc5062a3b6c77e878f02a61c741924159848a00ec5e38261159a08cc4be814f0252088412090db22aa2bf43c2893305422efc2ee8f471f7205646e242a19c9208741c54255a05617740d0cbbf02e7382410e8920829f091401d812904ce098412082df019a0b4c4238bc7159a2aec898412984420d2c1308da705e2145401d86710cfe04a43038c530b22399434883bf22a6138c3348315043a219c427818905be0b4c0a79381171a0e1c3b68735074e34f44be412980762efc17881290706369c01d82a102e6086c0d0801b044204a415081cf04aa19c46728da70ad212643388ce504c2369c02d88c9019e039422f8e1484ab05cc10d82f10706369c01d801b0ce22674880818d04aa051462c826a85430984122824100760b7c1698bc70bba40ac1198acc82530984122824100760a1409482a105a60b445e342d385b22922168c5dd03d200ec16f8abb1f7d0a860f482df158e2eec8c78a51226104a601d8285044209146d385150cfe0a84094811f024a06243858e050ed21e5487d8bbe8543006c4ce828505e20884338867f00d2222c7a487c30542092c33485f523660b42125c03b0036127c33c85270991091613082f1048a098419482d303d203341ec801b0cc612044c2899d04950b4e194866304c2006c1d6899d019a12044c282d3049719fc00d822104c2092c01d8cf521de149424f42d38902369c17982d3042a33d401743ad8652198c33f801b04420984125803b075a0b7c1fc88e529110fe63318da705e235b4179872d15490eb6331867f003609841258671075a0f6685b82f2875b41144728053008e08ec0c343298cfe09846d382f1007619c433492a10eca0ca418a88ab03d20e6486f8abb03bd0e660f4838b9576377a194c03b1caa098433f86712542006ca2087651b4e0ca431b80cf0cf2053c07591b317710ca6130867f0ce24a8401d832905e6060c24f8bdb1caa25841b9cabb10910ca601d831524fe09b672a81868497369c17886710a46149c02d9244848b19c41cc4221a23a006a0d0c72d0326095205dcbbb13e636ac563403b817600ec00d876506ba44740e781a10c5621e411d85d68343006c88e876506ba0684120803b0236210a10cc9931249077e0ef82191f5e09747dc4219849609147df41df9f4e3e941288fac839f0d7489d852300b5068600d880d00761d941ae867f0c22370490483ad0c5e38a430882c105761b8c8d1411ba6ea218a05dc0bb0076006c3b2835d0342046c00980c501964dd48738e5f030d068605d801b0c0a44740668c8b007606840c3801b0eca0d7460c82408343006c3b2835d0c8a4b2208dc1a100361d941ae811b00764474421803b063a01a400d93d50176466449a92010381068600d876506ba046c01d911d18fe2d2205dc03b0c22482405d8863260502ee00d803b0c2248243b2835d00d20c744e28cbf0173218c15d403b80361d941ae831501721bec9d281a103be016c0c189e910c6128443680e5229207240e0868f00760af410e9181018e317c1d088488077077c05c86fb00361d941ae805b13d21284072886d0f620c5405a803b1e921f0c4738c511b3100ee05c80b500361d9418a93a503be1bec1ae805b13d21284072886d03921a3c46281c1196e452406888630f620c3c0c181a1033e0c0c88e82210b6e02eca298d07019a35ec07983910f76253c0698c5f109218f436381cf00760464366838907160fe449f41df8eca0c541b980b8834302e437d8765061e006c338867f034102e63b2801b0ce219fc05c81df08d21d820efc671061e06865db8f1100ae0c1c1f640b98ce207a405c929f08de1d8205cc0b9011a3bd400d876506ba32dc02d883510020234338867f1ee6065c5788569002a467c91b8c10817302e400d8da71ee61d94728830f06ba443477a805b0ce219fc406830716ce28f43088dc104da077a05cc01b223a322c00d876506ba02e488e9335061e0c5433f81a10c1a08741c68219044216dc1fe8241110e441c9ba8dd28343006c05c880d0cfe19c43b2830f092e28f41ae911d266a44ec18a83d90016218c0d0918f12ee3634194840113c50ca64f981131a09068600d8765062a02e41ae911d266a125c406867f0ce20c3c51e83d90016218c28a867907fe36340d0840101a626d44f589f70652275a0d0c01b22760682200c2691a4d0ffe2ee923087b344ec3f689131c96255c3a6895d0796463a05cc765062a006c0c183d919f644743b2830f062a) (ReplayFast.packedGroup 6 0xb462fe8d250c0101660a2860b05820b4416e912b1032016216ec013096e138c13d850a85a3051425b84f10c66011c16582d313ce199400c860b110a0b442fd42d38c16507a165c60b0d0232020a2c60b0d02320402382f905f6182c0a29209005e0b2c3328d970bf608dc16942d7896e148c199867c85a7182c168cad71a4501e6948845900f10b2e02382f905f6182c0a29209005e08dc0ba89ad096e245c98f8523167601ec0f4824b86d206ee0bc8fc4828b011c33281750376051211bc3cf225506eea3781ba828b011c33281750c1605142db82f90451051602382f905f605d434085a90451011e34084b7106e167c2ce8047049605149bc8ee713122794164802f046e339a164c01500ae1f8c98f8196828b092c0a285230a42011c34088370b2249ec0ba89ad0596158c2b2855d09c607a40cc82d1009e01241b48b4505923c2c8438deb1f9605948c7894f078a243a168c5910b3e08a2165c66f19c9092e0a285230a42011c30584b704964c7c04f891105432cec130c17906a1092e33784e319c905160238681106e16742c8859f24f605d430584b7078243348828c21028a051c7b88ee728ce482401783df00a20b0424f8e29047a23241ca880103ed051634092e5106d011e340883724f605d413081450a4616742cf860b051e014c023804d04960afa147c02f25e204b20a2c1750d0220dc2cf82610b2249ec30589ad096e19bc01e823d241205140238127223a07a41b48179001a3ea41248d8e84c3051c340883725ca19bc2728ce4846f182c25b866f072a4de477382850bfe06440c982371bc6051402b827c82eb098434084b7188216742cf82ef24f605d400d860b02462cdc87c80c5241235fc943831515a60d0a130c01b0a022f5a125c36923be091a122c69f1dbd089e210901c812b051c9e780950a42149409b813082f34b0c4bf4095805605e404a901c839720041b44179802a01ec26182fb135a19b40bc8a95137a4c843a74179828e05e46b193ce82f3051c9e7835d2475036633683d50b6635da030c0d902f201840e5860d044e0ef407880e5048a092c0758e790cfe19b412ad3370cc60352125c01b0cfe015c8a28cdf0b520fb2122c67f0cda10ac202821727a216cc57782f70521089e4f48ccb254a4f2a0e5c0611cf2072c11e91472119072e03081cb1a3e05e403083bd01de039407880eb0c1a006c33f866d044e091434c8ec506921424283814722a23edc2df85f10b26308c0e090cd05ad065689f92b30329091603083bd01e203ac1228147229e0992122c0610396115473c824500663d8a122c0611ce5089e3328fb683970ef407280f11cf218348ef8c53131e19fc21585bd043e0a4417b838f24be3ab43bd834911da407206ccf7300c305e400d867f011a009404780130046022c04880c5001651bc11384510ffe09141498c6b00f207ac09a87d51dd600046ab8f171daa3bfc06c8cd3039622f42f280610c563c6a030c23d1dfa3c5403084790596028a122c0c5002600943068179003601e41dd82dd25d208f40c34227818a05e4306900311be3da4062801b0cfe20040f6937518e60a3a110c58f0c9906860058091011e023430e87f7212106161f083d11c6619b42c7836f144d05e633c801b02e70da4022415d8262002c3ea8f0a82b304c422791e70d89053e09891a119be0f6c0014129897e2bc2092c003113d031e00191a0818308cc1a7800c817711ac24f406b802a00642248a9e80cb0d5498a403b871e347c92f86bf224900e60b280a0803700ec00d81290072019416f9155073a08741c884e1224a399431d406580364d6401c8129044200ec00d933500ca0904035867b02e60b4c05d8187062a36344be40bb8076454c62992f480d7006c0328221025200e401d86710cfe07a40f6922f100e031497a860723fa273c292818480cb006c11081290072034c28a867b039e062495d801b007636fca1b858f0cf619fc8a482f31c0a1d8c5e687231e262b3201cc01b0eca0d74032812904424cd401d80d312fa030403580bb072209fc0638acd07122aec01c40bb818e0c5400d835d007619c433f87ed00162ee416f91550566258c44686910e5e049405d85dd178d049610d8215061e0c5400d835d0ce219fc5158a270e5a273a063c01b06ba4522060c03b0252034c00d876500ca0d7486d86a1072245243518389159901ae00d876500ca0c5401d8129044225f41ae93350ce219fc03580c7089e013c0608691056e0acc45b8bb8818319c433f85610ace0304016824b21ed0306027803b0182089a063c1290eca0194035801b06ba00ec3e189650183029c19f406b862a006c1ae803b0392223423e8561093e19e487640658eca04a403580650182113c35080c702060bd418e40c780361d941ae806b0482019406086a1018e077c01d8aba818f00ec57e40c180360d7412081290076061c86d8ddf063a0bd448e81031575019600d876506ba01ac120806524fe053c0c340658eca0c4400d835d00d60904094803b0ce219e4032811f024a030422786a121be230c0bf888d019215f497a91fd284623cc0a240c18ce2061c86d82df22aa2d348e640658eca01ac338867f003608841ae8241039e21e490c8e0d018216840329247030d03060f4876500360d74035824100760e2c0f4801b0eca0d7403582410076))))) (q (q (q (ReplayFast.packedGroup 6 0x4866f58e9b212a42447cc90af0d6d036e11482e300360ce475e87512021025633790f7135a014ca0187b302462dcc00d84191afe0682021c059002e19bc00284b721ee051402389ad08ae08a400d804309e22b6ca01808b01221f940c58d7f19520682021c0170cde001425b90f7028a115c1148059232623441f74017800a051402389ad096e19743448183137a010c2ea8017284213c2021c9ad000a12dc3448145030626f40219421066a506c27840438cba1f242ec40178d0619744d680c911ee26f42ea8335067215c2002c1451002016402384b70cde001404a8043002e026e8038bd280870094045836b01b619a200bc095002e00145f083cf096e280c021812121fe20044d6866f005e026c8ef820106d21a1c76989bc813712dc00b85210a16011c00b8721000a2f849f384b714060f3c0218121005e43fc40080590cde026c10281f7072a0e0c0da827b0571026e3428126812b005c0028be1079e12dc5018043024202541b7802e812b079449d4005802e010c290872100b2011c25b800509d62d041e780950266006c0ba88370136072c2cd8d0f040505d6342868319ee049e1ca806e813720040238721028a016425b866f106e05d405d4005802e010c2908721008e12dc337868f0d121574274809b000a435c2854079a1ae44ca021c5210e42051402c8047096e19bc4f3823722563cb41e0868f0d120f7c1139209125602ea00bc80102ea05144008017135a12dc021931f219a027c0bc8bc1284e3f0c7e585a51f51010e0218059002e0c7440089ad096e19bc03c86890aca138c8c981e91b1605e4025942701f33f244a88fcb0836363a03cc1450cde01e4948846715ce1a4203cc043008e19bc34882bf0d0a260a02fc6d31741010e02f90c3002e0514400804280bf016400b81451002011c25b866f093e184402f931f09e21a244e488370176006489b807904c1017e00b814510020164023805f00872d14021405f8cde4be441b4043896e1a1c344874309e2012c03c4017802e185c0cd40178086005c02680db024e017a021c12700b2010c41b866f1c324b9202fc4b70cde38642874043824e01e40f38047064213d434288c1138222ec021805f041200b41d4938f239e1c9c45c929b01f21b5434e81f103e625d490189ba84131a0c7a190f515cd079e25b84e70a1d072e25b866f106e48d460d8094824f48240a28059008e26b425b866f028e049c273805500f206045db83ef005e08145a38cdb057d0606341824b07664f0a093c1451002011c09381810d0a1a0c34481cb002e45fc11841cb8cba26b403c89bd0e860ce42ea8b448303049c02384b70cde0604861809b813608c20c0c127028e482440089ad030231a49f6812d009a0b0465a81791b1e3ea41318fca8303016441b8147028a011c25b866f0672453c10492b706fa15748b58259040a305c94c8b3703ce175c43a81811921049e0a389ad096e4abc093850700f2072c1178c81049726f48a7806e845f011c14a8565028e051402384b70cde0afc160822f104210641409298845f454449a81c48397049c2b28147028a016402384b70cde1a0c78f83d322e6154c40b92992526081415f41c38ac645fa0a2c1450386185490481cb028e16a42df41cb80b2051441b92e50396138c20241cba57e070e10e81cb008a01640a288370b2a12dc99085930cde070c2b1831f164e1ae20ddc1bb12a1070e202814581ba252c3418615008e3fc42264133812a04b205dc5a11622026e00b89dc80b3051405d82fb05f20bdc177804702660164290912b17c2026c0964133828a02ec17d82f905ee0bbc02384b70a46026c95890cc80b3051402c86610265058617c82f705de0ef414882db02cd01660b0818301760164150416185ee011c05d82f9096e058427882310337184424f4161935a0bbc17b804701762cec02c82f90d1e4e3c948824a828b02ec02c82fb05f20bdc1778665008e158c30b93ab028a225c017812d20aa1dcc21e81608267303424f40bb8cc219bc099861125b604cc308941f00b2058405d8565038502ee66d80ba82670b5c5e940bb8176066c17c82fb026600bc165804705de0bdc11783cf093d04ce169804705de0bdc17c82fb017608bc0cd80591a5231cc096813313cd0b4e16582fb0cc2185491685a88597011c17782f705f20bec05d822f0cc20b2c88e85a900c21f9416942cb85f2011c17b8b8305de066c114422f896e158c30b822f0ffe1f2c9c740bb8cde1984271819b0a420be417b804701760b2c34842d385f60bdc1778661008e26b42d48369072a0682165c2f905de20ca05dc0bb271d066e17c82f7008e015c1ef805108fe02ee5c180ba828b12dc30b80b10c66014c9c7409b896e2d04347856508fe433458b823080b30be402c866121860514308861503d2026c1db8bd282eb18445e941458cc232040f441338d1e08a49044059994a0762023c133008e0bec305817500b21a04640812c8267016430586810cde0154029804d02661c842b18fe908760e12099c059008e014c3058665009a0b4c1608019002622140994059808e0514165866517d612dc31980190c160b5c16982d100b20aac02b80492256221433285fb13920bdc17d819b093e1224313886d141d016630580470cca051400c84b70c660b4c02c80a500a244ac44290750bf5) (ReplayFast.packedGroup 6 0xb4059866b010a020c043812300b2122c9ae93d30afa1604340802b182e026c89f89ad1c8a391c834832f224901663358089010630c46c0913f233223cc014866900b215f42c080790036049a02cc0830112021c745848f14e60164466412392ca435a016c99d0d0a0304059866b005a238c4d292fd170a0a14091837716ad04b62428b8482471eb446b93c5278e4a3443587c4805b02cc041802d00021a140608089010e3a2c6c08379050a238c6c0866b010a0224041808700364e0434c91250ad6186c11a86910366398c09187e90fc217ac3fc41238112020c0a881691c82141c753402d8d0a0304059866b0112020c043802d1d1636041bd8379050a06dca3b812311c64e048bb8266824700b434280b31b0206dc0448083010e3a2c140866b01023874082c2350d210166660823d1cfd00b634280c10166041401689a500b21e2c22683b91c9a0e5c09181c51ca215948a04123836e067202cc48d0f5a235c22189cb00a60162016c083010e112c22393130f5a2f8c01688d7050a1674726914904fe34b473b825319b23a1a082c0850106021c632922f1c8a0a1422540c18cd6041400d80c0820b1a0c2b0819c816719ac471801b0182048c471801b020a1c9c059866b010a022404381270aca320467282af25fa3e3a093c085011222cc0698189013a338439488d28247020408288e30246029c05683d30af2033a091c081015a029c0938727016619ac0428089010e4bf47c782af037a048a093cee705fe0d12091c0850112021c97e8f8f1ede0a9c1d28f92823f1584280811f051504868a885510a2504160d881b5037219ac672810528ee1a4415b82af056a325c044808720b63eec11a8089010e006c3d7806907260e7c83141058e4e47b43428291244503f68b2872681f73c8446940db919a0214041808701b603ec7218e771cfa15242e18e8281b7233406d80850106021c7298e8f0a920db207dc0830b8a171c75285f71a99036e0448083183a39fa060c23523f902ee17882ac8163332c3658cd10721029608a898080ef171c844401780f201dc002801717f9026e00d826e802f01dc84f80770c1619fc6408077002e001404d80a519a2127a052d29d1069026e337867f096e01dc13e90f7013615749f0842d1961026e03b8005050a182c46483f725de2fcc28681a7082d01ee15182ba80f3148c870801b000a0d7a03bc005009a148c00d9296809b026c00b8005096e0d9c0f4804d196e01e4052849f0c2201dca0f80fd0dce036c03d8154814b00141b3804d00f2005c33785630ec2029465b88350331029600d8a81011a26b40f481791c62029407e816d1dbd029633784b7244a19fc4958d070efd01e600b84b7002a01dc24f85630c2e0f94058845728e62a7203bc611283e065a026d3e100ee01e4009801700a601340528095093d029630b81c2812b18444f48e29058101e603b801327c205e40f4800506ce26b400b84b70c661b9c24f8fc705aa21cc052886480ef4f840bc81e9000a0d9c4d6801b0cfe005c25b866f00f201dc3329405012a38c417f8a810dce036c7e382d502922e444324095803600141b3807900ee4f840bc89ad03d23d9c00b8edf012a4a4405d80fb02224bac06040fb95362982060c00507223f0205dc367123605540828148812b21944fd407983d226b4013808b0242219440f40778cde12dc91293e102f207a40028367135a006c00b807700f2158c54087610efe19bc2b187610c2e005c0078d0707c603ec8f88f43015615ec253407982f207a41b389ad0dce036c7e38b2100f64b1203bce2317a5005e002801722f243a4011868f0cf234bc0028521096e280488280788087483c1604017824e048c02187210246049c3ba80c107ba025435d8611000a0d9c4d683df079e005c29084b70cde07a40bc8fc9025a13a476f80bb00ee27147728ba101b62e940ab90f70d563ca4082802e817705e40f486111c6204cc66880bb244904ce1b389ad25723ca40ab898a825b184400b8e5c80ef0e4c03b412797a6048e04a800514dd04860128023051d02562908005096e02540119372812b0254002821501820f3c59b81211715025604a80050243148448640db86ce26b40f482cf02f23f1a060c0050655025629084bb062d011e42a80c1107d00b6016860b0b3e011a02cc60b045207f4023c28305a1005e002867f0d0a1a0439086830d123d0467b8eb0800b12dc0238059028a001400b8521012a036c28789ad028e472c0c040db800a19bc0238059028a005c04a84b721ee015c06d801b0451036e002866f008e01640a28017012a12dc87b85210a1e051c47a87e500ae0f3c87c85812265025629084b70cde3d048958be122d61a24029883721ee0254483850b0036435a04ac521096e19bc28791332326051c87c812d00361602021d00717ad005e33784b7008e01640a28005002e20040218b11026e21aa021cb4503061d0a00bc005028a200402c8047096e19bc00b883700860254018821b00ae014c3f18049009e4334319931f14ca26b41b481e90b62141c7b888651d9e36740909086812b200409b84b70cde005c0a28a990009010e25b80590cde005c8c98005028a010c2b19027096e011c0a28005002e01643379193106e010c2b185650aba025434790f701b6004c09188c5093d048e86680470839)) (q (ReplayFast.packedGroup 6 0x3ffc182830d0ca6403c1fd809b05b228d204dd11d0a2a2eb4406808300f2006c4008bab01a610bc53b80cd13bd0216044801b150a0214041801b0b4628fc1098225012b0b647ff408580f20214044c67b175a19fc33586970c56444ca1e40879db62ed47608a40810722d404140858bb62ea2041cbad1ee62eb43088079080e168c04d83eb0112031407880e5010e025415e80af22da19ec04180850d9502be04d867f175a01e420385a307d6022430880c5118a021c072809501e2006c3358be30cf6020c8a3808502c221ac1a98b10810f03ac04340a1988a346c148409b8cf601e45d6801b0b460d7c2038611051a005c803801b21da31bc34a886d094244740728699080e2b5c4c6832105260cdc19a809b000643cc375409b880e2b5c4214085880e021420383eb131a021a044c4a1202231ba043c40711b102161c78611003619fc4f4886d28ee12849a3856901ca0b0400181250205020e5d8808180364dba03ccbad165622d477a405f8c1a3f7202cc003032d00e600d835e805717749474029826207a40bc8244800f2a3453889ab150e298485d8a188003001c0008824800f001c10680b30139001e01580850106021c16c829d0e1a1bcc01c81aa8003000440780071166238c46e802900f202140448083113a12c429f803983c21fba014c8e300360274003802b031222cc042808901061bb2003c8e3000e006c04e400791c600a40158085010600e438c86f3000e06b201cc007182500a6471802911ba19ac00080fd01a621347568d1f071e0bdc4c4925f005a064c2a6824d00be3b14671895f0b9e099a016cead0a8a497a015c001101d00a6000880f11c6006c04e8007135a03ea003c01b013a04443f7400191ba026c4598007000202cc015808501122094426809d046a058c01681888003001c01580cd005202bc1bc80010bf2028433582f70d0a305c04d8059050e0204017803926fa2e142fb91250c522f5201cc0af000e19ac34280b3046a35a2000c029000e02bc1bc80b3046a016401580cd0d0a19ac04480830182000474e80391ad2398a01cc08901060e7c74982df03a203a405a87ab1a6a00e473840c1800e02bc05982350d0a19ac50540af8052001c17b89ad01660214044837f015e36047cb83352416113c7c08f770492360a057c059000e0bdc04d86850cd602bc0e381c10ace48bc5c240af814219ac00382f70d0a305c04d802b019a00a41438081015e00ba050c0b3046a016400382f7013600ac335818d1d5a06343428081010a0224453856701422e140678ed11b02037c07089811b0605947b740a1831a0054064922f120a070202cc02b000e03340148287016601649c38685046a02846c081b7181d02860428089036a48042278f931b06096c7bb40598cd6001c17b868501362584335812c8053001c17b809b00560334342866b07060df4014833500b207bc6bd8961170a4aac06d4059800e00ac04d80b3019a19ac02c9145044a181c2c8896105a1016600382f706fa00ac04d80b300520cd41c1818d019a1a14335808105fa0164385802f182e08d43004059800e0bdc1be802b013602cc014833707060334342866b0106021c02c8e3f1cd6028449a86a11d0a096c69640a19af6020c000808726fa39645c28151091a2384050402985ee26b4342866b0112020c043905f1d0e305c01480af815e2212014c9ad010e022482f808300523a1a059c01b11c502a61789340813700ac00380cd010202a408f809a8153001c33582352311026e00d82f1258100b6670877d0e2a286a014c4632299001e471802b0052269401680070d321a540d783910102033c4d68085010e2d5c7c480df01c60cd46764007805a00a4015866b01362d5c0549125000e021c0428f8b16ae19fc2f786cb037a4bdc7b2839f1f0d02a6016802b0052026c5ab89a5010202cc060857701524bf2060c02d005600a404d8b5701661a4c4d2867f010215f42b080c127ae02a605480ce818307fc3358085010e19a41c889ad065e3e22059c029005600b404d8693010e02147c8801b016608d42fe40b3810a021c2cb859f119a3e342e4823d1ef1026e4d2866b010a020c587915b0bf217dc8ae8e2b0a9602a4463402d805200ac335802d22b617dc34a912510564572016c0290136269433f866b005a02cc2a7919911e22e142b387028167269433f866b0106021c34c8695072215444d68e87065e19a42f991fd11e100b600d82348053006c33f802b0cd600a4016802b0036021404480871f1e456c0598235040d02ce0448085010e3e3c0158b0f1f0228c4466808501123e7c2e38fa08137006c33f80598cd600b60dc8104805319ac0448083010e3a2c6c0915b00521a6489288f315f212a44084029810602240438e8b22b63604335828922ba00a441589ad0fe606547548e970c4e1f9c75082df1c8213f451c8e92805719ac0448083010e02cc060802d005601647458d8101361a6434a913f061600a408589a70521026e060802d016601646c091510056026c28984c3227d026e0598083011201640168d8101824544720802b1d5222bc27e8ea080b3026c2468058813700ac01680c1016619ac0418087013630a45ab812112ca1a641858b848243021c0418b5722a238fc74681211a9a13f4457409b805a0304834805980561a54471402b8182) (q (ReplayFast.packedGroup 6 0x16e4342866d045a012c1c1810b1d11012e30a82770b710086689823d1a2608ec30a85b9059a4fcc3428d130cda26b40c582f726423bdc3ac88f50216251c1bf91fb013d001e30a801f059a4fcc2dc86851a260f44010800725e638bc730895b1c62042c99091de800f08f48a491fb000d008600f85d5003e4fcc1e88615059a16e404a8021188e256c718818d04ee0e0a010c01f012a012c1cb801f1096283430a82cd0042344c0c5895b01c603cc03340e383263d5a033c09517ad012e9f983d10c2a0b34342866d25e638bc4ad8e31021619a200fc0950c2a19942c780f106fa09dc07881250cca007c1bf937912b6064c04a912911d603cc5eb401f8b26163c092866501e2198c04a86851a2619b43a7801f00ce0d249b78bc916762e6c8938ace803f185410f85bf00960fa400f911d17922cec98085df2025007e30a821f0b7e0fa40c48015003e012c1df835b013a197c0938b95095a038a093c515013a049c08b89b705d22aac2ef894c824f27344f591271369049633280f106fe4de404a818d12b62c2c53440f18cca4de404a80f11bea049400a895b14d1049604a80f11bea1a14635858f0cca4de430a8d07031a0e0c13b8ef5263103c6010809501e20e5c09280c90cda338c2c786650cc61a1468986150e9e049c1b4804126223dc400a838321ce09dc12341278b1e185488e812d149e138c997821f04ee049a096d13b0de9049e06490e7223a19b42c786630e9e07b452784e3167a0d442448cd31b9a35646fd825708264122092c66526f2163c3318d130c2a507c2ad819327de256c527804081e3163c04a86650c824de430a8e290c95025604a8d1304761f5c04a8d13047602044e980f08247274c35e80f186c203c2090c09d23a6034a08fc08b03b21c1a08dd46f053504465ca811101a64b3c0c4411181a62e5408d88cf023e2f2c77a9007166a3fd44fa851b022201c436f91d6823f026c5e5411b86064dbc5e44107822205ea082c82902624872081cc8b109103f630a859128e20a14615892d228503ee81f844081f30a9405a40f797020256030809481e71a142b4947681c3026c00d835f0cf603841d1835b01e309d400640e3959213144fa409b807601840718a4f223a026c77a40e3803603841a08097003601ca070c60d1b4a0e8c11e409b8746183400d8025077608f42df8425013500a64e983690051027e33d8028807700ec40088df007612dc03080e3013e20040708a010c1a1e1a070c0e30076006c03080e1096e0f04866836113a64cf40f4817901f1038600d803b00c20d8404b80e10cfe12dc3368e791e62038c04f8c8b01e224cc34c8391019a07a40bc8dde81e305c405f409f8076018425b801b0cfe19b487b8cdf01be504c73690cd263e148c04f89ad06ce06ea071c03b096e19b464480df225100ee00d80e322520eec30680e32252212c3328663278200ec00d867f0cda0d940f48cdf228e037ca098369262203a60a680be81c71834a0f80c10c1a038480180eb0c9618ac33f866d04aa19b407183e9017a13749df40e38c1a030400d884519be00ec0709003018a025c2db85950ba6065c5b38072818321bc32380f10d2a22443f2857c80ff2b1403f85be807700ec2b293be80774474306828d01c2025c33f866d181e507c27184e509ae16dc2df8595047a21dc071864b0c3619ec9c08c072276060c0f4834b00364dbc05e80c100760b241a88cfb0432334c3af89f5058e034a071c01b0776218a070c67f1bfd037e02980bc81b7412c9378dc481832ee44a740bd803619fc8754097a8de189c7394045a21e4c9c18040018002025a003d2bb0b1e01142db80bd0036001c9f98c530cf63edc7ce89ad0472451452c82b3044641ac0278e91018241b41ab88b1089103062298b6e817b011405e40bf82aa25fa05ecc530b1e3edc47c8bee808b19ec1e8804500160f84719866d0b1e0dbc00389ad239626f40c293210b6a3fdc06f83dd0a59001e000804500164ccc974868707a219b42c7862d1d1238cc732943518d2150c33d8f9d135a0dbc2ea8e2d1aea1fd40858cf31b6a29945b380bd000e02fc4178a2d14aa26644098a43012e289205fc9ad0d3e083477740459f3a163c33689ad19e20dbc2ea80c1008a4cdc33d933325d218b42a18c69286a0f443fa80bf1c5a38cc744810b19e636d42638b671e1602f45328007271228ca022c0c1008a26b48458bef1f3a101c2e091cb1bd6122407083dd084223f491c90e121224fe43a486b501b6022c45688951d36146464d40db935a422c20385c117de12240608f9d01c248e484893f90e8a43f41f083d10b1e472c6f5836f19e219b471680db1d1103862c789ad27e63edc7fd867b14b241c2060c0c11cc9037e0838cf302be25fa06dc9ad19e20c840798107021633cc7a88f991e16074c0a9813e818326b42c785d5239637ac1b78cf11f3a101c336860728de314c95582cd04e210d407b8e2d1aea041c0858cf3088e0b447a88f9906323c2c8ba920b02a60a4c0d28e9a816708742df40afa6b204da04dd375030d02569df802d0075022625f9320810f006c1cb408587862ab2041c09d00362b4203cc079175a020c08d4079810601e400d85a3010a176c0438a13044a2b6404a40878036020c56c867b069601e404285db01122eb440680870f321c6c8e985a3044a) (ReplayFast.packedGroup 6 0x2ffc677801104d2335a008ce55002219b433882250f3e05aa030c757187d017e59d8bd900022ce2001c189179e017c33d911d03d2334c00d891902622f3428a834b0cd6002c54685a30cfe08441868ed70e32089443580030ed6388c268914709561774625810480bf006c54689f7022e334c09881e91dd501761088a9080ab38a4028c611146e21ca025c611077a27a416d80a7164a281a022c00d01c100663cf812080030064000919080670c5433d4019a23a0004070860d0c96122400c84210946012a00cc60d00020154070864b0912017400c80450096122422e8032808b00041f3401980022c74306800100323df4070864b091219b40228641227a3994629875300a231e202ed36f00ab183464593591136015402e805f0842016c132405f8c1a16dc32e923680bb183402a829f0c964d6400080e1091214941c98065246d0156306864b26b2000407080550a4a148c33d861f0d121224306811b009611a413c910f264e2ecc73240558c1a192c9ac889b191600040708489071a099402d84210097314c320404580020384306864b091207ec019d1750c81006600c91452742419498c402f8eb6001a010c4210a55000630a8001031200cc06980210b724fcc105821d077e02741ad91d30e3244743b5851509aa3d143ef891327aa25ba010c001006618542c8805f0042498c10e86a50166336c93040218002164400280450cba198c30a9237005e023497880210ad100be000803326de1644002911d005e339c023cef50a5500be2c985911a261854116802f08fe16fa022c0010066164402f865d01a606243368947092e011404e800526de293c63a893719ce1b6445a80ec808b18540598dc108e64982019c6150cda338c01986650b224de4003801b043a4d643528ee30166015450e80a8806718542dc93f3043a001ca3780fd08ca09aa000c6150eb64e840008685000e507c3c485910f89000630a93a10eb619b49b7867b223a00042c7862509464aec58d82cd067613641988335089a01bc33440018c2a44ec3ad8f83135a0274400804700022ca44b480710bbe1d0c6e581e913d607846cd40018eb644744d680d3013a200430a805d0cba16446e58005006601140878000808b18542c8875b000a00cc022936f0cf619746e581e90cca198c89d8f83135a027440093a11a26012c34c8199070e301c0868067265e087c1168fd500c1019e1f485b31a0e3fac030c1bf0fe101763ad861526de44749d085b927e60b3480d84e300a200140229477089a0372028c68128de2c52025c1990cca163c11e804700960e541a4814b002a4a52025c1e9167a0fec38389fc808f04444bc4045990a07eca2983948067252c3c44001a3ae1c5c3ce8515006644ec0008913139a27dc4fe92830d2a044430d858d063500068eb87190de61a9c89d800103c205ec0d48071135d00064bd87eb12ae00044b78c8528a62602019c189095a31d48f291d6804f2f5c003800d13a6001468986152506018434c8c6f052208f45e488df070e32f477a88731c5203ac072880327a2082c53e829704be2e6a010c5551fe2156a006c9d3000a001c689800d07220d8411f869900f900367678005801a4ddc00680050042163c8f585810d060222010c00d000e00146898021223a19ec11e8507016e0d7a010cbd7001b001c689861500be003403089e906be08ec1c8867b0d2e2f240238e2902460aea006c221000e017c30a800d003f482405c400da77e00340458ef51081003600690ed277e19fc002866d0a8219a2006c615000e017c15e82db1a2608f433685b310de21cc2be905300461dc43f29205029607ac0118c5d0122023465c9011224a101c1c8832100ea003440f8ec70d861d1c08f83b10df900362e887ed0fe100160038005001a19949f9801f1dea018400b8f730089007e002800d1cf2185475a80331a26199411e8007197e0b342dc866d003e240477a80211c660d1c9d08298804319941af8301010225fc07f853102bd0036332800506b618544378007197e4fcc2dc8d130cda0a4c0468023018a002c18080610afa1f9490281d9056205743ea81d7003e0cbc1988ec31daa3bf477f8f0f0fda07d2002c6150cca0b349f98667000e344c006808d0046009c04880cb02720c042c0800519ba0fb433c8172801b00349bb401f8cca1984484400d97ae185433282cd27e6198490686790cf60d7c71983d506624f6c13c82db2021001e003800d012a311c30a8313090e38a43aa400d812a4ddc003c6851a2618543368007001a062c17b8aef0b26007c673822c803f344c3368615001a0bdc003868503162bbc2c7823d0cc6001402e85bf00420b6c03f801f00aa03dc289936103da38a433d833700960e846ef404b831e122437480fb151604544bc401f8c2a001c006818b0cda344c17b8685003e2bba010c6150b7e0b04028801f99ce341a006c007012a0034a1a86630cca254a006c007012a007c37283130c2a09dc00386e50626087c04a86850c2a426c00682ff079a256c13c8fb4803f0a9484d86670a260e5c65b8380801b0e5c7304007803e001c01092bb003e001c0108615012a012c033809f27424dbc4e983610a524c045e4800d00ee424a04fc615059a16e413b8e6080cf012c04a83968097007c9f9809500960ed47268bd680970bdc0c58615059a)))) (q (q (ReplayFast.packedGroup 6 0x2400d867f1d6a18443068aa3001e007607580d4801f00143f28a56800b001c00d80050c0a18440398005001e190c34a400fa23a00140078577008d004e5f880ce801f183430880090036009400980c504561f340bf4005800e00545f8801b0272003c000809b000a4814013849b0abe1e8c067400f8036003c01686bb0039002e0098023026a002c3ea894c805b001c09c9343097e191c09280ff020a4a8a007c009003619fc00793431ed212fc323887301d6089406a400f803a002c04580070272456c00d8225001e4dd40c381db00a620c200ecf731dea21cc075805f07d62362007c009047a00947b98ef510e62144075852b01b5001e004867f000e003c00e809b01ae0e3c17b8b2f24be0dfc066803f0a9a03c200ec00700120902007c01d0c220134003800902723ad4007864704861af415d401d800e00244379147140d001e004801b00923bd47b9805f163e01543088095016e218c801864b01de0394075861b23ee037c139820b000e00745e48bcf1782176c52d401d8416017c004867f223a19ec34c801d03aa00b402c8545007d007688e869924f200ba003c0b70c22400c07280df041647dc13980430c96186c07580ef0036025402f80090cfe0e3c003918106ea447433d805900ba0074016c02d13ed01761b880f6805b27cc0168a5a80b3017c0cf805907d633ec09090f280b313942718cfa80ab0154024805910c6000400d8225030d00fe0cb8af1021200fa02cc0cd00923bd402f8f7300122f245e780e11782292c4fd845b16c501560248f731dea03ac72b90110d2901260268c550091014e88e84270889013600d80950d7501268c88013004a006c0c3822b0002237a00ac01b26de0052022c01b0cfe00f201fd115010100f604f80a2805f017c01f802d80ee1b1a014c21323a61c5c38887a10e460bac107401f8aee019200ac01b002a025c022401580362f0402e8bc100122f245a8801b15222f044d6834d23a62a9a004c62b002a10cc3e0801b003e0094009822b0016032c06280910116023c0468015001218ac33f84a1167e076c4118831223a46cc170842104321d3200fcef5003e4a0c75b801b0cf61d5c112801b13a6368c02f807112fd007e34b862b287e23a4097400380062ef200ad28304f650fc46f40098c1e006c33f943f002a03b400440158c56183c996400997f600a2003d1b30c221a14016800700122f3c0178bd7071e401c02690c316c6007c15d82bf174a228482e8015025e03a200fc611283e1a1400d90071782082c02c866705ce0bfc00f83bf078a017c0ad803d09dd007e54889d306c50026003806117ad001e5eb8611005a007c09b8093005a1a148d9861117ae02dc1c78009000e1aec02a80490ad22fc471492a280931a14308810d07e20534088822906c2014c02480be80ab1aec30889e900aa38a42b484bf00f500260588008821b0bfc4944093826e1a14076802880b301641c1402d805a0b6c047887317ad00b60f18b63021a017c1428137000e2f041e2802d179e0de404782732366024c5eb813f81ca21ca049c6110582082c8d6878f0e7a4c5c30d9257235a1e5c3b58bd71522507c9a18b7f18fa265c4f6402d850a2f3c0868137000e2f042c5805f04e618440328b6324260f1409f87a501261e34016413f8b1610c490983c507e90436047861117ae1bc4325401d855608a4029801c8083237c714403b897a0432016c2a90581003e1c786990d2e0bdc00d867f06fe025405b8ca7005a04340cb400d803600ec013800d1cf2085c10f83cd001e38cc88180408273189c6278eb481b717c402f40d192920192051c457045102166f1806480ef102c2098dbb04a2376a031c0771fe500fe06d8de51b8a0b14363805f04ca380424f8487202221b407280010f020344424881b007e006c1ae81cf072e24cc1918084807f00fc0318187044a21ac1498f551c2611e422987c7014604e40e688ed1ae1036e13286c700be061c01b8413081a127c8088001018a04fc76680da827f015c60a8371176608a209ccf851f2a093c6c3401d857a00740e041138226497428c81768267183c044412d842a21e2042caad010a2ada093c8871a0d037e34782c08023004406f40bd802202f2092c0110ee1028600880a08247004479c412180223daa08fc011029d01ee008807a8237004467240d58022035208ac0110cb5044600882e4821f00448d3410d80222da2085c01115d500f6008803c820b00445d040ff802247f207ec011121103ee008814281ef004447a40f38022500a078c0110e9d03b6008857281c7004495640dd802239a205cc01118f102de0088ce28167004491240a980221922053c011176d027e00890f6811300443484081802219a203fc3311d3d01f69de814b097a13c203cd46f0f9501de1eb83e91c6501d6008896080b702bc02d4067878e017a032cbad175e00045d38baf00f22ec201dc09700762d740134061802e0022008c0650cda1a2c33880110092089466481f9120100460338065084e01840b78065002219b4335868b0ce232843ab844f05810186032868d0cde19c40ac868b002201d4160866d0cd619c4030406780ee0194008868d0cda19ac337868b0ce2060c94881dd05821a7c033806080ef039c0324075889e0192037c18918ea0272033c66f0ce204c2032c657081e) (q (ReplayFast.packedGroup 6 0x164011939a809b000c072804f094a017c05e404980da26b404f820b015e0e1c197833701022ee449780d3192a05f40e0804f024e08a201dc9ad000e2124001867f015e198c02080fd1772202449780d3070e32540be803b274a070424c80e5094a22445b6403b80062aea008c06d000619fc05783210a56001c8d9849f1caa158c03e8011010a1f444528059009a198c19a86950baa210c2448225094e0a4c07680ab0dd5004603680031caa127c8d9852b0cfe136c03088431092004407980ed21820124363803b1fe90186036867f066a0454892405980b21a6202dc06100de04c4032800105b20a4c3cf805a80cb0b6414982df03d2470c76e406180de0a4c098892f041a0b640f4805b00020b7c55d8edc80b707a414982251dda3b5c16f800327d100b6016807527f9012e2bd8b6c80932bec4b4404780062f1a00cc35b0031011634c832f0165001e2e880068003000400340438612001a004c009000d01061938006807f0cb400340398a4a001a019d36f000d00be01c806c804b03b40e48089015a45f200bc679000d003e057800e801747040034005800e2f540008bc3008a001c4c08bd500022f0c017800516ca00cc2b18025013a011c0058a4d016e034c00b811b17a100be003803300aa009404e8d0b17aa00045e18981007e0e6c01780470dba034c6fa89fd27d2041a019c007004a02745ea8001178606240528032805f001c0008bc3075e005c5e5862517a10096057898d004a00bc9408981008e37da01fc981007e2e7201ad13b000d00ce4d68067075500c61088358805f006c1c9802585e200bc034868500660094057801b1caa02a40db9340805f02bc012800d006601c407c82de804b001c019806505e202bc00d92b90e4a067c0078da7060609940c386c700b60c5427a8025005e3d1c6e2804b236618f407a88491772302c795402f8d0a012402180311b750096003803300ca02bc007818704ca0c5431e805b09ea1b1c178801b25721c946d38685060600940f68849177200bc12882570086376c018c10f0b6a029c02b80750b66432c6d4402f833e1a1403980f51e561b54367811d023200c402080351c0201d405c402580660194057800f030e099418a805b05e2006c95c8da70192426c9a0818d004a01d40178513098201ac05a849e8067001c03080af001e0bc4342801b006635b495c806500b60c1c0f480770002043c03d88490312463c022806720f23804127904a80f7001c0578087001a39446e781290f02144a03bc06100ca02bc007807700e20b7a03bc1e906e501ce4e88f4a806700cc0034061815e003c00d806924fe0182038c0af054a0032036c67b000d01ae10d86c080cb49fc0c1806880c307a49f48dde80530234014405f8cfe03b202ec567026501663e793230afd0156400800680a301445df4029812200a2029d11d000d01460018bc2809b121c3e7404b80da017a024c41300bd011e038805e808b178402f40438816017a020c3c900bd00fe28d805e80770fec02f402f8a6a1602016c535227d00a62ac8064804f1504032402583220192011c56100c9007625f8064802f26b42c2401580061aa2009c0030f09003e00d80ba801b006c9ab400b935a0b0a004c0010679001e5eb800317a500161e2805e800700240038b1f001a0004009800f000a000c0048007163e00340008013001e0014005801d223a322c0f48cd32276017c1a88cdb09c6136402282b8801f006c546800f1779001658f8005000e19fc00b9007011e012c0504013800e003488e800100162c7c004801b0046004c8b68225228e005c0f4918f0205004e8d98023004e00940038015001a19ec88e800100160014004801b0cfe061c07891df066a0ce400b86990a06042c89d84d909b6017c1a88c5f00260e7c69e4013802624ba013c025001a4474000800b0012006c33f918f03be03c411e88271a0a245489d84d906a2017a012c5d10019008e8d98007002a003401180010036089433d911d0016002433f8843066a03c401285030d310096006911d1916008c000801b044a002c0028009004a056c02f800d000e005488e80090cf6000400d82250016210c19a8c8b0cfe035426c846106a1009633f810b030d008e0038b1f000a006c33f91b3004631cc803804b0142005a011c007001a447400591b31916002400d8023228e26b44248ff50ebe17742c280d28047002c00e893b027e0ae200ec007001a4474645800b163e30d48b68186802f001c006800b0c2246cc0008b1f000a006c33f8c73200e012c42c811102cd003658f8007135a2f3c00b8bc1001a214c06980291495003600d8a91000e26b40058141163e2f3c00b8bc1003600245e48ef500be176c108800c802f002c0038015013605040038015163e026c00d860d1fba002c7b98051004d002e00380150016000404d886f0081002e00591908027034c04c8926801f034c5e28e1f148d002e16d800b00361aec1de400b90de38a4002800f0cfe002408582db03da006c3e58c7318aa002a007d191002e0302006c0d31a022a42002c007000a1f94597800f001a191c009400d8fca0054000809b240a0032009c007002a00143f28b2f0cfe002401d8f730aba12e45f8801b0026303454f806b024639ba009c01b000a2a8c3f280130972002433f801c801f001425c87e50026) (ReplayFast.packedGroup 5 0x125c0138031013a02bc041801d00062d941e592530ed21d8c3ca871d0276001400080af004e014c00e8003007204f46048bcb01a6371c3428015004a359a013c01d00062602010c02102590096010812a8013002400fc00100a100260048022802300845c040098012027405280108013027400881170bba007c0018009013a084402189f880230274015809d04221e6438d80108003000400ec01d17a9008e0108188800b00740024021803a00d4002400f801e175a00fc32100650076004802e803326b40894015956201b2009c9ad172500464d6830c8013014c036801100720154001867f015e0c84003804b2366127c72a84a701ca002400a80dd01f60074016801f0a061a6419a85d50026047c00c401f80da004401c8003093e005400e867f01ba00b407d80072366002402584a701ca395405783210166018417c807f0026336400cc22503820a4c37540158022198c3328061002a1a642838348802b01b40308009000600440258039094e039472a849f2366001c02a80af06420cdc28986930bae004c08f82250526017c3754013800e000c1364009804600240108015002200e402a8003015e012c24f84a701ca51e41e686130cc607f42c78061002600fc00f8291034611d49e885670031008e00a80110072000c33f85b5093e11a4044401d80da007c00e80448013004401c801500aa19fc6298dbf0b22181c00480410046344c07193272516030c0684023802200e462980af0cfe005402b80790006036424f40218006188c0088039171100560018e6500420b7c48e84e10c2a344c00a938e8043399401084e10c2a344c15d80150521008600880550072008c34c850300c20082011c06d002200e402a83350043061c00c80e700463e0a008c0110042009c008915302b613642718025005201845c48186804b004427184e7004e454c02c806d000619fc19a818705be436c012838a804f01b4008867f015e009c26c84e3007a018c7f98029065e0162013c0210021008e22780af0d1e1b1200cc0af03d204c402d821910ae3bac76e801904ba3b5a00cd1cb1a090046008815b0cfe02bc8d9803b004604c45618019004e210c8d080c70202314c20281050dc64f42013c06d015e04c4561833500c21a6402c810111e6009c983401980da02bc98e803b0a2a1e9c4218061047a12ac99980af013a51040c480191e3a285a011c06d007600448d98023066a0184991869900922b0c9d288f30382039406740498022056c0018abb015e00ec8d9800700de341201dc0031ca9008e8d9800702b602bc421863d041600ec03788432366001c33f80af15864e940249323009a))) (q (ReplayFast.packedGroup 3 0x162c009800f0c36003413993170f4a1d9c929925d16ca01744fe4009803e00440058009003617740578015128608cc1208018802b002c0048011015e0c0c00a8021047e020c004801b0bba08cc00cd3e903d23ee200ac0050012006c0118015099e266c0f08017003228ea00ac0050012006c01180af1372287c00b8ec115662b02008c00b00120044002801700290046005800900362f540058009003617742c48001006e01740088005002e2e745898b648017011c5e540018016000200ac01b0046005428c8980802b006c5ce4013a502034c1768bed00250006000805100460014029801d000600e45ce8005003a) (q (ReplayFast.packedGroup 1 0x14000809d003e007400180171302008c0188b9c800300140578303003e002400e86250006014c28a8017000200dc011898101062e745e88733095a) (ReplayFast.packedGroup 0 0xe)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36325 : (runProg 6 (evenMask 217) (s36325,get4 s36325 0) p36325).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z463 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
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
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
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
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h20 h32 h64 h76 h79 h84 h87 h94 h96 h99 h104 h112 h116 h123
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u40 := (R u104 Z2030 104)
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
  have u63 := (R u64 (R u62 (R u32 Z3268 32) 62) 64)
  have u60 := (R u64 (R u62 (R u32 Z3277 32) 62) 64)
  have u56 := (R u64 (R u62 (R u32 Z3279 32) 62) 64)
  have u48 := (R u64 (R u62 (R u32 Z3280 32) 62) 64)
  have good : Claims4 f s36325 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4060,(R Z7524 u99 99),(R u1 Z4 1)⟩,⟨(R u65 Z851 65),(R Z5044 u56 56),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1789,Z5992,Z1789,Z1789⟩,⟨Z2770,(R Z6861 u116 116),Z2770,Z2770⟩⟩,⟨⟨Z194,Z4531,Z7737,Z194⟩,⟨Z1054,Z5386,Z1054,Z1054⟩,⟨(R u7 Z1996 7),Z6304,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z6969 u116 116),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4716 u60 60),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1282,(R (R Z5567 u48 48) u112 112),Z1282,Z1282⟩,⟨Z2213,(R Z6602 u99 99),Z2213,Z2213⟩,⟨Z3515,Z7119,Z3515,Z3515⟩⟩,⟨⟨Z609,(R (R (R (R Z4888 u48 48) u63 63) u76 76) u112 112),Z609,Z609⟩,⟨(R Z1497 u94 94),(R (R (R Z5773 u48 48) u63 63) u112 112),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R (R Z2451 u79 79) u112 112),(R Z6772 u99 99),(R (R Z2451 u79 79) u112 112),(R (R Z2451 u79 79) u112 112)⟩,⟨Z3739,Z7326,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4211,Z7579,(R u65 Z27 65)⟩,⟨Z910,Z5227,Z910,Z910⟩,⟨(R u104 Z1855 104),Z6044,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R (R Z2850 u56 56) u63 63),Z6886,(R (R Z2850 u56 56) u63 63),(R (R Z2850 u56 56) u63 63)⟩⟩,⟨⟨Z269,Z4598,(R (R Z7780 u99 99) u116 116),Z269⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5424 u48 48) u112 112),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R (R u104 Z2078 104) u112 112),Z6386,(R (R u104 Z2078 104) u112 112),(R (R u104 Z2078 104) u112 112)⟩,⟨Z3322,(R Z7016 u99 99),Z3322,Z3322⟩⟩,⟨⟨Z473,(R Z4769 u76 76),Z473,Z473⟩,⟨Z1341,(R Z5661 u60 60),Z1341,Z1341⟩,⟨Z2270,Z6713,Z2270,Z2270⟩,⟨Z3579,Z7179,Z3579,Z3579⟩⟩,⟨⟨Z653,Z4944,Z653,Z653⟩,⟨(R u64 (R u32 Z1616 32) 64),(R Z5809 u60 60),(R u64 (R u32 Z1616 32) 64),(R u64 (R u32 Z1616 32) 64)⟩,⟨Z2556,Z6795,Z2556,Z2556⟩,⟨Z3801,(R Z7386 u116 116),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4312 u63 63),Z7599,(R u1 Z44 1)⟩,⟨(R (R Z968 u84 84) u87 87),Z5288,(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨Z1905,Z6120,Z1905,Z1905⟩,⟨(R Z2877 u87 87),Z6911,(R Z2877 u87 87),(R Z2877 u87 87)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4646 u63 63),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1128 u94 94),(R Z5480 u63 63),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u121 Z2123 121),Z6448,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3382,Z7050,Z3382,Z3382⟩⟩,⟨⟨Z515,(R (R Z4811 u60 60) u76 76),Z515,Z515⟩,⟨(R Z1389 u123 123),(R Z5696 u60 60),(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨Z2322,Z6733,Z2322,Z2322⟩,⟨Z3644,(R Z7220 u99 99),Z3644,Z3644⟩⟩,⟨⟨(R Z699 u94 94),Z4975,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1714,(R (R (R Z5841 u48 48) u60 60) u112 112),Z1714,Z1714⟩,⟨Z2613,Z6814,Z2613,Z2613⟩,⟨Z3854,Z7444,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4396 u48 48) u112 112),(R Z7650 u116 116),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u20 Z985 20),(R Z5338 u60 60),(R u20 Z985 20),(R u20 Z985 20)⟩,⟨(R u104 Z1953 104),Z6212,(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u121 Z2960 121),(R Z6939 u99 99),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z362 71),(R (R (R Z4670 u48 48) u63 63) u112 112),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1231 u84 84) u87 87),(R (R Z5525 u48 48) u112 112),(R (R Z1231 u84 84) u87 87),(R (R Z1231 u84 84) u87 87)⟩,⟨Z2171,Z6520,Z2171,Z2171⟩,⟨Z3439,Z7073,Z3439,Z3439⟩⟩,⟨⟨Z555,(R Z4863 u76 76),Z555,Z555⟩,⟨(R (R Z1442 u84 84) u96 96),(R (R (R Z5735 u48 48) u56 56) u112 112),(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨(R u126 Z2384 126),Z6753,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3679,(R Z7292 u116 116),Z3679,Z3679⟩⟩,⟨⟨(R u32 Z770 32),(R (R Z5014 u48 48) u112 112),(R u32 Z770 32),(R u32 Z770 32)⟩,⟨Z1754,(R (R Z5860 u56 56) u60 60),Z1754,Z1754⟩,⟨(R u20 Z2682 20),Z6835,(R u20 Z2682 20),(R u20 Z2682 20)⟩,⟨(R Z4007 u76 76),Z7490,(R Z4007 u76 76),(R Z4007 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4082,Z7535,(R u1 Z14 1)⟩,⟨Z859,(R Z5052 u60 60),Z859,Z859⟩,⟨Z1820,(R Z6004 u99 99),Z1820,Z1820⟩,⟨(R u126 Z2806 126),(R Z6866 u99 99),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4548 u60 60),(R Z7750 u99 99),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1070 u87 87),(R (R Z5397 u48 48) u112 112),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R u104 (R u71 Z2013 71) 104),Z6328,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u126 Z3198 126),(R Z6975 u99 99),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4734 u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1312 u58 58),(R (R (R Z5571 u48 48) u63 63) u112 112),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2228,(R Z6644 u99 99),Z2228,Z2228⟩,⟨Z3527,Z7133,Z3527,Z3527⟩⟩,⟨⟨Z623,(R (R (R Z4901 u56 56) u60 60) u76 76),Z623,Z623⟩,⟨(R u32 Z1554 32),(R Z5784 u60 60),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u57 Z2509 57),Z6779,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3754,Z7333,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4236,Z7585,(R u65 Z31 65)⟩,⟨(R Z914 u84 84),Z5258,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R (R Z1868 u99 99) u116 116),Z6056,(R (R Z1868 u99 99) u116 116),(R (R Z1868 u99 99) u116 116)⟩,⟨Z2854,Z6890,Z2854,Z2854⟩⟩,⟨⟨Z288,Z4604,(R Z7806 u116 116),Z288⟩,⟨Z1106,(R (R Z5447 u48 48) u112 112),Z1106,Z1106⟩,⟨(R (R u104 Z2082 104) u112 112),Z6404,(R (R u104 Z2082 104) u112 112),(R (R u104 Z2082 104) u112 112)⟩,⟨Z3339,Z7024,Z3339,Z3339⟩⟩,⟨⟨Z485,(R (R Z4782 u60 60) u76 76),Z485,Z485⟩,⟨Z1364,(R (R Z5673 u48 48) u112 112),Z1364,Z1364⟩,⟨(R Z2289 u112 112),Z6717,(R Z2289 u112 112),(R Z2289 u112 112)⟩,⟨Z3595,Z7192,Z3595,Z3595⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4948,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1659,(R (R Z5818 u48 48) u112 112),Z1659,Z1659⟩,⟨(R (R Z2582 u54 54) u58 58),Z6800,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3808,Z7401,Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4340,(R Z7605 u99 99),(R u65 Z64 65)⟩,⟨(R u20 Z973 20),(R (R (R Z5295 u48 48) u56 56) u112 112),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1920,Z6130,Z1920,Z1920⟩,⟨(R u104 Z2920 104),Z6923,(R u104 Z2920 104),(R u104 Z2920 104)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4652 u48 48) u112 112),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1139 7),(R (R Z5489 u48 48) u112 112),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2131,Z6464,Z2131,Z2131⟩,⟨Z3388,Z7058,Z3388,Z3388⟩⟩,⟨⟨(R (R Z540 u76 76) u79 79),(R (R Z4825 u63 63) u76 76),(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨(R Z1393 u123 123),(R Z5703 u60 60),(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨Z2330,Z6738,Z2330,Z2330⟩,⟨Z3651,Z7242,Z3651,Z3651⟩⟩,⟨⟨(R Z704 u94 94),Z4993,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1727,(R (R (R Z5845 u48 48) u60 60) u112 112),Z1727,Z1727⟩,⟨Z2632,Z6818,Z2632,Z2632⟩,⟨Z3875,Z7449,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4412 u56 56),(R Z7676 u116 116),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u20 Z989 20),Z5359,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R u104 Z1961 104),Z6240,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R (R u121 Z2964 121) u123 123),Z6946,(R (R u121 Z2964 121) u123 123),(R (R u121 Z2964 121) u123 123)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4684 u56 56),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u57 Z1239 57),(R (R Z5535 u48 48) u112 112),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2180,Z6532,Z2180,Z2180⟩,⟨Z3446,Z7078,Z3446,Z3446⟩⟩,⟨⟨Z559,(R (R (R Z4869 u48 48) u76 76) u112 112),Z559,Z559⟩,⟨(R (R (R Z1446 u76 76) u84 84) u96 96),(R Z5741 u60 60),(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R (R Z1446 u76 76) u84 84) u96 96)⟩,⟨(R Z2396 u112 112),(R Z6757 u99 99),(R Z2396 u112 112),(R Z2396 u112 112)⟩,⟨Z3712,Z7298,Z3712,Z3712⟩⟩,⟨⟨(R (R (R (R Z807 u76 76) u79 79) u96 96) u112 112),(R Z5019 u60 60),(R (R (R (R Z807 u76 76) u79 79) u96 96) u112 112),(R (R (R (R Z807 u76 76) u79 79) u96 96) u112 112)⟩,⟨Z1758,Z5956,Z1758,Z1758⟩,⟨(R (R Z2741 u54 54) u61 61),Z6844,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨(R Z4019 u76 76),Z7497,(R Z4019 u76 76),(R Z4019 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4096 u48 48) u112 112),(R Z7555 u116 116),(R u65 Z19 65)⟩,⟨(R u20 Z879 20),Z5198,(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1827,Z6020,Z1827,Z1827⟩,⟨(R u126 Z2813 126),Z6871,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4570,(R Z7757 u116 116),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1075 u87 87),(R (R (R Z5401 u48 48) u60 60) u112 112),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨(R u104 Z2057 104),Z6350,(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),Z6982,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨Z452,(R Z4742 u76 76),Z452,Z452⟩,⟨Z1317,(R Z5579 u60 60),Z1317,Z1317⟩,⟨(R (R Z2240 u99 99) u123 123),Z6664,(R (R Z2240 u99 99) u123 123),(R (R Z2240 u99 99) u123 123)⟩,⟨Z3563,Z7148,Z3563,Z3563⟩⟩,⟨⟨Z635,Z4927,Z635,Z635⟩,⟨(R (R (R Z1600 u79 79) u87 87) u96 96),(R Z5795 u63 63),(R (R (R Z1600 u79 79) u87 87) u96 96),(R (R (R Z1600 u79 79) u87 87) u96 96)⟩,⟨(R u121 Z2538 121),Z6785,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3776,Z7342,Z3776,Z3776⟩⟩⟩,⟨⟨⟨Z35,(R Z4248 u60 60),Z7589,Z35⟩,⟨(R u20 Z919 20),Z5273,(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1879,Z6080,Z1879,Z1879⟩,⟨Z2862,(R Z6894 u99 99),Z2862,Z2862⟩⟩,⟨⟨Z292,(R (R Z4622 u48 48) u112 112),(R Z7822 u99 99),Z292⟩,⟨Z1114,Z5458,Z1114,Z1114⟩,⟨(R u57 Z2095 57),Z6416,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3353,Z7037,Z3353,Z3353⟩⟩,⟨⟨(R Z489 u76 76),(R Z4793 u76 76),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1369,(R Z5685 u60 60),Z1369,Z1369⟩,⟨(R (R Z2293 u76 76) u112 112),Z6722,(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨Z3613,Z7202,Z3613,Z3613⟩⟩,⟨⟨Z680,Z4955,Z680,Z680⟩,⟨(R u1 Z1672 1),(R (R (R Z5822 u48 48) u63 63) u112 112),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2593,Z6805,Z2593,Z2593⟩,⟨Z3824,Z7413,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4352,(R Z7621 u116 116),(R u65 Z68 65)⟩,⟨(R u20 Z977 20),(R Z5300 u56 56),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1924,Z6172,Z1924,Z1924⟩,⟨(R u57 Z2946 57),Z6928,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z334,(R (R Z4658 u48 48) u112 112),Z334,Z334⟩,⟨(R u7 Z1146 7),(R (R (R Z5493 u48 48) u63 63) u112 112),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z6486 u116 116),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3415,Z7062,Z3415,Z3415⟩⟩,⟨⟨Z547,(R (R Z4847 u60 60) u76 76),Z547,Z547⟩,⟨Z1397,Z5713,Z1397,Z1397⟩,⟨Z2339,Z6742,Z2339,Z2339⟩,⟨Z3663,(R Z7255 u116 116),Z3663,Z3663⟩⟩,⟨⟨(R u7 Z714 7),Z4998,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1741,(R (R (R Z5849 u48 48) u63 63) u112 112),Z1741,Z1741⟩,⟨(R (R (R Z2660 u99 99) u116 116) u123 123),Z6823,(R (R (R Z2660 u99 99) u116 116) u123 123),(R (R (R Z2660 u99 99) u116 116) u123 123)⟩,⟨(R Z3974 u76 76),(R Z7461 u99 99),(R Z3974 u76 76),(R Z3974 u76 76)⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z4474,(R Z7695 u116 116),(R u20 Z161 20)⟩,⟨(R u20 Z996 20),(R Z5371 u60 60),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R u104 Z1966 104),Z6260,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6953,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z4700 u56 56),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u121 Z1268 121),Z5551,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2187,(R Z6564 u116 116),Z2187,Z2187⟩,⟨Z3455,Z7086,Z3455,Z3455⟩⟩,⟨⟨Z563,(R (R Z4880 u56 56) u76 76),Z563,Z563⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5754 u48 48) u112 112),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2425 u48 48) u63 63),(R Z6762 u116 116),(R (R Z2425 u48 48) u63 63),(R (R Z2425 u48 48) u63 63)⟩,⟨Z3718,Z7303,Z3718,Z3718⟩⟩,⟨⟨(R u1 Z814 1),(R Z5035 u63 63),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1762,Z5964,Z1762,Z1762⟩,⟨Z2749,Z6850,Z2749,Z2749⟩,⟨(R (R (R Z4024 u48 48) u76 76) u112 112),Z7506,(R (R (R Z4024 u48 48) u76 76) u112 112),(R (R (R Z4024 u48 48) u76 76) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4104,Z7569,(R u65 Z23 65)⟩,⟨Z899,(R Z5206 u60 60),Z899,Z899⟩,⟨Z1834,Z6030,Z1834,Z1834⟩,⟨Z2821,(R Z6881 u116 116),Z2821,Z2821⟩⟩,⟨⟨Z263,Z4592,(R Z7769 u99 99),Z263⟩,⟨Z1082,Z5408,Z1082,Z1082⟩,⟨(R u104 Z2069 104),Z6368,(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨(R (R Z3260 u123 123) u128 128),Z6997,(R (R Z3260 u123 123) u128 128),(R (R Z3260 u123 123) u128 128)⟩⟩,⟨⟨Z461,(R Z4747 u76 76),Z461,Z461⟩,⟨(R Z1337 u94 94),(R (R Z5585 u56 56) u63 63),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2246,(R Z6704 u116 116),Z2246,Z2246⟩,⟨Z3569,(R Z7168 u116 116),Z3569,Z3569⟩⟩,⟨⟨(R Z649 u79 79),(R Z4935 u60 60),(R Z649 u79 79),(R Z649 u79 79)⟩,⟨(R (R Z1605 u79 79) u87 87),(R (R (R Z5799 u48 48) u56 56) u112 112),(R (R Z1605 u79 79) u87 87),(R (R Z1605 u79 79) u87 87)⟩,⟨(R u121 Z2547 121),Z6790,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3783,(R Z7360 u116 116),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4288 u48 48) u112 112),Z7594,(R u1 Z39 1)⟩,⟨Z958,(R Z5282 u56 56),Z958,Z958⟩,⟨Z1899,Z6100,Z1899,Z1899⟩,⟨(R Z2873 u87 87),(R Z6899 u116 116),(R Z2873 u87 87),(R Z2873 u87 87)⟩⟩,⟨⟨Z296,Z4632,(R Z7842 u116 116),Z296⟩,⟨(R Z1123 u94 94),Z5469,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u121 Z2115 121),Z6440,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3373,Z7043,Z3373,Z3373⟩⟩,⟨⟨Z496,(R Z4801 u76 76),Z496,Z496⟩,⟨Z1375,(R (R (R Z5690 u48 48) u56 56) u112 112),Z1375,Z1375⟩,⟨(R (R Z2316 u46 46) u61 61),Z6728,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3632,Z7207,Z3632,Z3632⟩⟩,⟨⟨Z687,(R Z4965 u63 63),Z687,Z687⟩,⟨(R u65 Z1703 65),(R Z5833 u60 60),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2608 u116 116),Z6809,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3837,(R Z7421 u116 116),Z3837,Z3837⟩⟩⟩,⟨⟨⟨Z87,Z4380,(R Z7632 u116 116),Z87⟩,⟨(R u20 Z981 20),(R (R Z5310 u56 56) u60 60),(R u20 Z981 20),(R u20 Z981 20)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6200,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z2952 121),Z6934,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R Z4664 u48 48) u56 56) u112 112),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u32 (R u20 Z1193 20) 32),(R Z5504 u60 60),(R u32 (R u20 Z1193 20) 32),(R u32 (R u20 Z1193 20) 32)⟩,⟨Z2164,Z6500,Z2164,Z2164⟩,⟨Z3427,Z7069,Z3427,Z3427⟩⟩,⟨⟨Z551,(R (R Z4857 u60 60) u76 76),Z551,Z551⟩,⟨(R u32 Z1406 32),(R (R Z5725 u48 48) u112 112),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2346,Z6748,Z2346,Z2346⟩,⟨Z3671,(R Z7270 u116 116),Z3671,Z3671⟩⟩,⟨⟨(R u7 Z722 7),Z5008,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1749,(R Z5854 u56 56),Z1749,Z1749⟩,⟨(R (R Z2665 u99 99) u123 123),Z6830,(R (R Z2665 u99 99) u123 123),(R (R Z2665 u99 99) u123 123)⟩,⟨(R Z3992 u76 76),(R Z7477 u116 116),(R Z3992 u76 76),(R Z3992 u76 76)⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z4488 u48 48) u112 112),(R Z7710 u116 116),(R Z190 u84 84)⟩,⟨Z1041,Z5377,Z1041,Z1041⟩,⟨(R u7 Z1990 7),Z6284,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R Z3118 u116 116) u123 123) u128 128),Z6960,(R (R (R Z3118 u116 116) u123 123) u128 128),(R (R (R Z3118 u116 116) u123 123) u128 128)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4707 u63 63),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1276 121),Z5562,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2196,Z6592,Z2196,Z2196⟩,⟨Z3472,Z7097,Z3472,Z3472⟩⟩,⟨⟨Z570,(R (R (R Z4884 u48 48) u76 76) u112 112),Z570,Z570⟩,⟨Z1487,(R (R Z5769 u48 48) u112 112),Z1487,Z1487⟩,⟨Z2441,Z6766,Z2441,Z2441⟩,⟨Z3733,Z7320,Z3733,Z3733⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5039 u48 48) u56 56) u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1771,Z5980,Z1771,Z1771⟩,⟨Z2764,(R Z6856 u99 99),Z2764,Z2764⟩,⟨(R Z4035 u76 76),(R Z7515 u99 99),(R Z4035 u76 76),(R Z4035 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4064,Z7525,(R u1 Z7 1)⟩,⟨(R u65 Z853 65),(R Z5045 u60 60),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1790,Z5996,Z1790,Z1790⟩,⟨Z2771,Z6862,Z2771,Z2771⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4536,(R Z7739 u116 116),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1056,(R (R Z5390 u48 48) u112 112),Z1056,Z1056⟩,⟨(R u7 Z1997 7),Z6308,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6970,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4724 u56 56) u60 60),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1288,(R (R Z5568 u48 48) u112 112),Z1288,Z1288⟩,⟨Z2216,Z6614,Z2216,Z2216⟩,⟨Z3519,(R Z7126 u116 116),Z3519,Z3519⟩⟩,⟨⟨Z615,(R (R Z4892 u60 60) u76 76),Z615,Z615⟩,⟨(R Z1498 u94 94),Z5775,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R (R Z2452 u79 79) u112 112),Z6773,(R (R Z2452 u79 79) u112 112),(R (R Z2452 u79 79) u112 112)⟩,⟨Z3741,Z7329,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4212,(R Z7581 u99 99),(R u65 Z28 65)⟩,⟨(R Z911 u84 84),(R (R Z5228 u48 48) u112 112),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R u104 Z1857 104),Z6046,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R Z2851 u63 63),Z6887,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z270,Z4600,(R Z7792 u116 116),Z270⟩,⟨(R (R Z1102 u30 30) u54 54),Z5426,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u104 Z2079 104),(R Z6394 u116 116),(R u104 Z2079 104),(R u104 Z2079 104)⟩,⟨Z3326,(R (R Z7020 u99 99) u116 116),Z3326,Z3326⟩⟩,⟨⟨Z476,(R Z4774 u76 76),Z476,Z476⟩,⟨Z1358,(R (R Z5665 u48 48) u112 112),Z1358,Z1358⟩,⟨Z2271,Z6714,Z2271,Z2271⟩,⟨Z3589,Z7185,Z3589,Z3589⟩⟩,⟨⟨Z654,(R (R Z4945 u48 48) u112 112),Z654,Z654⟩,⟨(R u32 Z1623 32),(R Z5812 u60 60),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2560,Z6796,Z2560,Z2560⟩,⟨Z3803,(R Z7393 u116 116),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4316,Z7601,(R u1 Z45 1)⟩,⟨(R Z969 u87 87),(R Z5290 u60 60),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1909,Z6124,Z1909,Z1909⟩,⟨(R u104 Z2907 104),Z6919,(R u104 Z2907 104),(R u104 Z2907 104)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4648 u63 63),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1132 7),(R (R Z5481 u48 48) u112 112),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2125 121),Z6452,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3384,(R Z7051 u116 116),Z3384,Z3384⟩⟩,⟨⟨Z518,(R (R Z4812 u63 63) u76 76),Z518,Z518⟩,⟨(R Z1390 u123 123),(R Z5699 u56 56),(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨Z2323,Z6735,Z2323,Z2323⟩,⟨Z3645,Z7221,Z3645,Z3645⟩⟩,⟨⟨(R Z701 u94 94),(R Z4978 u63 63),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1723,(R (R (R Z5842 u48 48) u63 63) u112 112),Z1723,Z1723⟩,⟨Z2619,Z6815,Z2619,Z2619⟩,⟨Z3861,Z7445,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4400,Z7654,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u20 Z986 20),Z5353,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u104 Z1954 104),Z6224,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u121 Z2961 121),Z6940,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R Z4671 u48 48) u63 63) u112 112),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1232 u87 87) u96 96),(R Z5530 u60 60),(R (R Z1232 u87 87) u96 96),(R (R Z1232 u87 87) u96 96)⟩,⟨Z2173,Z6524,Z2173,Z2173⟩,⟨Z3441,Z7074,Z3441,Z3441⟩⟩,⟨⟨Z556,(R Z4864 u76 76),Z556,Z556⟩,⟨(R (R Z1443 u76 76) u96 96),(R (R (R Z5736 u48 48) u60 60) u112 112),(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,⟨(R u126 Z2391 126),Z6754,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3707,Z7294,Z3707,Z3707⟩⟩,⟨⟨(R Z780 u48 48),Z5015,(R Z780 u48 48),(R Z780 u48 48)⟩,⟨Z1755,(R Z5863 u56 56),Z1755,Z1755⟩,⟨Z2719,Z6836,Z2719,Z2719⟩,⟨(R Z4010 u76 76),Z7491,(R Z4010 u76 76),(R Z4010 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4084,Z7540,(R u1 Z15 1)⟩,⟨Z864,(R Z5053 u63 63),Z864,Z864⟩,⟨Z1821,Z6008,Z1821,Z1821⟩,⟨(R u126 Z2807 126),(R (R Z6867 u99 99) u116 116),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4562 u48 48) u112 112),(R (R Z7752 u99 99) u116 116),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1072 u87 87),(R (R Z5398 u48 48) u112 112),(R Z1072 u87 87),(R Z1072 u87 87)⟩,⟨(R u71 Z2018 71),Z6340,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z3204 126),Z6976,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4736 u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5575 u60 60),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R (R Z2236 u99 99) u123 123),(R (R Z6646 u99 99) u116 116),(R (R Z2236 u99 99) u123 123),(R (R Z2236 u99 99) u123 123)⟩,⟨Z3531,(R Z7135 u116 116),Z3531,Z3531⟩⟩,⟨⟨Z625,(R (R (R Z4903 u60 60) u63 63) u76 76),Z625,Z625⟩,⟨(R u32 Z1555 32),(R (R Z5786 u56 56) u60 60),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u57 Z2512 57),Z6780,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3756,Z7334,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4243 u56 56),(R Z7586 u116 116),(R u65 Z32 65)⟩,⟨Z915,(R (R Z5261 u48 48) u112 112),Z915,Z915⟩,⟨Z1871,Z6060,Z1871,Z1871⟩,⟨Z2856,Z6891,Z2856,Z2856⟩⟩,⟨⟨Z289,(R Z4612 u56 56),(R Z7813 u116 116),Z289⟩,⟨Z1108,(R Z5453 u63 63),Z1108,Z1108⟩,⟨Z2083,Z6408,Z2083,Z2083⟩,⟨Z3341,(R Z7025 u116 116),Z3341,Z3341⟩⟩,⟨⟨Z486,(R Z4787 u76 76),Z486,Z486⟩,⟨Z1365,(R (R Z5680 u48 48) u112 112),Z1365,Z1365⟩,⟨(R (R Z2290 u76 76) u112 112),Z6718,(R (R Z2290 u76 76) u112 112),(R (R Z2290 u76 76) u112 112)⟩,⟨Z3596,Z7198,Z3596,Z3596⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4950 u60 60),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u1 Z1663 1),(R (R Z5819 u48 48) u112 112),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2584 u58 58),Z6802,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3809,Z7407,Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4342 u48 48) u112 112),(R Z7610 u116 116),(R u65 Z65 65)⟩,⟨(R u20 Z974 20),(R (R (R Z5296 u48 48) u60 60) u112 112),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1921,Z6136,Z1921,Z1921⟩,⟨(R (R Z2926 u116 116) u128 128),Z6924,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4654 u48 48) u112 112),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1141 7),(R (R Z5490 u48 48) u112 112),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2136,(R Z6468 u99 99),Z2136,Z2136⟩,⟨Z3390,Z7059,Z3390,Z3390⟩⟩,⟨⟨(R (R Z541 u76 76) u79 79),(R Z4839 u76 76),(R (R Z541 u76 76) u79 79),(R (R Z541 u76 76) u79 79)⟩,⟨Z1394,(R (R Z5705 u56 56) u60 60),Z1394,Z1394⟩,⟨Z2332,Z6739,Z2332,Z2332⟩,⟨Z3653,(R Z7246 u116 116),Z3653,Z3653⟩⟩,⟨⟨(R u7 Z707 7),Z4994,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1729,(R (R (R Z5846 u48 48) u63 63) u112 112),Z1729,Z1729⟩,⟨Z2634,Z6820,Z2634,Z2634⟩,⟨Z3881,(R Z7451 u116 116),Z3881,Z3881⟩⟩⟩,⟨⟨⟨Z141,(R Z4416 u60 60),Z7689,Z141⟩,⟨(R u20 Z990 20),(R Z5361 u60 60),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u104 Z1962 104),Z6244,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6947,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R Z4688 u60 60),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u57 Z1242 57),(R Z5540 u60 60),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2183,(R Z6542 u99 99),Z2183,Z2183⟩,⟨Z3449,(R Z7080 u116 116),Z3449,Z3449⟩⟩,⟨⟨Z560,(R Z4872 u76 76),Z560,Z560⟩,⟨Z1447,(R Z5745 u60 60),Z1447,Z1447⟩,⟨Z2401,Z6758,Z2401,Z2401⟩,⟨Z3713,Z7299,Z3713,Z3713⟩⟩,⟨⟨(R (R (R Z808 u79 79) u96 96) u112 112),(R (R Z5022 u48 48) u112 112),(R (R (R Z808 u79 79) u96 96) u112 112),(R (R (R Z808 u79 79) u96 96) u112 112)⟩,⟨Z1759,Z5958,Z1759,Z1759⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6846 u116 116),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨(R (R (R Z4021 u48 48) u76 76) u112 112),(R Z7499 u116 116),(R (R (R Z4021 u48 48) u76 76) u112 112),(R (R (R Z4021 u48 48) u76 76) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4098,(R Z7562 u116 116),(R u65 Z20 65)⟩,⟨Z882,Z5200,Z882,Z882⟩,⟨Z1828,(R Z6022 u116 116),Z1828,Z1828⟩,⟨(R u126 Z2815 126),(R Z6872 u116 116),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z247,(R Z4579 u56 56),(R Z7764 u116 116),Z247⟩,⟨Z1076,(R (R (R Z5402 u48 48) u63 63) u112 112),Z1076,Z1076⟩,⟨(R u104 Z2059 104),Z6352,(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨Z3257,Z6986,Z3257,Z3257⟩⟩,⟨⟨Z453,(R (R (R Z4744 u48 48) u76 76) u112 112),Z453,Z453⟩,⟨Z1322,(R Z5580 u63 63),Z1322,Z1322⟩,⟨(R (R Z2241 u99 99) u123 123),(R Z6668 u116 116),(R (R Z2241 u99 99) u123 123),(R (R Z2241 u99 99) u123 123)⟩,⟨Z3564,(R Z7154 u99 99),Z3564,Z3564⟩⟩,⟨⟨Z644,(R (R Z4930 u48 48) u112 112),Z644,Z644⟩,⟨(R (R Z1601 u87 87) u96 96),(R (R Z5796 u48 48) u112 112),(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨(R u121 Z2541 121),(R Z6786 u99 99),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3778,Z7347,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4276,(R Z7590 u99 99),(R u1 Z36 1)⟩,⟨(R u20 Z926 20),(R Z5275 u60 60),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1893,Z6092,Z1893,Z1893⟩,⟨Z2863,Z6895,Z2863,Z2863⟩⟩,⟨⟨Z293,(R (R Z4623 u48 48) u112 112),(R Z7827 u99 99),Z293⟩,⟨Z1115,(R Z5462 u60 60),Z1115,Z1115⟩,⟨(R u57 Z2100 57),(R Z6422 u99 99),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3355,Z7038,Z3355,Z3355⟩⟩,⟨⟨(R Z490 u76 76),(R Z4794 u76 76),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1370,(R (R Z5687 u48 48) u112 112),Z1370,Z1370⟩,⟨(R (R Z2294 u76 76) u112 112),Z6723,(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,⟨Z3614,Z7204,Z3614,Z3614⟩⟩,⟨⟨Z682,Z4956,Z682,Z682⟩,⟨(R u65 Z1692 65),(R Z5826 u60 60),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2596,Z6806,Z2596,Z2596⟩,⟨Z3830,Z7414,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4360 u56 56),Z7622,(R u65 Z69 65)⟩,⟨(R u20 Z978 20),(R Z5301 u60 60),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z1931,Z6184,Z1931,Z1931⟩,⟨(R u57 Z2947 57),(R Z6930 u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4659 u48 48) u112 112),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1148 7),(R Z5498 u63 63),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6488 u116 116),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3422,Z7064,Z3422,Z3422⟩⟩,⟨⟨Z548,(R (R Z4848 u63 63) u76 76),Z548,Z548⟩,⟨(R u32 (R u20 Z1399 20) 32),(R Z5715 u60 60),(R u32 (R u20 Z1399 20) 32),(R u32 (R u20 Z1399 20) 32)⟩,⟨Z2342,Z6744,Z2342,Z2342⟩,⟨Z3666,Z7261,Z3666,Z3666⟩⟩,⟨⟨(R u7 Z716 7),(R Z4999 u56 56),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1743,(R (R (R (R Z5850 u48 48) u56 56) u60 60) u112 112),Z1743,Z1743⟩,⟨(R (R Z2661 u116 116) u123 123),Z6826,(R (R Z2661 u116 116) u123 123),(R (R Z2661 u116 116) u123 123)⟩,⟨(R Z3976 u76 76),(R Z7466 u116 116),(R Z3976 u76 76),(R Z3976 u76 76)⟩⟩⟩,⟨⟨⟨Z163,Z4484,Z7701,Z163⟩,⟨Z1023,Z5374,Z1023,Z1023⟩,⟨Z1968,Z6264,Z1968,Z1968⟩,⟨(R u57 Z3032 57),(R Z6957 u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z387,(R Z4702 u60 60),Z387,Z387⟩,⟨(R u121 Z1270 121),(R (R Z5552 u48 48) u112 112),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2188,Z6572,Z2188,Z2188⟩,⟨Z3456,(R Z7093 u116 116),Z3456,Z3456⟩⟩,⟨⟨Z564,(R (R Z4881 u60 60) u76 76),Z564,Z564⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5759 u60 60),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2427 u63 63),Z6763,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3719,Z7309,Z3719,Z3719⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5036 u48 48) u112 112),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1763,Z5968,Z1763,Z1763⟩,⟨Z2757,Z6852,Z2757,Z2757⟩,⟨(R Z4026 u76 76),(R Z7510 u116 116),(R Z4026 u76 76),(R Z4026 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4108,Z7572,(R u65 Z24 65)⟩,⟨Z907,Z5213,Z907,Z907⟩,⟨Z1838,Z6032,Z1838,Z1838⟩,⟨Z2825,(R Z6883 u116 116),Z2825,Z2825⟩⟩,⟨⟨Z265,(R (R Z4594 u48 48) u112 112),Z7772,Z265⟩,⟨Z1088,(R Z5413 u60 60),Z1088,Z1088⟩,⟨(R u104 Z2072 104),(R Z6374 u99 99),(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R Z3261 u128 128),(R Z6999 u116 116),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z462,(R (R Z4749 u60 60) u76 76),Z462,Z462⟩,⟨Z1338,(R (R Z5586 u60 60) u63 63),Z1338,Z1338⟩,⟨Z2251,Z6708,Z2251,Z2251⟩,⟨Z3570,(R Z7172 u116 116),Z3570,Z3570⟩⟩,⟨⟨Z650,(R Z4936 u63 63),Z650,Z650⟩,⟨(R u32 Z1611 32),(R (R (R Z5800 u48 48) u60 60) u112 112),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u121 Z2548 121),(R Z6791 u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3787,Z7367,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4296,(R Z7595 u116 116),(R u1 Z40 1)⟩,⟨(R (R Z964 u84 84) u87 87),(R Z5284 u63 63),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨Z1900,Z6108,Z1900,Z1900⟩,⟨(R Z2874 u87 87),Z6900,(R Z2874 u87 87),(R Z2874 u87 87)⟩⟩,⟨⟨Z297,Z4633,(R Z7849 u116 116),Z297⟩,⟨(R Z1124 u94 94),(R Z5471 u60 60),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u121 Z2117 121),(R Z6442 u116 116),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3375,Z7044,Z3375,Z3375⟩⟩,⟨⟨Z499,(R Z4802 u76 76),Z499,Z499⟩,⟨Z1378,(R (R (R Z5691 u48 48) u60 60) u112 112),Z1378,Z1378⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6729 u116 116),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3633,Z7216,Z3633,Z3633⟩⟩,⟨⟨Z689,Z4968,Z689,Z689⟩,⟨(R u65 Z1704 65),(R (R Z5838 u48 48) u112 112),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2610 u116 116),Z6810,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3839,Z7428,Z3839,Z3839⟩⟩⟩,⟨⟨⟨Z88,Z4390,Z7637,Z88⟩,⟨(R u20 Z982 20),Z5315,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),Z6202,(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨(R u121 Z2953 121),Z6936,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z4666 u48 48) u60 60) u112 112),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1224,(R Z5505 u63 63),Z1224,Z1224⟩,⟨Z2166,Z6504,Z2166,Z2166⟩,⟨Z3430,Z7070,Z3430,Z3430⟩⟩,⟨⟨Z552,(R Z4860 u76 76),Z552,Z552⟩,⟨(R u32 (R u20 Z1411 20) 32),(R (R Z5732 u48 48) u112 112),(R u32 (R u20 Z1411 20) 32),(R u32 (R u20 Z1411 20) 32)⟩,⟨Z2347,Z6749,Z2347,Z2347⟩,⟨Z3674,(R Z7275 u99 99),Z3674,Z3674⟩⟩,⟨⟨(R u7 Z723 7),(R Z5010 u60 60),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1750,(R Z5855 u60 60),Z1750,Z1750⟩,⟨Z2669,Z6831,Z2669,Z2669⟩,⟨(R Z3994 u76 76),(R Z7484 u116 116),(R Z3994 u76 76),(R Z3994 u76 76)⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z4496,(R (R Z7716 u99 99) u116 116),(R (R Z191 u76 76) u84 84)⟩,⟨Z1044,Z5378,Z1044,Z1044⟩,⟨(R u7 Z1992 7),(R Z6288 u116 116),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R Z3119 u116 116) u123 123) u128 128),Z6961,(R (R (R Z3119 u116 116) u123 123) u128 128),(R (R (R Z3119 u116 116) u123 123) u128 128)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4708 u63 63),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1277 121),(R Z5564 u60 60),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2198,(R Z6594 u116 116),Z2198,Z2198⟩,⟨Z3503,Z7098,Z3503,Z3503⟩⟩,⟨⟨Z572,(R (R (R Z4885 u48 48) u76 76) u112 112),Z572,Z572⟩,⟨Z1490,(R (R Z5770 u48 48) u112 112),Z1490,Z1490⟩,⟨Z2444,Z6767,Z2444,Z2444⟩,⟨Z3735,Z7322,Z3735,Z3735⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5040 u48 48) u60 60) u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1773,Z5984,Z1773,Z1773⟩,⟨Z2766,Z6857,Z2766,Z2766⟩,⟨(R (R Z4040 u56 56) u76 76),Z7516,(R (R Z4040 u56 56) u76 76),(R (R Z4040 u56 56) u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4068,Z7527,(R u1 Z12 1)⟩,⟨(R u65 Z854 65),(R Z5046 u63 63),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1791,Z5998,Z1791,Z1791⟩,⟨(R u126 Z2800 126),(R Z6863 u99 99),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4539,Z7744,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1058,Z5392,Z1058,Z1058⟩,⟨(R u104 (R u71 Z2007 71) 104),Z6310,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6971,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4727 u56 56) u63 63),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1310 u30 30) u58 58),(R (R (R Z5569 u48 48) u56 56) u112 112),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2219,(R Z6622 u116 116),Z2219,Z2219⟩,⟨Z3521,Z7128,Z3521,Z3521⟩⟩,⟨⟨Z620,(R (R Z4896 u60 60) u76 76),Z620,Z620⟩,⟨Z1499,(R Z5777 u60 60),Z1499,Z1499⟩,⟨(R Z2453 u79 79),Z6776,(R Z2453 u79 79),(R Z2453 u79 79)⟩,⟨Z3752,(R Z7330 u116 116),Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4227 u48 48) u112 112),Z7582,(R u65 Z29 65)⟩,⟨(R Z912 u84 84),(R Z5233 u60 60),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1859,Z6048,Z1859,Z1859⟩,⟨Z2852,Z6888,Z2852,Z2852⟩⟩,⟨⟨Z285,Z4602,(R Z7799 u99 99),Z285⟩,⟨Z1103,Z5427,Z1103,Z1103⟩,⟨(R (R u104 Z2080 104) u112 112),Z6398,(R (R u104 Z2080 104) u112 112),(R (R u104 Z2080 104) u112 112)⟩,⟨Z3328,(R Z7021 u99 99),Z3328,Z3328⟩⟩,⟨⟨Z483,(R (R (R Z4777 u48 48) u76 76) u112 112),Z483,Z483⟩,⟨Z1362,(R Z5669 u56 56),Z1362,Z1362⟩,⟨Z2276,Z6715,Z2276,Z2276⟩,⟨Z3591,Z7189,Z3591,Z3591⟩⟩,⟨⟨Z657,Z4946,Z657,Z657⟩,⟨(R u64 (R u32 Z1626 32) 64),(R (R Z5814 u56 56) u60 60),(R u64 (R u32 Z1626 32) 64),(R u64 (R u32 Z1626 32) 64)⟩,⟨Z2576,Z6797,Z2576,Z2576⟩,⟨Z3805,Z7398,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4324,Z7602,(R u65 Z62 65)⟩,⟨(R u20 Z971 20),(R (R Z5292 u48 48) u112 112),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1914,Z6126,Z1914,Z1914⟩,⟨Z2908,Z6920,Z2908,Z2908⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4650 u48 48) u112 112),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1135 7),(R Z5487 u63 63),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2126 121),Z6456,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3385,Z7055,Z3385,Z3385⟩⟩,⟨⟨Z519,(R (R (R Z4819 u48 48) u76 76) u112 112),Z519,Z519⟩,⟨(R Z1391 u123 123),(R Z5700 u60 60),(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨Z2325,Z6736,Z2325,Z2325⟩,⟨Z3647,Z7224,Z3647,Z3647⟩⟩,⟨⟨(R Z702 u94 94),Z4991,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1724,(R (R Z5843 u48 48) u112 112),Z1724,Z1724⟩,⟨Z2620,(R Z6816 u116 116),Z2620,Z2620⟩,⟨Z3866,(R Z7446 u99 99),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4408,(R Z7665 u116 116),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u20 Z987 20),Z5355,(R u20 Z987 20),(R u20 Z987 20)⟩,⟨Z1955,Z6232,Z1955,Z1955⟩,⟨(R u121 Z2962 121),Z6942,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z4676,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R (R (R Z1233 u84 84) u87 87) u96 96),(R Z5531 u63 63),(R (R (R Z1233 u84 84) u87 87) u96 96),(R (R (R Z1233 u84 84) u87 87) u96 96)⟩,⟨Z2175,(R Z6526 u116 116),Z2175,Z2175⟩,⟨Z3443,(R Z7075 u99 99),Z3443,Z3443⟩⟩,⟨⟨Z557,(R (R Z4866 u60 60) u76 76),Z557,Z557⟩,⟨(R (R Z1444 u76 76) u84 84),(R (R (R Z5737 u48 48) u63 63) u112 112),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R u126 Z2393 126),Z6755,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3708,Z7295,Z3708,Z3708⟩⟩,⟨⟨(R (R (R Z805 u76 76) u79 79) u96 96),Z5016,(R (R (R Z805 u76 76) u79 79) u96 96),(R (R (R Z805 u76 76) u79 79) u96 96)⟩,⟨Z1756,(R Z5864 u60 60),Z1756,Z1756⟩,⟨Z2735,(R Z6837 u116 116),Z2735,Z2735⟩,⟨(R Z4012 u76 76),Z7492,(R Z4012 u76 76),(R Z4012 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4094 u48 48) u112 112),(R Z7544 u116 116),(R u1 Z16 1)⟩,⟨(R u20 Z875 20),(R (R Z5054 u56 56) u60 60),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1822,Z6014,Z1822,Z1822⟩,⟨(R u126 Z2809 126),(R Z6868 u99 99),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4563 u48 48) u112 112),(R Z7753 u99 99),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1073 u87 87),(R (R Z5399 u48 48) u112 112),(R Z1073 u87 87),(R Z1073 u87 87)⟩,⟨(R u71 Z2019 71),(R Z6342 u116 116),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3205 126),Z6979,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z436,(R Z4739 u76 76),Z436,Z436⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5576 u63 63),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R Z2238 u123 123),(R Z6650 u99 99),(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨Z3533,Z7141,Z3533,Z3533⟩⟩,⟨⟨Z631,Z4921,Z631,Z631⟩,⟨(R Z1579 u63 63),(R (R Z5789 u48 48) u112 112),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u57 Z2518 57),Z6782,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3763,(R Z7336 u99 99),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4244 u56 56),Z7587,(R u65 Z33 65)⟩,⟨(R Z916 u84 84),(R Z5266 u60 60),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1874,Z6068,Z1874,Z1874⟩,⟨Z2857,Z6892,Z2857,Z2857⟩⟩,⟨⟨Z290,(R Z4616 u60 60),(R Z7817 u116 116),Z290⟩,⟨Z1109,Z5454,Z1109,Z1109⟩,⟨(R u57 Z2086 57),Z6410,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3351,Z7026,Z3351,Z3351⟩⟩,⟨⟨(R Z487 u76 76),(R Z4791 u76 76),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1366,Z5682,Z1366,Z1366⟩,⟨(R (R Z2291 u76 76) u112 112),Z6719,(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,⟨Z3608,Z7199,Z3608,Z3608⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4951 u63 63),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u1 Z1666 1),(R (R (R Z5820 u48 48) u56 56) u112 112),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6803,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3822,(R Z7409 u116 116),Z3822,Z3822⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4343 u48 48) u112 112),(R Z7612 u99 99),(R u65 Z66 65)⟩,⟨(R u20 Z975 20),(R (R (R Z5297 u48 48) u63 63) u112 112),(R u20 Z975 20),(R u20 Z975 20)⟩,⟨Z1922,Z6148,Z1922,Z1922⟩,⟨(R u57 Z2941 57),(R Z6925 u99 99),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4655 u48 48) u112 112),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1143 7),(R (R (R Z5491 u48 48) u56 56) u112 112),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2151,Z6472,Z2151,Z2151⟩,⟨Z3412,Z7060,Z3412,Z3412⟩⟩,⟨⟨(R Z543 u76 76),(R Z4841 u76 76),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u32 Z1395 32),(R (R Z5707 u60 60) u63 63),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2334,Z6740,Z2334,Z2334⟩,⟨Z3654,Z7248,Z3654,Z3654⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4995 u48 48) u112 112),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1734,(R (R (R Z5847 u48 48) u56 56) u112 112),Z1734,Z1734⟩,⟨Z2635,Z6821,Z2635,Z2635⟩,⟨(R Z3895 u76 76),Z7457,(R Z3895 u76 76),(R Z3895 u76 76)⟩⟩⟩,⟨⟨⟨(R u20 Z157 20),(R Z4418 u63 63),Z7691,(R u20 Z157 20)⟩,⟨(R u20 Z992 20),(R (R Z5366 u48 48) u112 112),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R u104 Z1963 104),Z6248,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6948,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4692 u63 63),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u57 Z1248 57),(R (R Z5544 u48 48) u112 112),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2185,Z6554,Z2185,Z2185⟩,⟨Z3451,Z7084,Z3451,Z3451⟩⟩,⟨⟨Z561,(R (R Z4874 u60 60) u76 76),Z561,Z561⟩,⟨Z1461,(R Z5748 u60 60),Z1461,Z1461⟩,⟨Z2412,Z6760,Z2412,Z2412⟩,⟨Z3715,(R Z7300 u99 99),Z3715,Z3715⟩⟩,⟨⟨(R (R (R (R Z809 u76 76) u79 79) u96 96) u112 112),(R Z5027 u60 60),(R (R (R (R Z809 u76 76) u79 79) u96 96) u112 112),(R (R (R (R Z809 u76 76) u79 79) u96 96) u112 112)⟩,⟨Z1760,Z5960,Z1760,Z1760⟩,⟨(R (R Z2744 u54 54) u61 61),Z6848,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨(R (R (R Z4022 u48 48) u76 76) u112 112),Z7500,(R (R (R Z4022 u48 48) u76 76) u112 112),(R (R (R Z4022 u48 48) u76 76) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4100,(R Z7566 u116 116),(R u65 Z21 65)⟩,⟨Z895,(R (R Z5201 u48 48) u112 112),Z895,Z895⟩,⟨Z1832,(R Z6024 u116 116),Z1832,Z1832⟩,⟨(R u126 Z2816 126),Z6878,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z261,(R Z4584 u60 60),(R Z7766 u116 116),Z261⟩,⟨Z1077,Z5404,Z1077,Z1077⟩,⟨(R u104 Z2062 104),Z6356,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R (R Z3258 u123 123) u128 128),(R Z6990 u116 116),(R (R Z3258 u123 123) u128 128),(R (R Z3258 u123 123) u128 128)⟩⟩,⟨⟨Z456,(R Z4745 u76 76),Z456,Z456⟩,⟨Z1328,(R Z5582 u60 60),Z1328,Z1328⟩,⟨Z2242,Z6672,Z2242,Z2242⟩,⟨Z3566,(R (R Z7156 u99 99) u116 116),Z3566,Z3566⟩⟩,⟨⟨(R Z646 u79 79),Z4931,(R Z646 u79 79),(R Z646 u79 79)⟩,⟨(R (R (R Z1603 u79 79) u87 87) u96 96),(R (R Z5797 u48 48) u112 112),(R (R (R Z1603 u79 79) u87 87) u96 96),(R (R (R Z1603 u79 79) u87 87) u96 96)⟩,⟨(R u121 Z2542 121),Z6787,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3780,(R Z7351 u116 116),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4286 u48 48) u112 112),Z7591,(R u1 Z37 1)⟩,⟨Z928,Z5277,Z928,Z928⟩,⟨Z1894,(R Z6094 u116 116),Z1894,Z1894⟩,⟨Z2865,Z6897,Z2865,Z2865⟩⟩,⟨⟨Z294,(R (R Z4624 u48 48) u112 112),(R (R Z7828 u99 99) u116 116),Z294⟩,⟨Z1118,(R (R Z5466 u48 48) u112 112),Z1118,Z1118⟩,⟨(R u57 Z2102 57),(R Z6424 u99 99),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3359,Z7040,Z3359,Z3359⟩⟩,⟨⟨Z491,(R Z4795 u76 76),Z491,Z491⟩,⟨Z1372,(R (R Z5688 u48 48) u112 112),Z1372,Z1372⟩,⟨Z2295,Z6725,Z2295,Z2295⟩,⟨Z3619,Z7205,Z3619,Z3619⟩⟩,⟨⟨Z683,(R (R Z4959 u48 48) u112 112),Z683,Z683⟩,⟨(R u65 Z1694 65),Z5828,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2605,Z6807,Z2605,Z2605⟩,⟨Z3833,(R Z7416 u99 99),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4364 u60 60),(R Z7628 u116 116),(R u65 Z70 65)⟩,⟨(R u20 Z979 20),(R Z5308 u60 60),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),Z6188,(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6931,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z336 7),(R (R (R Z4662 u48 48) u56 56) u112 112),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1149 7),(R Z5501 u60 60),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6492,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3424,(R Z7066 u116 116),Z3424,Z3424⟩⟩,⟨⟨Z549,(R Z4850 u76 76),Z549,Z549⟩,⟨(R u32 Z1400 32),(R (R Z5718 u48 48) u112 112),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2344,Z6745,Z2344,Z2344⟩,⟨Z3668,Z7262,Z3668,Z3668⟩⟩,⟨⟨(R u7 Z719 7),(R Z5000 u60 60),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1744,(R (R (R (R Z5851 u48 48) u56 56) u63 63) u112 112),Z1744,Z1744⟩,⟨(R (R (R Z2663 u99 99) u116 116) u123 123),(R Z6827 u116 116),(R (R (R Z2663 u99 99) u116 116) u123 123),(R (R (R Z2663 u99 99) u116 116) u123 123)⟩,⟨(R Z3988 u76 76),(R Z7468 u99 99),(R Z3988 u76 76),(R Z3988 u76 76)⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4486 u48 48) u112 112),(R Z7703 u116 116),(R (R Z188 u76 76) u84 84)⟩,⟨Z1032,(R (R Z5375 u48 48) u112 112),Z1032,Z1032⟩,⟨Z1975,(R Z6268 u99 99),Z1975,Z1975⟩,⟨(R u57 Z3033 57),Z6958,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4704 u60 60),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1271 121),(R Z5558 u63 63),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2189,(R Z6576 u99 99),Z2189,Z2189⟩,⟨Z3458,Z7095,Z3458,Z3458⟩⟩,⟨⟨Z566,(R (R Z4882 u63 63) u76 76),Z566,Z566⟩,⟨Z1484,(R (R Z5761 u48 48) u112 112),Z1484,Z1484⟩,⟨Z2438,Z6764,Z2438,Z2438⟩,⟨Z3722,Z7310,Z3722,Z3722⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5037 u48 48) u112 112),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1764,Z5972,Z1764,Z1764⟩,⟨Z2758,Z6853,Z2758,Z2758⟩,⟨(R Z4030 u76 76),Z7512,(R Z4030 u76 76),(R Z4030 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4111 u56 56),Z7575,(R u65 Z25 65)⟩,⟨Z908,Z5216,Z908,Z908⟩,⟨(R Z1843 u40 40),Z6040,(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨Z2838,Z6884,Z2838,Z2838⟩⟩,⟨⟨Z267,(R (R Z4595 u48 48) u112 112),(R Z7774 u116 116),Z267⟩,⟨(R Z1097 u30 30),(R Z5414 u63 63),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u104 Z2075 104),(R Z6376 u99 99),(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨Z3319,Z7003,Z3319,Z3319⟩⟩,⟨⟨Z463,(R (R Z4750 u63 63) u76 76),Z463,Z463⟩,⟨(R Z1339 u94 94),(R (R Z5656 u48 48) u112 112),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2257,(R Z6710 u116 116),Z2257,Z2257⟩,⟨Z3572,Z7173,Z3572,Z3572⟩⟩,⟨⟨(R Z651 u79 79),Z4940,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u32 Z1612 32),(R (R (R Z5801 u48 48) u63 63) u112 112),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R u121 Z2550 121),Z6793,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3789,(R Z7370 u99 99),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4304 u56 56),Z7596,(R u1 Z41 1)⟩,⟨(R (R Z966 u84 84) u87 87),(R (R Z5285 u48 48) u112 112),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨Z1902,Z6112,Z1902,Z1902⟩,⟨(R Z2875 u87 87),Z6901,(R Z2875 u87 87),(R Z2875 u87 87)⟩⟩,⟨⟨Z298,(R Z4639 u56 56),Z298,Z298⟩,⟨(R Z1126 u94 94),(R (R Z5474 u48 48) u112 112),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u121 Z2119 121),(R Z6444 u116 116),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3376,(R Z7046 u99 99),Z3376,Z3376⟩⟩,⟨⟨Z503,(R (R (R Z4806 u48 48) u76 76) u112 112),Z503,Z503⟩,⟨Z1379,(R (R (R Z5692 u48 48) u63 63) u112 112),Z1379,Z1379⟩,⟨(R (R Z2319 u46 46) u61 61),Z6731,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3641,Z7217,Z3641,Z3641⟩⟩,⟨⟨Z693,Z4971,Z693,Z693⟩,⟨(R Z1706 u99 99),(R (R Z5839 u48 48) u112 112),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2611,(R Z6811 u99 99),Z2611,Z2611⟩,⟨Z3840,Z7435,Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4392,(R Z7641 u116 116),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u20 Z983 20),Z5323,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R u104 Z1951 104),(R Z6206 u99 99),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u121 Z2958 121),Z6937,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R Z4667 u48 48) u60 60) u112 112),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R (R Z1229 u84 84) u87 87) u96 96),(R (R Z5506 u56 56) u60 60),(R (R (R Z1229 u84 84) u87 87) u96 96),(R (R (R Z1229 u84 84) u87 87) u96 96)⟩,⟨Z2167,(R Z6508 u99 99),Z2167,Z2167⟩,⟨Z3433,Z7071,Z3433,Z3433⟩⟩,⟨⟨Z553,(R (R (R Z4861 u48 48) u76 76) u112 112),Z553,Z553⟩,⟨Z1424,(R (R Z5733 u48 48) u112 112),Z1424,Z1424⟩,⟨(R u126 Z2380 126),Z6751,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3675,(R (R Z7276 u99 99) u116 116),Z3675,Z3675⟩⟩,⟨⟨(R u7 Z725 7),(R Z5011 u63 63),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1752,(R Z5858 u60 60),Z1752,Z1752⟩,⟨(R u20 Z2670 20),(R Z6832 u99 99),(R u20 Z2670 20),(R u20 Z2670 20)⟩,⟨(R Z3996 u76 76),(R Z7486 u116 116),(R Z3996 u76 76),(R Z3996 u76 76)⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R Z4504 u56 56),(R Z7730 u116 116),(R (R Z192 u76 76) u84 84)⟩,⟨Z1046,(R Z5380 u60 60),Z1046,Z1046⟩,⟨(R u7 Z1993 7),Z6292,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z3120 u123 123) u128 128),(R Z6964 u99 99),(R (R Z3120 u123 123) u128 128),(R (R Z3120 u123 123) u128 128)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4711 u56 56),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1279 121),(R Z5565 u63 63),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2207,(R Z6596 u116 116),Z2207,Z2207⟩,⟨Z3505,(R Z7105 u116 116),Z3505,Z3505⟩⟩,⟨⟨Z599,(R (R (R (R Z4886 u48 48) u56 56) u76 76) u112 112),Z599,Z599⟩,⟨(R Z1495 u94 94),(R (R (R Z5771 u48 48) u56 56) u112 112),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R (R Z2449 u79 79) u112 112),Z6768,(R (R Z2449 u79 79) u112 112),(R (R Z2449 u79 79) u112 112)⟩,⟨Z3737,Z7323,Z3737,Z3737⟩⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5041 u48 48) u63 63) u112 112),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1787,Z5988,Z1787,Z1787⟩,⟨Z2767,Z6859,Z2767,Z2767⟩,⟨(R (R Z4042 u60 60) u76 76),Z7518,(R (R Z4042 u60 60) u76 76),(R (R Z4042 u60 60) u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z4076,(R Z7529 u116 116),(R u1 Z13 1)⟩,⟨(R u65 Z856 65),Z5047,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1818,Z6000,Z1818,Z1818⟩,⟨(R u126 Z2803 126),(R Z6865 u99 99),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4543 u56 56),(R Z7746 u116 116),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1067,(R Z5395 u60 60),Z1067,Z1067⟩,⟨(R u104 (R u71 Z2012 71) 104),Z6316,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u126 Z3197 126),Z6972,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4732 u60 60) u63 63),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1311 u30 30) u58 58),(R (R (R Z5570 u48 48) u60 60) u112 112),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2222,(R Z6632 u99 99),Z2222,Z2222⟩,⟨Z3524,(R Z7130 u99 99),Z3524,Z3524⟩⟩,⟨⟨Z621,(R (R Z4899 u60 60) u76 76),Z621,Z621⟩,⟨Z1553,(R Z5781 u60 60),Z1553,Z1553⟩,⟨Z2507,(R Z6777 u116 116),Z2507,Z2507⟩,⟨Z3753,Z7332,Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4231,Z7584,(R u65 Z30 65)⟩,⟨(R Z913 u84 84),(R (R Z5251 u48 48) u112 112),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u104 Z1862 104),Z6052,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨Z2853,Z6889,Z2853,Z2853⟩⟩,⟨⟨Z287,Z4603,(R (R Z7801 u99 99) u116 116),Z287⟩,⟨Z1105,(R Z5429 u60 60),Z1105,Z1105⟩,⟨(R (R u104 Z2081 104) u112 112),Z6400,(R (R u104 Z2081 104) u112 112),(R (R u104 Z2081 104) u112 112)⟩,⟨Z3337,Z7023,Z3337,Z3337⟩⟩,⟨⟨Z484,(R Z4778 u76 76),Z484,Z484⟩,⟨Z1363,(R Z5670 u60 60),Z1363,Z1363⟩,⟨Z2282,Z6716,Z2282,Z2282⟩,⟨Z3594,Z7191,Z3594,Z3594⟩⟩,⟨⟨Z663,Z4947,Z663,Z663⟩,⟨(R u32 (R Z1627 u30 30) 32),(R (R Z5817 u48 48) u112 112),(R u32 (R Z1627 u30 30) 32),(R u32 (R Z1627 u30 30) 32)⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z6799 u99 99),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3806,Z7400,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4330,(R Z7603 u116 116),(R u65 Z63 65)⟩,⟨(R u20 Z972 20),(R (R Z5294 u48 48) u112 112),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z1919,Z6128,Z1919,Z1919⟩,⟨(R u104 Z2914 104),Z6922,(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4651 u48 48) u112 112),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1137 7),(R (R Z5488 u48 48) u112 112),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2128 121),Z6460,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3386,Z7056,Z3386,Z3386⟩⟩,⟨⟨Z535,(R (R Z4824 u60 60) u76 76),Z535,Z535⟩,⟨(R Z1392 u123 123),(R Z5702 u56 56),(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨Z2326,Z6737,Z2326,Z2326⟩,⟨Z3649,(R Z7225 u116 116),Z3649,Z3649⟩⟩,⟨⟨(R Z703 u94 94),Z4992,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1726,(R (R (R Z5844 u48 48) u56 56) u112 112),Z1726,Z1726⟩,⟨Z2623,Z6817,Z2623,Z2623⟩,⟨Z3868,Z7447,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4411 u56 56),(R (R Z7671 u99 99) u116 116),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u20 Z988 20),(R (R Z5356 u48 48) u112 112),(R u20 Z988 20),(R u20 Z988 20)⟩,⟨Z1957,Z6236,Z1957,Z1957⟩,⟨(R u121 Z2963 121),(R Z6944 u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4683 u56 56),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1235,Z5534,Z1235,Z1235⟩,⟨Z2177,(R Z6528 u116 116),Z2177,Z2177⟩,⟨Z3445,Z7076,Z3445,Z3445⟩⟩,⟨⟨Z558,(R Z4868 u76 76),Z558,Z558⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),Z5738,(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨(R u126 Z2394 126),Z6756,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3710,Z7297,Z3710,Z3710⟩⟩,⟨⟨(R (R (R Z806 u76 76) u79 79) u112 112),Z5017,(R (R (R Z806 u76 76) u79 79) u112 112),(R (R (R Z806 u76 76) u79 79) u112 112)⟩,⟨Z1757,(R (R Z5866 u56 56) u60 60),Z1757,Z1757⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6841 u99 99),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨(R Z4014 u76 76),Z7495,(R Z4014 u76 76),(R Z4014 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4095 u48 48) u112 112),(R (R Z7550 u99 99) u116 116),(R u1 Z18 1)⟩,⟨(R u20 Z877 20),(R (R Z5056 u60 60) u63 63),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1826,Z6016,Z1826,Z1826⟩,⟨(R u126 Z2812 126),Z6870,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4564 u48 48) u112 112),Z7755,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1074,(R (R (R Z5400 u48 48) u56 56) u112 112),Z1074,Z1074⟩,⟨(R u71 Z2023 71),Z6348,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3207 126),(R Z6980 u116 116),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z440,(R Z4740 u76 76),Z440,Z440⟩,⟨Z1316,Z5577,Z1316,Z1316⟩,⟨(R (R Z2239 u99 99) u123 123),(R Z6652 u99 99),(R (R Z2239 u99 99) u123 123),(R (R Z2239 u99 99) u123 123)⟩,⟨Z3534,(R Z7143 u116 116),Z3534,Z3534⟩⟩,⟨⟨Z632,Z4926,Z632,Z632⟩,⟨Z1592,Z5792,Z1592,Z1592⟩,⟨(R u121 Z2535 121),Z6783,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3775,Z7337,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4245 u60 60),Z7588,(R u65 Z34 65)⟩,⟨Z917,(R (R Z5270 u48 48) u112 112),Z917,Z917⟩,⟨Z1876,(R Z6074 u99 99),Z1876,Z1876⟩,⟨Z2859,Z6893,Z2859,Z2859⟩⟩,⟨⟨Z291,(R Z4619 u63 63),(R (R Z7821 u99 99) u116 116),Z291⟩,⟨Z1112,(R (R Z5457 u48 48) u112 112),Z1112,Z1112⟩,⟨(R u57 Z2089 57),Z6412,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3352,(R Z7036 u116 116),Z3352,Z3352⟩⟩,⟨⟨(R Z488 u76 76),(R (R (R Z4792 u48 48) u76 76) u112 112),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1368,(R Z5684 u56 56),Z1368,Z1368⟩,⟨(R Z2292 u76 76),Z6720,(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3610,(R Z7200 u116 116),Z3610,Z3610⟩⟩,⟨⟨Z679,Z4954,Z679,Z679⟩,⟨(R u1 Z1668 1),(R (R (R Z5821 u48 48) u60 60) u112 112),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z6804 u116 116),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3823,Z7412,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4348,(R (R Z7616 u99 99) u116 116),(R u65 Z67 65)⟩,⟨(R u20 Z976 20),Z5298,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1923,Z6168,Z1923,Z1923⟩,⟨(R u57 Z2945 57),Z6926,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R (R (R u71 Z333 71) u79 79) u87 87),(R (R Z4656 u48 48) u112 112),(R (R (R u71 Z333 71) u79 79) u87 87),(R (R (R u71 Z333 71) u79 79) u87 87)⟩,⟨(R u7 Z1145 7),(R (R (R Z5492 u48 48) u60 60) u112 112),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6484,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3413,(R Z7061 u99 99),Z3413,Z3413⟩⟩,⟨⟨(R (R Z544 u76 76) u79 79),(R (R (R Z4842 u48 48) u76 76) u112 112),(R (R Z544 u76 76) u79 79),(R (R Z544 u76 76) u79 79)⟩,⟨(R u20 Z1396 20),(R (R Z5710 u48 48) u112 112),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨Z2336,(R Z6741 u99 99),Z2336,Z2336⟩,⟨Z3661,Z7253,Z3661,Z3661⟩⟩,⟨⟨(R u7 Z713 7),Z4997,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1740,(R (R (R Z5848 u48 48) u60 60) u112 112),Z1740,Z1740⟩,⟨Z2652,(R Z6822 u99 99),Z2652,Z2652⟩,⟨Z3899,(R Z7459 u116 116),Z3899,Z3899⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),(R Z4420 u63 63),Z7693,(R u20 Z158 20)⟩,⟨(R u20 Z994 20),Z5369,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R u104 Z1965 104),Z6252,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6952 u99 99),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z4696,(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u121 Z1265 121),(R Z5549 u60 60),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2186,(R Z6562 u116 116),Z2186,Z2186⟩,⟨Z3454,Z7085,Z3454,Z3454⟩⟩,⟨⟨Z562,(R (R (R Z4876 u48 48) u76 76) u112 112),Z562,Z562⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5750 u56 56) u60 60),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2423 u48 48),Z6761,(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3716,Z7301,Z3716,Z3716⟩⟩,⟨⟨Z811,(R Z5034 u60 60),Z811,Z811⟩,⟨Z1761,Z5962,Z1761,Z1761⟩,⟨Z2748,(R Z6849 u99 99),Z2748,Z2748⟩,⟨(R (R (R Z4023 u48 48) u76 76) u112 112),Z7501,(R (R (R Z4023 u48 48) u76 76) u112 112),(R (R (R Z4023 u48 48) u76 76) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4102,Z7568,(R u65 Z22 65)⟩,⟨Z897,Z5204,Z897,Z897⟩,⟨Z1833,Z6028,Z1833,Z1833⟩,⟨(R u126 Z2818 126),(R Z6879 u116 116),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z262,Z4590,(R Z7768 u116 116),Z262⟩,⟨Z1079,(R Z5406 u60 60),Z1079,Z1079⟩,⟨(R u104 Z2068 104),Z6362,(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨(R (R Z3259 u123 123) u128 128),Z6995,(R (R Z3259 u123 123) u128 128),(R (R Z3259 u123 123) u128 128)⟩⟩,⟨⟨Z459,(R Z4746 u76 76),Z459,Z459⟩,⟨(R Z1336 u94 94),(R Z5583 u63 63),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2244,(R Z6702 u116 116),Z2244,Z2244⟩,⟨Z3568,(R Z7161 u116 116),Z3568,Z3568⟩⟩,⟨⟨(R Z647 u79 79),Z4933,(R Z647 u79 79),(R Z647 u79 79)⟩,⟨(R (R (R Z1604 u79 79) u87 87) u96 96),(R (R Z5798 u48 48) u112 112),(R (R (R Z1604 u79 79) u87 87) u96 96),(R (R (R Z1604 u79 79) u87 87) u96 96)⟩,⟨(R u121 Z2544 121),Z6789,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3782,Z7356,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4287 u48 48) u112 112),Z7593,(R u1 Z38 1)⟩,⟨Z943,(R (R Z5278 u48 48) u112 112),Z943,Z943⟩,⟨Z1897,(R Z6096 u116 116),Z1897,Z1897⟩,⟨Z2868,Z6898,Z2868,Z2868⟩⟩,⟨⟨Z295,Z4630,(R (R Z7832 u99 99) u116 116),Z295⟩,⟨Z1121,Z5467,Z1121,Z1121⟩,⟨(R u121 Z2112 121),Z6428,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3372,Z7042,Z3372,Z3372⟩⟩,⟨⟨(R Z492 u76 76),(R (R Z4797 u60 60) u76 76),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1373,(R (R Z5689 u48 48) u112 112),Z1373,Z1373⟩,⟨Z2310,Z6727,Z2310,Z2310⟩,⟨Z3620,Z7206,Z3620,Z3620⟩⟩,⟨⟨Z685,Z4962,Z685,Z685⟩,⟨(R u65 Z1695 65),(R Z5831 u63 63),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2607 u116 116),Z6808,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3835,Z7420,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4376,(R Z7630 u116 116),(R u65 Z71 65)⟩,⟨(R u20 Z980 20),(R Z5309 u63 63),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),Z6192,(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨(R u121 Z2951 121),Z6933,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4663 u48 48) u56 56) u112 112),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1182,(R Z5502 u63 63),Z1182,Z1182⟩,⟨Z2163,Z6494,Z2163,Z2163⟩,⟨Z3425,Z7068,Z3425,Z3425⟩⟩,⟨⟨Z550,(R (R (R Z4852 u48 48) u76 76) u112 112),Z550,Z550⟩,⟨(R u32 (R u20 Z1405 20) 32),(R Z5723 u60 60),(R u32 (R u20 Z1405 20) 32),(R u32 (R u20 Z1405 20) 32)⟩,⟨Z2345,(R Z6746 u116 116),Z2345,Z2345⟩,⟨Z3670,(R Z7265 u99 99),Z3670,Z3670⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5005 u48 48) u112 112),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1746,(R (R (R (R Z5852 u48 48) u60 60) u63 63) u112 112),Z1746,Z1746⟩,⟨(R (R (R Z2664 u99 99) u116 116) u123 123),Z6829,(R (R (R Z2664 u99 99) u116 116) u123 123),(R (R (R Z2664 u99 99) u116 116) u123 123)⟩,⟨(R Z3990 u76 76),(R (R Z7472 u99 99) u116 116),(R Z3990 u76 76),(R Z3990 u76 76)⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z4487 u48 48) u112 112),Z7706,(R Z189 u76 76)⟩,⟨Z1038,Z5376,Z1038,Z1038⟩,⟨Z1977,Z6272,Z1977,Z1977⟩,⟨(R u57 Z3034 57),Z6959,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4706 u63 63),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1274 121),(R (R Z5559 u48 48) u112 112),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2194,Z6580,Z2194,Z2194⟩,⟨Z3471,Z7096,Z3471,Z3471⟩⟩,⟨⟨Z569,(R (R (R Z4883 u48 48) u76 76) u112 112),Z569,Z569⟩,⟨Z1485,(R (R Z5768 u48 48) u112 112),Z1485,Z1485⟩,⟨Z2439,Z6765,Z2439,Z2439⟩,⟨Z3725,Z7314,Z3725,Z3725⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5038 u48 48) u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1770,Z5976,Z1770,Z1770⟩,⟨Z2761,(R Z6854 u116 116),Z2761,Z2761⟩,⟨(R Z4032 u76 76),Z7513,(R Z4032 u76 76),(R Z4032 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4116 u60 60),Z7578,(R u65 Z26 65)⟩,⟨Z909,(R Z5221 u63 63),Z909,Z909⟩,⟨(R Z1844 u40 40),Z6042,(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R Z2848 u56 56),Z6885,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨Z268,(R (R Z4596 u48 48) u112 112),(R Z7778 u99 99),Z268⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5415 u56 56) u60 60),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R (R u104 Z2077 104) u112 112),Z6380,(R (R u104 Z2077 104) u112 112),(R (R u104 Z2077 104) u112 112)⟩,⟨Z3321,(R Z7009 u99 99),Z3321,Z3321⟩⟩,⟨⟨Z472,(R Z4768 u76 76),Z472,Z472⟩,⟨(R Z1340 u94 94),(R Z5660 u56 56),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R Z2264 u48 48),(R Z6712 u116 116),(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨Z3574,Z7175,Z3574,Z3574⟩⟩,⟨⟨Z652,Z4942,Z652,Z652⟩,⟨(R u32 Z1614 32),(R Z5805 u60 60),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u121 Z2551 121),Z6794,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3792,(R Z7377 u99 99),Z3792,Z3792⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4308 u60 60),(R Z7598 u99 99),(R u1 Z42 1)⟩,⟨(R Z967 u84 84),Z5287,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1903,Z6114,Z1903,Z1903⟩,⟨(R Z2876 u87 87),Z6905,(R Z2876 u87 87),(R Z2876 u87 87)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4644 u60 60),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1127 u94 94),(R Z5479 u60 60),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u121 Z2121 121),Z6446,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3378,Z7049,Z3378,Z3378⟩⟩,⟨⟨Z514,(R Z4808 u76 76),Z514,Z514⟩,⟨Z1384,(R Z5695 u56 56),Z1384,Z1384⟩,⟨(R (R Z2320 u46 46) u61 61),Z6732,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3642,Z7218,Z3642,Z3642⟩⟩,⟨⟨Z696,(R (R Z4972 u48 48) u112 112),Z696,Z696⟩,⟨Z1712,(R (R (R Z5840 u48 48) u56 56) u112 112),Z1712,Z1712⟩,⟨(R Z2612 u116 116),Z6812,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3841,(R Z7442 u116 116),Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4394 u48 48) u112 112),Z7646,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u20 Z984 20),(R (R Z5333 u48 48) u112 112),(R u20 Z984 20),(R u20 Z984 20)⟩,⟨(R u104 Z1952 104),(R Z6208 u99 99),(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u121 Z2959 121),Z6938,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z361 71),(R (R (R Z4668 u48 48) u60 60) u112 112),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R (R Z1230 u84 84) u87 87) u96 96),(R (R Z5508 u60 60) u63 63),(R (R (R Z1230 u84 84) u87 87) u96 96),(R (R (R Z1230 u84 84) u87 87) u96 96)⟩,⟨Z2169,Z6512,Z2169,Z2169⟩,⟨Z3437,Z7072,Z3437,Z3437⟩⟩,⟨⟨Z554,(R Z4862 u76 76),Z554,Z554⟩,⟨(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R Z5734 u48 48) u112 112),(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96)⟩,⟨(R u126 Z2382 126),Z6752,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3677,(R Z7290 u116 116),Z3677,Z3677⟩⟩,⟨⟨Z758,Z5013,Z758,Z758⟩,⟨Z1753,(R Z5859 u63 63),Z1753,Z1753⟩,⟨(R u20 Z2676 20),Z6833,(R u20 Z2676 20),(R u20 Z2676 20)⟩,⟨(R Z4006 u76 76),(R Z7488 u116 116),(R Z4006 u76 76),(R Z4006 u76 76)⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z4526 u48 48) u112 112),(R Z7734 u99 99),(R (R Z193 u76 76) u84 84)⟩,⟨Z1049,(R (R Z5383 u48 48) u112 112),Z1049,Z1049⟩,⟨(R u7 Z1995 7),Z6294,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6965,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4712 u56 56),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1280 121),(R (R Z5566 u48 48) u112 112),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2212,Z6600,Z2212,Z2212⟩,⟨Z3509,(R Z7116 u116 116),Z3509,Z3509⟩⟩,⟨⟨Z606,(R (R (R (R Z4887 u48 48) u60 60) u76 76) u112 112),Z606,Z606⟩,⟨(R Z1496 u94 94),(R (R (R Z5772 u48 48) u60 60) u112 112),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R (R Z2450 u79 79) u112 112),Z6770,(R (R Z2450 u79 79) u112 112),(R (R Z2450 u79 79) u112 112)⟩,⟨Z3738,(R Z7325 u99 99),Z3738,Z3738⟩⟩,⟨⟨(R u65 Z849 65),Z5043,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1788,Z5990,Z1788,Z1788⟩,⟨Z2769,Z6860,Z2769,Z2769⟩,⟨Z4056,(R Z7520 u116 116),Z4056,Z4056⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36325 ok36325)
