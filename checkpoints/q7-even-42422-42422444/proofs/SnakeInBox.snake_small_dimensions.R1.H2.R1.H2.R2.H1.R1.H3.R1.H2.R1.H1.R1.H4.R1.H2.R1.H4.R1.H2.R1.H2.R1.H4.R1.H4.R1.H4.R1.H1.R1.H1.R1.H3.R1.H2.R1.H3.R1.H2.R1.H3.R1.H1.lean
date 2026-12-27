import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1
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
private def s25469 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 12885426187) (lf 90117) (lf 90117)) (node (lf 55528894275619) (lf 981879283478380588) (lf 55528894275619) (lf 55528894275619)) (node (lf 118211393151171) (lf 1103490773510832196) (lf 118211393151171) (lf 118211393151171)) (node (lf 13503584176538181550126) (lf 130853024677926) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 221195) (lf 123154362990688) (lf 221195) (lf 221195)) (node (lf 4228259887) (lf 8265123229802647207990) (lf 4228259887) (lf 4228259887)) (node (lf 16040730831) (lf 130851011411976) (lf 16040730831) (lf 16040730831)) (lf 140753864720572)) (node (node (lf 10403094675) (lf 116559775957036) (lf 10403094675) (lf 10403094675)) (node (lf 30239992635415) (lf 8265105227498765598796) (lf 30239992635415) (lf 30239992635415)) (node (lf 9076798001593970114710) (lf 7305658332095684329492) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3244321)) (node (node (lf 1269787) (lf 14362116182) (lf 1269787) (lf 1269787)) (node (lf 140200686117023) (lf 1103464381204840456) (lf 140200686117023) (lf 140200686117023)) (node (lf 193520556818464) (lf 7305703371390492999706) (lf 193520556818464) (lf 193520556818464)) (lf 3440993))) (node (node (node (lf 1335431) (lf 15704342539) (lf 1335431) (lf 1335431)) (node (lf 10847144907794593103878) (lf 981883680853655604) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 113813212455107) (lf 7453115184498247565320) (lf 113813212455107) (lf 113813212455107)) (node (lf 2105521) (lf 7674737344151785357360) (lf 2105521) (lf 2105521))) (node (node (lf 918813498284261508) (lf 10201530392) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1450033) (lf 7896125303430559924288) (lf 1450033) (lf 1450033)) (node (lf 15101206735) (lf 828747003226963980) (lf 15101206735) (lf 15101206735)) (lf 2105599)) (node (node (lf 99516071190661) (lf 12080431156) (lf 99516071190661) (lf 99516071190661)) (node (lf 7010591510958326464662) (lf 981901273710936148) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 999920078253867162) (lf 107762072190996) (lf 999920078253867162) (lf 999920078253867162)) (lf 3244337)) (node (node (lf 4228112407) (lf 15704342628) (lf 4228112407) (lf 4228112407)) (node (lf 106115691323553) (lf 1103492968776024076) (lf 106115691323553) (lf 106115691323553)) (node (lf 6913040483) (lf 7305658338692754096160) (lf 6913040483) (lf 6913040483)) (lf 3482023))) (node (node (node (lf 4630618117) (lf 98965107032116) (lf 4630618117) (lf 4630618117)) (node (lf 1450121) (lf 963869283015376948) (lf 1450121) (lf 1450121)) (node (lf 5436448843) (lf 7674566185375712411656) (lf 5436448843) (lf 5436448843)) (node (lf 2023603) (lf 1071965575314260038) (lf 2023603) (lf 2023603))) (node (node (lf 1433759) (lf 9371756720948718764056) (lf 1433759) (lf 1433759)) (node (lf 1581233) (lf 1053947873035321408) (lf 1581233) (lf 1581233)) (node (lf 14430134467) (lf 936849886958714892) (lf 14430134467) (lf 14430134467)) (lf 3547567)) (node (node (lf 84023517546408279848181766) (lf 119859653066816) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 864792845495992472) (lf 981902374564741206) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 69825498701903) (lf 6272631657866327261206) (lf 69825498701903) (lf 69825498701903)) (lf 3162439)) (node (node (lf 53330676293657) (lf 8264961094718503436332) (lf 53330676293657) (lf 53330676293657)) (node (lf 14161584323) (lf 1103490770423824406) (lf 14161584323) (lf 14161584323)) (node (lf 61029808136231) (lf 7674737335355692335136) (lf 61029808136231) (lf 61029808136231)) (lf 3359103))) (node (node (node (lf 581639) (lf 963886877550231636) (lf 581639) (lf 581639)) (node (lf 24741897609229) (lf 8265006136212335362102) (lf 24741897609229) (lf 24741897609229)) (node (lf 990906280989769868) (lf 7305703361494888349704) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 7986798647) (lf 114362497499206) (lf 7986798647) (lf 7986798647))) (node (node (lf 11879456909) (lf 963853889852588056) (lf 11879456909) (lf 11879456909)) (node (lf 1482805) (lf 1053959967663112264) (lf 1482805) (lf 1482805)) (node (lf 1098999269653250196) (lf 7231817312605183361044) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3326223)) (node (node (lf 18143619751945) (lf 119860458373196) (lf 18143619751945) (lf 18143619751945)) (node (lf 1548461) (lf 1144034160576233562) (lf 1548461) (lf 1548461)) (node (lf 122610245099727) (lf 114359276273686) (lf 122610245099727) (lf 122610245099727)) (lf 3375445)) (node (node (lf 1008911880453030032) (lf 94566053642284) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 97926681079912863791333380) (lf 1103478676869480486) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 129207784521898) (lf 122056797306916) (lf 129207784521898) (lf 129207784521898)) (lf 810731504870522904)))) (node (node (node (node (lf 155659) (lf 13690830859) (lf 155659) (lf 155659)) (node (lf 10773348927598900822020) (lf 1008900882584829996) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 117661570228358) (lf 1103492972668338246) (lf 117661570228358) (lf 117661570228358)) (node (lf 17114718415) (lf 7674728333653995716650) (lf 17114718415) (lf 17114718415))) (node (node (lf 1269899) (lf 9060679780) (lf 1269899) (lf 1269899)) (node (lf 7449468967) (lf 1008906380142968886) (lf 7449468967) (lf 7449468967)) (node (lf 14966972615) (lf 6124985642184786214924) (lf 14966972615) (lf 14966972615)) (lf 1720444884563640382)) (node (node (lf 14161207443) (lf 11543543852) (lf 14161207443) (lf 14161207443)) (node (lf 11437512784544503578646) (lf 981896875664425036) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1558297154224275530) (lf 6494019607249497178132) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3227941)) (node (node (lf 10671579283) (lf 123159932829786) (lf 10671579283) (lf 10671579283)) (node (lf 17114325167) (lf 1103478674856214536) (lf 17114325167) (lf 17114325167)) (node (lf 123710025212065) (lf 12349292570) (lf 123710025212065) (lf 123710025212065)) (lf 3391845))) (node (node (node (lf 1597579) (lf 1138808) (lf 1597579) (lf 1597579)) (node (lf 11879637157) (lf 7896125296833490157620) (lf 11879637157) (lf 11879637157)) (node (lf 129206375243971) (lf 82472499068936) (lf 129206375243971) (lf 129206375243971)) (node (lf 974931) (lf 122057602613296) (lf 974931) (lf 974931))) (node (node (lf 253963) (lf 7822194189957278826520) (lf 253963) (lf 253963)) (node (lf 1369129474381430800) (lf 9371864829330008408128) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 15101206673) (lf 828750301761896460) (lf 15101206673) (lf 15101206673)) (lf 2105537)) (node (node (lf 810731505810817156) (lf 112162400469046) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9076653869361651826838) (lf 8634085149367948017748) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101305051) (lf 8781559987581718446100) (lf 15101305051) (lf 15101305051)) (lf 3424565)) (node (node (lf 10805829783) (lf 983142) (lf 10805829783) (lf 10805829783)) (node (lf 7121298999747529801888) (lf 1103472078591655956) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 7181459523) (lf 7305703374689027883040) (lf 7181459523) (lf 7181459523)) (lf 3506547))) (node (node (node (lf 10000343173) (lf 100064618659894) (lf 10000343173) (lf 10000343173)) (node (lf 90068884478223274941366282) (lf 981883681659109428) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 114912724082885) (lf 7231862342004387381256) (lf 114912724082885) (lf 114912724082885)) (node (lf 1108019663920054450) (lf 999913478834339920) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1187857) (lf 8265006119719660945432) (lf 1187857) (lf 1187857)) (node (lf 3691421747) (lf 981896874993221704) (lf 3691421747) (lf 3691421747)) (node (lf 8043744303020015894674) (lf 107761535320076) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3227913)) (node (node (lf 118208171548823) (lf 128655746220096) (lf 118208171548823) (lf 118208171548823)) (node (lf 12685041819) (lf 1008923972329013334) (lf 12685041819) (lf 12685041819)) (node (lf 69825364451407) (lf 6494019608349008805910) (lf 69825364451407) (lf 69825364451407)) (lf 3342663)) (node (node (lf 106113677910169) (lf 9371765739143089799212) (lf 106113677910169) (lf 106113677910169)) (node (lf 15235342531) (lf 1103489671583268896) (lf 15235342531) (lf 15235342531)) (node (lf 13208400238163494748198) (lf 130852622024736) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3506559))) (node (node (node (lf 1630343) (lf 116554944118791) (lf 1630343) (lf 1630343)) (node (lf 97318390292621) (lf 100063611781174) (lf 97318390292621) (lf 97318390292621)) (node (lf 5436465223) (lf 891813890416492552) (lf 5436465223) (lf 5436465223)) (node (lf 16577650871) (lf 130855440597066) (lf 16577650871) (lf 16577650871))) (node (node (lf 14026940553) (lf 981868289704280088) (lf 14026940553) (lf 14026940553)) (node (lf 169328347742228) (lf 123153356161096) (lf 169328347742228) (lf 169328347742228)) (node (lf 12618104422856248672278) (lf 7305631310497920057364) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3211543)) (node (node (lf 84122774184073) (lf 128656551526476) (lf 84122774184073) (lf 84122774184073)) (node (lf 1564735) (lf 1144037459110953056) (lf 1564735) (lf 1564735)) (node (lf 140202699612319) (lf 6272613645666841002010) (lf 140202699612319) (lf 140202699612319)) (lf 3490133)) (node (node (lf 6644080675) (lf 918828888695078956) (lf 6644080675) (lf 6644080675)) (node (lf 954875284410613892) (lf 1103492970520854566) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 876589) (lf 936849888703545382) (lf 876589) (lf 876589)) (lf 963853892201398296)))) (node (node (node (node (lf 548899) (lf 14630469639) (lf 548899) (lf 548899)) (node (lf 11611185285) (lf 1144008871808630828) (lf 11611185285) (lf 11611185285)) (node (lf 44535120453641) (lf 1103512764146368586) (lf 44535120453641) (lf 44535120453641)) (node (lf 1144045712696787118) (lf 122057199960106) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 9887652990688889487364) (lf 139647037456504) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 16040468655) (lf 100063612010550) (lf 16040468655) (lf 16040468655)) (node (lf 1712209) (lf 81373255860236) (lf 1712209) (lf 1712209)) (lf 140204310388959)) (node (node (lf 1220629) (lf 139649520484396) (lf 1220629) (lf 1220629)) (node (lf 105015777091751) (lf 1053954470105088076) (lf 105015777091751) (lf 105015777091751)) (node (lf 12765570287405265141786) (lf 7305703368091958116372) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3211559)) (node (node (lf 1302559) (lf 14630715482) (lf 1302559) (lf 1302559)) (node (lf 9371810785588483047582) (lf 1103492968507588616) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 123709890896033) (lf 8191246166121964421146) (lf 123709890896033) (lf 123709890896033)) (lf 3391851))) (node (node (node (lf 7158066364012550996100) (lf 94567060668460) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1515687) (lf 9371864822732938641460) (lf 1515687) (lf 1515687)) (node (lf 129207314768067) (lf 7305604282303086018568) (lf 129207314768067) (lf 129207314768067)) (node (lf 679987) (lf 909834889216999492) (lf 679987) (lf 679987))) (node (node (lf 1302673) (lf 9371720692151699734552) (lf 1302673) (lf 1302673)) (node (lf 12953460911) (lf 954868680964603968) (lf 12953460911) (lf 12953460911)) (node (lf 6107603027) (lf 6272631652368769122316) (lf 6107603027) (lf 6107603027)) (lf 3195139)) (node (node (lf 954862087049461892) (lf 12214632502) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 101717107974297) (lf 1053958868151599188) (lf 101717107974297) (lf 101717107974297)) (node (lf 15101305037) (lf 6272586621870053474326) (lf 15101305037) (lf 15101305037)) (lf 3277119)) (node (node (lf 12819095707) (lf 7896017206044386557996) (lf 12819095707) (lf 12819095707)) (node (lf 9445602264933327044768) (lf 1103486372243030036) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 128658095751330) (lf 909828290536620064) (lf 128658095751330) (lf 128658095751330)) (lf 3424633))) (node (node (node (lf 13221601413) (lf 1144019867797536832) (lf 13221601413) (lf 13221601413)) (node (lf 129204227498147) (lf 1008905280631341108) (lf 129204227498147) (lf 129204227498147)) (node (lf 112713566560397) (lf 7231871349203642138632) (lf 112713566560397) (lf 112713566560397)) (node (lf 8523817079) (lf 108864402407486) (lf 8523817079) (lf 8523817079))) (node (node (lf 5435957261) (lf 83569595187224) (lf 5435957261) (lf 5435957261)) (node (lf 1482931) (lf 112158239719496) (lf 1482931) (lf 1482931)) (node (lf 1531270608053633044) (lf 6272568606372032331796) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3244301)) (node (node (lf 7895918115861830975622) (lf 14227767368) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12013887643) (lf 1144031961552830550) (lf 12013887643) (lf 12013887643)) (node (lf 123710025195735) (lf 936849887629803542) (lf 123710025195735) (lf 123710025195735)) (lf 3162443)) (node (node (lf 123705863905425) (lf 864785693166534700) (lf 123705863905425) (lf 123705863905425)) (node (lf 1613893) (lf 16442982432) (lf 1613893) (lf 1613893)) (node (lf 13355938164155175485482) (lf 96768029491236) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 117656804573195))) (node (node (node (lf 9740205138888510980100) (lf 117657073123414) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 103915460010125) (lf 954863183272247350) (lf 103915460010125) (lf 103915460010125)) (node (lf 6375989323) (lf 1071957875511640072) (lf 6375989323) (lf 6375989323)) (lf 25233924214)) (node (node (lf 7674638256168252833928) (lf 83570937593880) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 101716973625493) (lf 128650914381896) (lf 101716973625493) (lf 101716973625493)) (node (lf 122609976533143) (lf 6272631656766815633428) (lf 122609976533143) (lf 122609976533143)) (lf 3326231)) (node (node (lf 88520954912905) (lf 123159530176596) (lf 88520954912905) (lf 88520954912905)) (node (lf 12953575607) (lf 9371999954911015813216) (lf 12953575607) (lf 12953575607)) (node (lf 8265145767599913156766) (lf 6272640667264605274138) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3490135)) (node (node (lf 15235063971) (lf 8265096202707324796972) (lf 15235063971) (lf 15235063971)) (node (lf 47833655337027) (lf 1103492971191943216) (lf 47833655337027) (lf 47833655337027)) (node (lf 1639368545190641708) (lf 107763280150566) (lf 1639368545190641708) (lf 1639368545190641708)) (lf 83571944390680)))) (node (node (node (node (lf 1204357) (lf 819211) (lf 1204357) (lf 1204357)) (node (lf 30239724199971) (lf 9371765743541136310324) (lf 30239724199971) (lf 30239724199971)) (node (lf 58829979623499) (lf 5903588682303826657288) (lf 58829979623499) (lf 58829979623499)) (node (lf 17248936145) (lf 7305793455477668479024) (lf 17248936145) (lf 17248936145))) (node (node (lf 112709673787525) (lf 119856968712216) (lf 112709673787525) (lf 112709673787525)) (node (lf 12819226791) (lf 1053942376416755766) (lf 12819226791) (lf 12819226791)) (node (lf 12396576851988690042896) (lf 6493929530858903093260) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 1153061708850118846)) (node (node (lf 10182981044251920580612) (lf 112162266251316) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 135802102669463) (lf 9371999943915899535436) (lf 135802102669463) (lf 135802102669463)) (node (lf 122610245066955) (lf 12349243412) (lf 122610245066955) (lf 122610245066955)) (lf 3162411)) (node (node (lf 6375612447) (lf 128657893703776) (lf 6375612447) (lf 6375612447)) (node (lf 175926223028256) (lf 1103464381473275916) (lf 175926223028256) (lf 175926223028256)) (node (lf 1153045214564941984) (lf 122056126218266) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3244399))) (node (node (node (lf 2483101701) (lf 1008905281637974068) (lf 2483101701) (lf 2483101701)) (node (lf 1515685) (lf 954862085102796852) (lf 1515685) (lf 1515685)) (node (lf 8634058123378647646346) (lf 828750301493461000) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 2007251) (lf 1071964475802632260) (lf 2007251) (lf 2007251))) (node (node (lf 1695883) (lf 8043591147639215128600) (lf 1695883) (lf 1695883)) (node (lf 106114751766673) (lf 8634040102376557953088) (lf 106114751766673) (lf 106114751766673)) (node (lf 14698586323) (lf 7305703363693911605260) (lf 14698586323) (lf 14698586323)) (lf 3260675)) (node (node (lf 30238650343447) (lf 139650191573046) (lf 30238650343447) (lf 30238650343447)) (node (lf 12953526453) (lf 1053958869091172436) (lf 12953526453) (lf 12953526453)) (node (lf 53332690034775) (lf 8781343815899115896854) (lf 53332690034775) (lf 53332690034775)) (lf 3506497)) (node (node (lf 14966841503) (lf 7527091331768779194412) (lf 14966841503) (lf 14966841503)) (node (lf 5033730115) (lf 1103496267847827476) (lf 5033730115) (lf 5033730115)) (node (lf 61029808365639) (lf 7305793446681575456800) (lf 61029808365639) (lf 61029808365639)) (lf 3539321))) (node (node (node (lf 1105927) (lf 981896874993221643) (lf 1105927) (lf 1105927)) (node (lf 8633859947400709554314) (lf 98964100382772) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 121510062301325) (lf 6494019600652427411464) (lf 121510062301325) (lf 121510062301325)) (node (lf 8523800679) (lf 8781541999571487998020) (lf 8523800679) (lf 8523800679))) (node (node (lf 3288604689) (lf 8634031073187070640152) (lf 3288604689) (lf 3288604689)) (node (lf 12282388643) (lf 116556286296136) (lf 12282388643) (lf 12282388643)) (node (lf 1098999269653364932) (lf 7453160227091591118868) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3211535)) (node (node (lf 1253401) (lf 15704342600) (lf 1253401) (lf 1253401)) (node (lf 103366039781530) (lf 1008926171352268890) (lf 103366039781530) (lf 103366039781530)) (node (lf 140202833862871) (lf 107762206408726) (lf 140202833862871) (lf 140202833862871)) (lf 3342667)) (node (node (lf 1008894837821472912) (lf 954857684640268332) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 55530505183301) (lf 1103490771363348516) (lf 55530505183301) (lf 55530505183301)) (node (lf 129207851638955) (lf 107763145932836) (lf 129207851638955) (lf 129207851638955)) (lf 10201653272))) (node (node (node (lf 10268844169) (lf 123152013983751) (lf 10268844169) (lf 10268844169)) (node (lf 846773498580074636) (lf 963870382527004726) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 7449862223) (lf 108860778528776) (lf 7449862223) (lf 7449862223)) (lf 2105533)) (node (node (lf 1812127763) (lf 100067101294636) (lf 1812127763) (lf 1812127763)) (node (lf 9002839869819446395028) (lf 8634031101774372962380) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 999917328870719638) (lf 6272640663966070390804) (lf 999917328870719638) (lf 999917328870719638)) (lf 3244315)) (node (node (lf 828750302635278484) (lf 14228062292) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 106115691372719) (lf 139646433427556) (lf 106115691372719) (lf 106115691372719)) (node (lf 9371950412022486253726) (lf 6494019610548032061466) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3318163)) (node (node (lf 12013887651) (lf 8265105209906579554348) (lf 12013887651) (lf 12013887651)) (node (lf 56630687899719) (lf 1103489673596534846) (lf 56630687899719) (lf 56630687899719)) (node (lf 69826438324271) (lf 8781541983078813581350) (lf 69826438324271) (lf 69826438324271)) (lf 12080701492))))) (node (node (node (node (node (lf 155653) (lf 1105992) (lf 155653) (lf 155653)) (node (lf 55528894341157) (lf 9371927868729675431980) (lf 55528894341157) (lf 55528894341157)) (node (lf 963883583311200390) (lf 1103492972534120516) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 17114718443) (lf 882806693443436586) (lf 17114718443) (lf 17114718443))) (node (node (lf 352267) (lf 1144037459715145824) (lf 352267) (lf 352267)) (node (lf 7449485359) (lf 981884781036519478) (lf 7449485359) (lf 7449485359)) (node (lf 13893198023) (lf 8781650052977196253192) (lf 13893198023) (lf 13893198023)) (lf 2089087)) (node (node (lf 12013707411) (lf 117659287601196) (lf 12013707411) (lf 12013707411)) (node (lf 34638307581975) (lf 963882477154910284) (lf 34638307581975) (lf 34638307581975)) (node (lf 1794139) (lf 7453232284685629177876) (lf 1794139) (lf 1794139)) (lf 3277089)) (node (node (lf 1270031589404983306) (lf 128657222615126) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 12819292335) (lf 1103469878763061256) (lf 12819292335) (lf 12819292335)) (node (lf 1585320401457250336) (lf 7453277323980437848090) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3490145))) (node (node (node (lf 1597575) (lf 15704612970) (lf 1597575) (lf 1597575)) (node (lf 12282290339) (lf 1008905279020531764) (lf 12282290339) (lf 12282290339)) (node (lf 120410416455883) (lf 76974940848136) (lf 120410416455883) (lf 120410416455883)) (node (lf 1712305) (lf 108863462883376) (lf 1712305) (lf 1712305))) (node (node (lf 7527046280383705464964) (lf 139648178307096) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11215908654132681342992) (lf 8265060184905422045248) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 15101206733) (lf 7305604284502109274124) (lf 15101206733) (lf 15101206733)) (lf 17249067233)) (node (node (lf 117108257235077) (lf 128654940913716) (lf 117108257235077) (lf 117108257235077)) (node (lf 9076653869361651925158) (lf 8634058127770183745620) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 999920078253801626) (lf 8781532965983954173972) (lf 999920078253801626) (lf 999920078253801626)) (lf 3309873)) (node (node (lf 6375596055) (lf 983140) (lf 6375596055) (lf 6375596055)) (node (lf 106115557171361) (lf 16442818572) (lf 106115557171361) (lf 106115557171361)) (node (lf 7181475939) (lf 91270202834976) (lf 7181475939) (lf 7181475939)) (lf 3359091))) (node (node (node (lf 2483200005) (lf 98965107179572) (lf 2483200005) (lf 2483200005)) (node (lf 1515657) (lf 9371909858729212428340) (lf 1515657) (lf 1515657)) (node (lf 44535388921869) (lf 87970057289736) (lf 44535388921869) (lf 44535388921869)) (node (lf 1859795) (lf 936859785516154954) (lf 1859795) (lf 1859795))) (node (node (lf 1695903) (lf 7084369463003828371480) (lf 1695903) (lf 1695903)) (node (lf 1450129) (lf 1144019866924908608) (lf 1450129) (lf 1450129)) (node (lf 14430134419) (lf 12349177868) (lf 14430134419) (lf 14430134419)) (lf 3383707)) (node (node (lf 84023517546408279781031942) (lf 123158187999296) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12819341483) (lf 9371927891819419615318) (lf 12819341483) (lf 12819341483)) (node (lf 69825498701855) (lf 6493992586751244533782) (lf 69825498701855) (lf 69825498701855)) (lf 3211591)) (node (node (lf 53330676293649) (lf 819749696892747820) (lf 53330676293649) (lf 53330676293649)) (node (lf 15235326147) (lf 16442900502) (lf 15235326147) (lf 15235326147)) (node (lf 65427854647335) (lf 108862389141536) (lf 65427854647335) (lf 65427854647335)) (lf 3383707))) (node (node (node (lf 1122439) (lf 981901273039798283) (lf 1122439) (lf 1122439)) (node (lf 26941055082509) (lf 8633941017687197483062) (lf 26941055082509) (lf 26941055082509)) (node (lf 990904631520952460) (lf 7674638242969750470664) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7986667575) (lf 122059079008326) (lf 7986667575) (lf 7986667575))) (node (node (lf 14026940557) (lf 9371909843336049639448) (lf 14026940557) (lf 14026940557)) (node (lf 29140480991253) (lf 1144031961552699464) (lf 29140480991253) (lf 29140480991253)) (node (lf 1761367) (lf 6125039689778361270292) (lf 1761367) (lf 1761367)) (lf 3195157)) (node (node (lf 1261025489527685140) (lf 123158993305676) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 12953559221) (lf 123152148234336) (lf 12953559221) (lf 12953559221)) (node (lf 140202699612375) (lf 122055857782806) (lf 140202699612375) (lf 140202699612375)) (lf 3391829)) (node (node (lf 1335331) (lf 7822338316140471222316) (lf 1335331) (lf 1335331)) (node (lf 117111747289283) (lf 1103486373450989606) (lf 117111747289283) (lf 117111747289283)) (node (lf 1071985919098699946) (lf 7305703377987562766374) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 810731505138958360)))) (node (node (node (node (lf 286731) (lf 14228185172) (lf 286731) (lf 286731)) (node (lf 11611185315) (lf 9371954890327439704108) (lf 11611185315) (lf 11611185315)) (node (lf 963883583311200390) (lf 16443293766) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 17114718383) (lf 107763548586026) (lf 17114718383) (lf 17114718383))) (node (node (lf 1400971) (lf 139646433263627) (lf 1400971) (lf 1400971)) (node (lf 7449600047) (lf 9371954895824997842998) (lf 7449600047) (lf 7449600047)) (node (lf 16040714439) (lf 6272559594774731063308) (lf 16040714439) (lf 16040714439)) (lf 1720444884563509310)) (node (node (lf 12013756563) (lf 11543560236) (lf 12013756563) (lf 12013756563)) (node (lf 11437512780695877238806) (lf 8634058123372137234508) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1558297154224275482) (lf 7231889370199221420052) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3309861)) (node (node (lf 14698143899) (lf 14630551642) (lf 14698143899) (lf 14698143899)) (node (lf 17114325151) (lf 1103486371437723656) (lf 17114325151) (lf 17114325151)) (node (lf 141302345490641) (lf 7305793443383040573466) (lf 141302345490641) (lf 141302345490641)) (lf 3506533))) (node (node (node (lf 1335443) (lf 918828887084204043) (lf 1335443) (lf 1335443)) (node (lf 12416508069) (lf 8265060178308352278580) (lf 12416508069) (lf 12416508069)) (node (lf 129207314784459) (lf 8191029983444245594120) (lf 129207314784459) (lf 129207314784459)) (node (lf 974899) (lf 130853695766576) (lf 974899) (lf 974899))) (node (node (lf 81605370723245044590002182) (lf 7895981166252251250712) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11879702701) (lf 8043735284817523802176) (lf 11879702701) (lf 11879702701)) (node (lf 1008921229322190992) (lf 7305631306099873546252) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 17248821441)) (node (node (lf 954846693886673028) (lf 116560447045686) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 9076653868811560468630) (lf 1008922872817385556) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14832853205) (lf 114359142055956) (lf 14832853205) (lf 14832853205)) (lf 3522869)) (node (node (lf 12819112095) (lf 15704457322) (lf 12819112095) (lf 12819112095)) (node (lf 9445602264933595545776) (lf 1103473178103300116) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7181459491) (lf 96767761055776) (lf 7181459491) (lf 7181459491)) (lf 3252619))) (node (node (node (lf 11074084997) (lf 100064618807350) (lf 11074084997) (lf 11074084997)) (node (lf 10994736874783047434250) (lf 9371927873127721943092) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 121510062301387) (lf 7305649318299359805448) (lf 121510062301387) (lf 121510062301387)) (node (lf 2007253) (lf 14899675230) (lf 2007253) (lf 2007253))) (node (node (lf 1140957193) (lf 8633941001194523066392) (lf 1140957193) (lf 1140957193)) (node (lf 3557187619) (lf 1008918473160097864) (lf 3557187619) (lf 3557187619)) (node (lf 1744981) (lf 108861046964236) (lf 1744981) (lf 1744981)) (lf 3293449)) (node (node (lf 118209782161559) (lf 12885884992) (lf 118209782161559) (lf 118209782161559)) (node (lf 12684976283) (lf 1053959967663226966) (lf 12684976283) (lf 12684976283)) (node (lf 69825364451359) (lf 7453250300183650320406) (lf 69825364451359) (lf 69825364451359)) (lf 3408201)) (node (node (lf 123705863954585) (lf 7527136367765052981292) (lf 123705863954585) (lf 123705863954585)) (node (lf 14161633475) (lf 1103490771094913056) (lf 14161633475) (lf 14161633475)) (node (lf 1925227) (lf 91270471270436) (lf 1925227) (lf 1925227)) (lf 83571943604235))) (node (node (node (lf 40133852209157) (lf 116554944118795) (lf 40133852209157) (lf 40133852209157)) (node (lf 103915460059301) (lf 918834386253217846) (lf 103915460059301) (lf 103915460059301)) (node (lf 6376005711) (lf 936849886690279432) (lf 6376005711) (lf 6376005711)) (node (lf 139654554370230) (lf 122059750096976) (lf 139654554370230) (lf 139654554370230))) (node (node (lf 11879587985) (lf 9371927857734559154200) (lf 11879587985) (lf 11879587985)) (node (lf 101716973740181) (lf 1144037459110920264) (lf 101716973740181) (lf 101716973740181)) (node (lf 12618104419007622332438) (lf 7453205263087864905748) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3227927)) (node (node (lf 101715094462613) (lf 13691191372) (lf 101715094462613) (lf 101715094462613)) (node (lf 69823350956087) (lf 1053965465221382240) (lf 69823350956087) (lf 69823350956087)) (node (lf 140202699579599) (lf 828750302701420570) (lf 140202699579599) (lf 140202699579599)) (lf 3539285)) (node (node (lf 2886000675) (lf 8633995055385167888428) (lf 2886000675) (lf 2886000675)) (node (lf 112163408068740) (lf 16443031590) (lf 112163408068740) (lf 112163408068740)) (node (lf 827469) (lf 12349390886) (lf 827469) (lf 827469)) (lf 1008889888475185176)))) (node (node (node (node (lf 77978150488493595035746308) (lf 14630469643) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12148056197) (lf 1053936878858616876) (lf 12148056197) (lf 12148056197)) (node (lf 44535120437257) (lf 16443375696) (lf 44535120437257) (lf 44535120437257)) (node (lf 2105583) (lf 882806693846089776) (lf 2105583) (lf 2105583))) (node (node (lf 9887797105876965343236) (lf 94568200896536) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 11745452199) (lf 1144014369366769718) (lf 11745452199) (lf 11745452199)) (node (lf 53331750412361) (lf 8781316788803793485836) (lf 53331750412361) (lf 53331750412361)) (lf 140204310257855)) (node (node (lf 46732801122323) (lf 100067638165556) (lf 46732801122323) (lf 46732801122323)) (node (lf 105015777091735) (lf 112158239916108) (lf 105015777091735) (lf 105015777091735)) (node (lf 122610379350219) (lf 7453277320681902964756) (lf 122610379350219) (lf 122610379350219)) (lf 3227943)) (node (node (lf 2214846491) (lf 139652607492186) (lf 2214846491) (lf 2214846491)) (node (lf 1581121) (lf 1103496267042521096) (lf 1581121) (lf 1581121)) (node (lf 141302345375905) (lf 8781541976481743814682) (lf 141302345375905) (lf 141302345375905)) (lf 3441003))) (node (node (node (lf 1089541) (lf 954862082686615563) (lf 1089541) (lf 1089541)) (node (lf 1368201) (lf 8043735278220454035508) (lf 1368201) (lf 1368201)) (node (lf 8043708269824413548682) (lf 7453178234893030866952) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1666396739890462770) (lf 936856486981271620) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1433745) (lf 6715425574329711493144) (lf 1433745) (lf 1433745)) (node (lf 12953460909) (lf 8634031095177303195712) (lf 12953460909) (lf 12953460909)) (node (lf 5704933443) (lf 90169349013516) (lf 5704933443) (lf 5704933443)) (lf 3219847)) (node (node (lf 954862087250813060) (lf 12214648886) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 12953526455) (lf 116556286427220) (lf 12953526455) (lf 12953526455)) (node (lf 14832804045) (lf 7305604289999667413014) (lf 14832804045) (lf 14832804045)) (lf 3309887)) (node (node (lf 14966579355) (lf 8264952087519248678956) (lf 14966579355) (lf 14966579355)) (node (lf 9445602263833815416992) (lf 1103489670777962516) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 6778806309) (lf 936849888300892192) (lf 6778806309) (lf 6778806309)) (lf 3449251))) (node (node (node (lf 11074183301) (lf 128651921014856) (lf 11074183301) (lf 11074183301)) (node (lf 15772000427) (lf 9371954894725486215220) (lf 15772000427) (lf 15772000427)) (node (lf 121509793849485) (lf 7305658325498614562824) (lf 121509793849485) (lf 121509793849485)) (node (lf 8121147495) (lf 114361960628286) (lf 8121147495) (lf 8121147495))) (node (node (lf 2214731785) (lf 83570937364504) (lf 2214731785) (lf 2214731785)) (node (lf 12148170915) (lf 1144026463994478664) (lf 12148170915) (lf 12148170915)) (node (lf 1531270608053633044) (lf 828744804740546580) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3260685)) (node (node (lf 7896026202252887867526) (lf 14630469704) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 104466222563498) (lf 1144031961552978006) (lf 104466222563498) (lf 104466222563498)) (node (lf 140202833862875) (lf 12349259798) (lf 140202833862875) (lf 140202833862875)) (lf 3195211)) (node (node (lf 123708011454617) (lf 864785694508711980) (lf 123708011454617) (lf 123708011454617)) (node (lf 46734143692867) (lf 1103512761327796256) (lf 46734143692867) (lf 46734143692867)) (node (lf 131407411962059) (lf 12349374500) (lf 131407411962059) (lf 131407411962059)) (lf 123154362793995))) (node (node (node (lf 9740205143286557491204) (lf 117656804704342) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 846773498580123812) (lf 8634031089679745056822) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 7449731147) (lf 104462731952136) (lf 7449731147) (lf 7449731147)) (lf 3080313)) (node (node (lf 1204243) (lf 1143997876692353048) (lf 1204243) (lf 1204243)) (node (lf 103915996881045) (lf 139646433427528) (lf 103915996881045) (lf 103915996881045)) (node (lf 135804653068439) (lf 6493992585651732906004) (lf 135804653068439) (lf 135804653068439)) (lf 3490073)) (node (node (lf 101715631349909) (lf 14227898452) (lf 101715631349909) (lf 101715631349909)) (node (lf 12953575599) (lf 1144037459111116896) (lf 12953575599) (lf 12953575599)) (node (lf 9371954918371161194654) (lf 7231871359099246788634) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3359067)) (node (node (lf 11476983971) (lf 954857685714108460) (lf 11476983971) (lf 11476983971)) (node (lf 56629748359235) (lf 16443113520) (lf 56629748359235) (lf 56629748359235)) (node (lf 1957999) (lf 7453376409769309945894) (lf 1957999) (lf 1957999)) (lf 1143997877296545816)))) (node (node (node (node (lf 1335429) (lf 1138788) (lf 1335429) (lf 1335429)) (node (lf 56628540137507) (lf 7822284277342989189172) (lf 56628540137507) (lf 56628540137507)) (node (lf 99739700883462732043010058) (lf 6051162634893771505672) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 17248936113) (lf 7674728336952530599984) (lf 17248936113) (lf 17248936113))) (node (node (lf 112711552868493) (lf 10201366552) (lf 112711552868493) (lf 112711552868493)) (node (lf 16040452263) (lf 1144014369366933558) (lf 16040452263) (lf 16040452263)) (node (lf 12396644407632502292496) (lf 82472767504396) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 1153061708849987774)) (node (node (lf 99516071190675) (lf 119858847760436) (lf 99516071190675) (lf 99516071190675)) (node (lf 105015642841255) (lf 963886875201421396) (lf 105015642841255) (lf 105015642841255)) (node (lf 122610245066907) (lf 1071957876316946452) (lf 122610245066907) (lf 122610245066907)) (lf 3195179)) (node (node (lf 2080595991) (lf 15033368672) (lf 2080595991) (lf 2080595991)) (node (lf 175926222913568) (lf 1103473177566429196) (lf 175926222913568) (lf 175926222913568)) (node (lf 9445746397716005126304) (lf 8781650062872800903194) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3285391))) (node (node (node (lf 4630585349) (lf 1008905279020367883) (lf 4630585349) (lf 4630585349)) (node (lf 1351817) (lf 9371900851529957670964) (lf 1351817) (lf 1351817)) (node (lf 8634058124478159274122) (lf 7231844327605877866504) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2007219) (lf 936857586492899398) (lf 2007219) (lf 2007219))) (node (node (lf 1302663) (lf 8264952076524132401176) (lf 1302663) (lf 1302663)) (node (lf 12953460909) (lf 8634058116775067467840) (lf 12953460909) (lf 12953460909)) (node (lf 14295916739) (lf 7674638245168773726220) (lf 14295916739) (lf 14295916739)) (lf 3318163)) (node (node (lf 47832447000599) (lf 12885491776) (lf 47832447000599) (lf 47832447000599)) (node (lf 106115288703129) (lf 9371999948313946046548) (lf 106115288703129) (lf 106115288703129)) (node (lf 53332690034767) (lf 828750302432985110) (lf 53332690034767) (lf 53332690034767)) (lf 3522881)) (node (node (lf 8191210140627843104918) (lf 7822239236948668891180) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 5033746499) (lf 16442884116) (lf 5033746499) (lf 5033746499)) (node (lf 61029808365607) (lf 7674728328156437577760) (lf 61029808365607) (lf 61029808365607)) (lf 3187075))) (node (node (node (lf 73735) (lf 1008918473160097803) (lf 73735) (lf 73735)) (node (lf 1417261) (lf 1144013269855141940) (lf 1417261) (lf 1417261)) (node (lf 121509793800333) (lf 7674611221371986198536) (lf 121509793800333) (lf 121509793800333)) (node (lf 8523800663) (lf 114362363281476) (lf 8523800663) (lf 8523800663))) (node (node (lf 5436219409) (lf 954846691940007960) (lf 5436219409) (lf 5436219409)) (node (lf 12282388627) (lf 1144030862041055304) (lf 12282388627) (lf 12282388627)) (node (lf 1098999269653364884) (lf 82473304375316) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3244303)) (node (node (lf 18143619768341) (lf 983112) (lf 18143619768341) (lf 18143619768341)) (node (lf 104465551409306) (lf 1053962166686482522) (lf 104465551409306) (lf 104465551409306)) (node (lf 123710025162911) (lf 108861718052886) (lf 123710025162911) (lf 123710025162911)) (lf 3178833)) (node (node (lf 1008911880453079192) (lf 981879282807144492) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 55531042054213) (lf 1103492970386636836) (lf 55531042054213) (lf 55531042054213)) (node (lf 130857656139978) (lf 7674737337554715590692) (lf 130857656139978) (lf 130857656139978)) (lf 10200743947))) (node (node (node (lf 684626317392527492) (lf 123154362826848) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1433647) (lf 963870382661222454) (lf 1433647) (lf 1433647)) (node (lf 14027448523) (lf 111059801817096) (lf 14027448523) (lf 14027448523)) (lf 2007261)) (node (node (lf 3422740499) (lf 105564659515436) (lf 3422740499) (lf 3422740499)) (node (lf 9002857884217955877012) (lf 954875279242330188) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1108007568553951382) (lf 6494001592850987663380) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3277083)) (node (node (lf 828746454143238280) (lf 139652204838996) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 106115691372703) (lf 139646433427558) (lf 106115691372703) (lf 106115691372703)) (node (lf 1843297) (lf 828755800259641370) (lf 1843297) (lf 1843297)) (lf 3342687)) (node (node (lf 15235113123) (lf 963864884968865836) (lf 15235113123) (lf 15235113123)) (node (lf 98530627489893313900199942) (lf 1103490773108179006) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 69826438291535) (lf 111061815083046) (lf 69826438291535) (lf 69826438291535)) (lf 12080021515))))) (node (node (node (node (node (lf 286725) (lf 1138760) (lf 286725) (lf 286725)) (node (lf 10773132750418740527108) (lf 1008900881242652716) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 113263053914246) (lf 16443277380) (lf 113263053914246) (lf 113263053914246)) (node (lf 16040943823) (lf 909828291207708714) (lf 16040943823) (lf 16040943823))) (node (node (lf 614411) (lf 9328967780) (lf 614411) (lf 614411)) (node (lf 4228243499) (lf 981884782378696758) (lf 4228243499) (lf 4228243499)) (node (lf 14966972619) (lf 5534689831825006821388) (lf 14966972619) (lf 14966972619)) (lf 69826438225983)) (node (node (lf 14161191059) (lf 119858310889516) (lf 14161191059) (lf 14161191059)) (node (lf 11437260579116744491030) (lf 8634040108973627719756) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 52232909840411) (lf 91269397528596) (lf 52232909840411) (lf 52232909840411)) (lf 3178789)) (node (node (lf 10404368998033136959498) (lf 14362280022) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 12819292319) (lf 1103472077786349576) (lf 12819292319) (lf 12819292319)) (node (lf 193520556703776) (lf 96767358402586) (lf 193520556703776) (lf 193520556703776)) (lf 3514795))) (node (node (node (lf 1204363) (lf 1106040) (lf 1204363) (lf 1204363)) (node (lf 12282355879) (lf 98964100153396) (lf 12282355879) (lf 12282355879)) (node (lf 129206509478091) (lf 81372987424776) (lf 129206509478091) (lf 129206509478091)) (node (lf 17248690353) (lf 111062486171696) (lf 17248690353) (lf 17248690353))) (node (node (lf 918828891648401546) (lf 6641602569237720039448) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1369121227842879504) (lf 918839883811356736) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 123709085556881) (lf 7453178237092054122508) (lf 123709085556881) (lf 123709085556881)) (lf 17249067201)) (node (node (lf 117110136316053) (lf 12080578612) (lf 117110136316053) (lf 117110136316053)) (node (lf 9076653869361651925142) (lf 981901275053113428) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 990912328639266970) (lf 108861583835156) (lf 990912328639266970) (lf 990912328639266970)) (lf 3375413)) (node (node (lf 6375858207) (lf 17046683748) (lf 6375858207) (lf 6375858207)) (node (lf 106115288670369) (lf 1103512759985618956) (lf 106115288670369) (lf 106115288670369)) (node (lf 7181492323) (lf 93469226123296) (lf 7181492323) (lf 7181492323)) (lf 3391859))) (node (node (node (lf 4630683653) (lf 100062269456395) (lf 4630683653) (lf 4630683653)) (node (lf 828759099600830600) (lf 8265123228703135580212) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 42336231399437) (lf 6272631650169745866760) (lf 42336231399437) (lf 42336231399437)) (node (lf 1859763) (lf 13557497930) (lf 1859763) (lf 1859763))) (node (node (lf 1695919) (lf 8264961083723387158552) (lf 1695919) (lf 1695919)) (node (lf 12953460881) (lf 9371999937318829768768) (lf 12953460881) (lf 12953460881)) (node (lf 14698569923) (lf 7305766414088694906892) (lf 14698569923) (lf 14698569923)) (lf 3178761)) (node (node (lf 100615582834835) (lf 12885721152) (lf 100615582834835) (lf 100615582834835)) (node (lf 12819341467) (lf 1008923970986836054) (lf 12819341467) (lf 12819341467)) (node (lf 52232909938767) (lf 90170020102166) (lf 52232909938767) (lf 52232909938767)) (lf 3227975)) (node (node (lf 10625612834976808763408) (lf 8633895976193365557292) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 13624729795) (lf 1103472079396962336) (lf 13624729795) (lf 13624729795)) (node (lf 13208400242012121219142) (lf 114359947362336) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3408255))) (node (node (node (lf 1237127) (lf 1008922873824018516) (lf 1237127) (lf 1237127)) (node (lf 3288703013) (lf 9371810780636921724982) (lf 3288703013) (lf 3288703013)) (node (lf 990906280989720716) (lf 96766150443016) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 17114783959) (lf 130855172161606) (lf 17114783959) (lf 17114783959))) (node (node (lf 10805715081) (lf 8265123213309972791320) (lf 10805715081) (lf 10805715081)) (node (lf 169328347856932) (lf 1008926169741606984) (lf 169328347856932) (lf 169328347856932)) (node (lf 52232641372183) (lf 6272613642368306118676) (lf 52232641372183) (lf 52232641372183)) (lf 3227925)) (node (node (lf 1261025489527685128) (lf 13691027532) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 12953559213) (lf 1053965465221365856) (lf 12953559213) (lf 12953559213)) (node (lf 122610245099679) (lf 130851950936086) (lf 122610245099679) (lf 122610245099679)) (lf 3424597)) (node (node (lf 2617548835) (lf 8043699245025388494892) (lf 2617548835) (lf 2617548835)) (node (lf 117111747289221) (lf 1103489671985922086) (lf 117111747289221) (lf 117111747289221)) (node (lf 876645) (lf 96768163708966) (lf 876645) (lf 876645)) (lf 918817895927611416)))) (node (node (node (node (lf 548875) (lf 14228217940) (lf 548875) (lf 548875)) (node (lf 12148056227) (lf 1053936877919043628) (lf 12148056227) (lf 12148056227)) (node (lf 44535120453701) (lf 1103512763877933126) (lf 44535120453701) (lf 44535120453701)) (node (lf 140203773485263) (lf 7674737340853250474026) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1663115) (lf 9060679782) (lf 1663115) (lf 1663115)) (node (lf 11879702699) (lf 100062404050998) (lf 11879702699) (lf 11879702699)) (node (lf 16040845519) (lf 7231790286609372577804) (lf 16040845519) (lf 16040845519)) (lf 141304358953199)) (node (node (lf 14161240211) (lf 128654404042796) (lf 14161240211) (lf 14161240211)) (node (lf 11437512784544503480342) (lf 1008918473428697164) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1558297154224209946) (lf 7453250299084138692628) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3326245)) (node (node (lf 14698111123) (lf 14630568026) (lf 14698111123) (lf 14698111123)) (node (lf 140200551833775) (lf 1103489669972656136) (lf 140200551833775) (lf 140200551833775)) (node (lf 123710025113761) (lf 107762474844186) (lf 123710025113761) (lf 123710025113761)) (lf 3359079))) (node (node (node (lf 1597587) (lf 981879282806915083) (lf 1597587) (lf 1597587)) (node (lf 1368229) (lf 918833286741590068) (lf 1368229) (lf 1368229)) (node (lf 120410416439491) (lf 6125012661583527231496) (lf 120410416439491) (lf 120410416439491)) (node (lf 811091) (lf 12752191550) (lf 811091) (lf 811091))) (node (node (lf 1187979) (lf 8264916047727113371672) (lf 1187979) (lf 1187979)) (node (lf 11879702701) (lf 8265096213702441074752) (lf 11879702701) (lf 11879702701)) (node (lf 1728595) (lf 7453205258689818394636) (lf 1728595) (lf 1728595)) (lf 3162371)) (node (node (lf 954862087250813074) (lf 119858981978166) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 106115288719541) (lf 9371954912317672259668) (lf 106115288719541) (lf 106115288719541)) (node (lf 14832853197) (lf 122055723565076) (lf 14832853197) (lf 14832853197)) (lf 3359031)) (node (node (lf 14966595743) (lf 139653681234026) (lf 14966595743) (lf 14966595743)) (node (lf 9445602264933595545760) (lf 1103478675661520916) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 15772442819) (lf 882806692772347936) (lf 15772442819) (lf 15772442819)) (lf 3375481))) (node (node (node (lf 10000375941) (lf 963875882433953856) (lf 10000375941) (lf 10000375941)) (node (lf 11745468587) (lf 1008905279289163828) (lf 11745468587) (lf 11745468587)) (node (lf 114912724082829) (lf 7674584199774221926408) (lf 114912724082829) (lf 114912724082829)) (node (lf 2007221) (lf 15973417070) (lf 2007221) (lf 2007221))) (node (node (lf 2214731789) (lf 864774699392434200) (lf 2214731789) (lf 2214731789)) (node (lf 3557187603) (lf 112156897542216) (lf 3557187603) (lf 3557187603)) (node (lf 186922681647172) (lf 122055186694156) (lf 186922681647172) (lf 186922681647172)) (lf 3178765)) (node (node (lf 118209782145171) (lf 139650862661696) (lf 118209782145171) (lf 118209782145171)) (node (lf 12819259563) (lf 117655798054998) (lf 12819259563) (lf 12819259563)) (node (lf 105784551419033653416149022) (lf 7305703369191469744150) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3424585)) (node (node (lf 123708011454623) (lf 7822284272944942678060) (lf 123708011454623) (lf 123708011454623)) (node (lf 15235375299) (lf 1103492970118201376) (lf 15235375299) (lf 15235375299)) (node (lf 7449960523) (lf 7453250307880231714852) (lf 7449960523) (lf 7449960523)) (lf 100064618266635))) (node (node (node (lf 9739988966106397196292) (lf 116557293076564) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 95119232770189) (lf 8633995060882726027318) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449747535) (lf 12349145096) (lf 7449747535) (lf 7449747535)) (node (lf 25233924214) (lf 130855843250256) (lf 25233924214) (lf 25233924214))) (node (node (lf 14027071633) (lf 9371954879332323426328) (lf 14027071633) (lf 14027071633)) (node (lf 99517816152213) (lf 128649974808648) (lf 99517816152213) (lf 99517816152213)) (node (lf 12618104422856248573974) (lf 87970862596116) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3277079)) (node (node (lf 88520954929289) (lf 139651667968076) (lf 88520954929289) (lf 88520954929289)) (node (lf 69823350956079) (lf 123153356210272) (lf 69823350956079) (lf 69823350956079)) (node (lf 140202699579551) (lf 7305631313796454940698) (lf 140202699579551) (lf 140202699579551)) (lf 3359063)) (node (node (lf 11476967587) (lf 918828890037256236) (lf 11476967587) (lf 11476967587)) (node (lf 116561454579844) (lf 1103489672657010736) (lf 116561454579844) (lf 116561454579844)) (node (lf 827437) (lf 7305793449980110340134) (lf 827437) (lf 827437)) (lf 83571944226840)))) (node (node (node (node (lf 1106053) (lf 819207) (lf 1106053) (lf 1106053)) (node (lf 810742502000967812) (lf 7084369478396991160372) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1477224663142154308) (lf 16443490398) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 1958097) (lf 936849889374634032) (lf 1958097) (lf 1958097))) (node (node (lf 81000834017446539126980612) (lf 10201137176) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12819226795) (lf 100063612026934) (lf 12819226795) (lf 12819226795)) (node (lf 53331750395977) (lf 6051207673089068548108) (lf 53331750395977) (lf 53331750395977)) (lf 140203773386943)) (node (node (lf 46732801155093) (lf 105565196386356) (lf 46732801155093) (lf 46732801155093)) (node (lf 135802505339063) (lf 1144026463994675276) (lf 135802505339063) (lf 135802505339063)) (node (lf 122610379350171) (lf 96766955749396) (lf 122610379350171) (lf 122610379350171)) (lf 3309863)) (node (node (lf 2214846487) (lf 15033204832) (lf 2214846487) (lf 2214846487)) (node (lf 35738356162593) (lf 16442785800) (lf 35738356162593) (lf 35738356162593)) (node (lf 1153045214564942032) (lf 114359544709146) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3342701))) (node (node (node (lf 872488965) (lf 963869285364187188) (lf 872488965) (lf 872488965)) (node (lf 1450149) (lf 8265096207105371308084) (lf 1450149) (lf 1450149)) (node (lf 8634004080183119200394) (lf 84671522357256) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 2023669) (lf 13154844740) (lf 2023669) (lf 2023669))) (node (node (lf 1695889) (lf 7084360455804573614104) (lf 1695889) (lf 1695889)) (node (lf 11879686289) (lf 954868682172563520) (lf 11879686289) (lf 11879686289)) (node (lf 6107619411) (lf 828755799320117260) (lf 6107619411) (lf 6107619411)) (lf 3227907)) (node (node (lf 1237015) (lf 128655075131446) (lf 1237015) (lf 1237015)) (node (lf 106115288719513) (lf 1144030862041186388) (lf 106115288719513) (lf 106115288719513)) (node (lf 1008927827197329612) (lf 7453178242589612261398) (lf 1008927827197329612) (lf 1008927827197329612)) (lf 3350935)) (node (node (lf 12819095703) (lf 810742497637990444) (lf 12819095703) (lf 12819095703)) (node (lf 1597507) (lf 1103490770289606676) (lf 1597507) (lf 1597507)) (node (lf 6778560549) (lf 12349341728) (lf 6778560549) (lf 6778560549)) (lf 3473785))) (node (node (node (lf 13221666949) (lf 954875276826345483) (lf 13221666949) (lf 13221666949)) (node (lf 15772016811) (lf 98962892423220) (lf 15772016811) (lf 15772016811)) (node (lf 121510062301381) (lf 7674593206973476683784) (lf 121510062301381) (lf 121510062301381)) (node (lf 8121147479) (lf 130854635290686) (lf 8121147479) (lf 8121147479))) (node (node (lf 3288473609) (lf 918817893578801176) (lf 3288473609) (lf 3288473609)) (node (lf 12148170899) (lf 116554944118856) (lf 12148170899) (lf 12148170899)) (node (lf 186922681532436) (lf 7231799298206673846292) (lf 186922681532436) (lf 186922681532436)) (lf 3293453)) (node (node (lf 7896026205551489900678) (lf 15033172040) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 104466222563482) (lf 1008926170010091610) (lf 104466222563482) (lf 104466222563482)) (node (lf 123710025195679) (lf 7305766419586253045782) (lf 123710025195679) (lf 123710025195679)) (lf 3244363)) (node (node (lf 123708011454609) (lf 9371810775139363586092) (lf 123708011454609) (lf 123708011454609)) (node (lf 55531042021443) (lf 1103473179177041956) (lf 55531042021443) (lf 55531042021443)) (node (lf 131407411962027) (lf 7305793448880598712356) (lf 131407411962027) (lf 131407411962027)) (lf 9060679691))) (node (node (node (lf 9731907717) (lf 117656804851798) (lf 9731907717) (lf 9731907717)) (node (lf 846773498580123788) (lf 954863184614424630) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 6375989319) (lf 8191210127429340741640) (lf 6375989319) (lf 6375989319)) (lf 2105589)) (node (node (lf 1543675923) (lf 1053925883742339096) (lf 1543675923) (lf 1543675923)) (node (lf 9002857885867424759972) (lf 8265096220299510841420) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804116066455) (lf 7231862348601457147924) (lf 135804116066455) (lf 135804116066455)) (lf 3162395)) (node (node (lf 6789122479188201341064) (lf 14227914836) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12953575583) (lf 128650914381924) (lf 12953575583) (lf 12953575583)) (node (lf 9371954918371161129118) (lf 7674593216869081333786) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3391835)) (node (node (lf 12013854883) (lf 954857685848326188) (lf 12013854883) (lf 12013854883)) (node (lf 47834058006599) (lf 1103512762401538096) (lf 47834058006599) (lf 47834058006599)) (node (lf 69826438324327) (lf 7674737338654227218470) (lf 69826438324327) (lf 69826438324327)) (lf 1143997876691730443)))) (node (node (node (node (lf 1597573) (lf 835595) (lf 1597573) (lf 1597573)) (node (lf 56628540203047) (lf 8043645206227906461748) (lf 56628540203047) (lf 56628540203047)) (node (lf 99740291179273090748661770) (lf 6272523563778688778248) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040730801) (lf 107763951239216) (lf 16040730801) (lf 16040730801))) (node (node (lf 112711552835717) (lf 10201382936) (lf 112711552835717) (lf 112711552835717)) (node (lf 16040583343) (lf 105561169920064) (lf 16040583343) (lf 16040583343)) (node (lf 123709085573325) (lf 6125012663782550487052) (lf 123709085573325) (lf 123709085573325)) (lf 1153061708313116862)) (node (node (lf 117108257235091) (lf 123157382692916) (lf 117108257235091) (lf 117108257235091)) (node (lf 105015642742935) (lf 8634040113371674230868) (lf 105015642742935) (lf 105015642742935)) (node (lf 122610245001371) (lf 104463537258516) (lf 122610245001371) (lf 122610245001371)) (lf 3178801)) (node (node (lf 4228112411) (lf 139653010145376) (lf 4228112411) (lf 4228112411)) (node (lf 106115691421881) (lf 1103486371706159116) (lf 106115691421881) (lf 106115691421881)) (node (lf 1153045214564843680) (lf 7305649331493499338784) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3309935))) (node (node (node (lf 1409392645) (lf 1008905281906409524) (lf 1409392645) (lf 1409392645)) (node (lf 12416589961) (lf 8043744285419708792884) (lf 12416589961) (lf 12416589961)) (node (lf 1679437) (lf 7305631303900850290696) (lf 1679437) (lf 1679437)) (node (lf 2023651) (lf 13289062470) (lf 2023651) (lf 2023651))) (node (node (lf 1433735) (lf 810731502521712664) (lf 1433735) (lf 1433735)) (node (lf 11879686289) (lf 1008911876358930496) (lf 11879686289) (lf 11879686289)) (node (lf 14295916691) (lf 882806691430170636) (lf 14295916691) (lf 14295916691)) (lf 3449251)) (node (node (lf 84022336846697872777953286) (lf 112163071557696) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12416622745) (lf 981902373222563926) (lf 12416622745) (lf 12416622745)) (node (lf 69825498701915) (lf 7305631311597431685142) (lf 69825498701915) (lf 69825498701915)) (lf 3547567)) (node (node (lf 1318945) (lf 7896026213243641315372) (lf 1318945) (lf 1318945)) (node (lf 13356277955) (lf 1103503964429336596) (lf 13356277955) (lf 13356277955)) (node (lf 56631493189671) (lf 107762877497376) (lf 56631493189671) (lf 56631493189671)) (lf 3219847))) (node (node (node (lf 188423) (lf 112156897542155) (lf 188423) (lf 188423)) (node (lf 26941055131685) (lf 1144013269855158324) (lf 26941055131685) (lf 26941055131685)) (node (lf 990906280989769924) (lf 93467615510536) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 8523800631) (lf 122058944790596) (lf 8523800631) (lf 8523800631))) (node (node (lf 9731940489) (lf 8043744270026546003992) (lf 9731940489) (lf 9731940489)) (node (lf 1466531) (lf 981902372551442504) (lf 1466531) (lf 1466531)) (node (lf 1098995421161226388) (lf 8781325800401094754324) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3260687)) (node (node (lf 13745439023113) (lf 17046683720) (lf 13745439023113) (lf 13745439023113)) (node (lf 1581245) (lf 119854821310554) (lf 1581245) (lf 1581245)) (node (lf 140202833862863) (lf 8191246163922941165590) (lf 140202833862863) (lf 140202833862863)) (lf 3244369)) (node (node (lf 1008911880453079184) (lf 94564711465004) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 55531042086981) (lf 16443015204) (lf 55531042086981) (lf 55531042086981)) (node (lf 130857656139946) (lf 108862657576996) (lf 130857656139946) (lf 130857656139946)) (lf 10201686040))) (node (node (node (lf 1138699) (lf 123154362843232) (lf 1138699) (lf 1138699)) (node (lf 3288719403) (lf 8634040096878999814198) (lf 3288719403) (lf 3288719403)) (node (lf 14027448519) (lf 114358336749576) (lf 14027448519) (lf 14027448519)) (lf 2007229)) (node (node (lf 5570224147) (lf 11543314476) (lf 5570224147) (lf 5570224147)) (node (lf 9002857885867424645268) (lf 9371900864724097204300) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1108003719927611542) (lf 828753600833699860) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3326235)) (node (node (lf 828750302635278472) (lf 119861129461846) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 140200686117047) (lf 1144042956669255786) (lf 140200686117047) (lf 140200686117047)) (node (lf 53332689952801) (lf 7453250302382673575962) (lf 53332689952801) (lf 53332689952801)) (lf 3375457)) (node (node (lf 8338730055520019054755) (lf 9371909854331165917228) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 98531217785703672605851654) (lf 1103492972131467326) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 69826438291503) (lf 114360350015526) (lf 69826438291503) (lf 69826438291503)) (lf 12080734260))))) (node (node (node (node (node (lf 548869) (lf 13690830855) (lf 548869) (lf 548869)) (node (lf 10773348923200854310916) (lf 1008900881376870444) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 117661100425350) (lf 1103512763743715396) (lf 117661100425350) (lf 117661100425350)) (node (lf 16040943791) (lf 12349423658) (lf 16040943791) (lf 16040943791))) (node (node (lf 1155211) (lf 128649974808587) (lf 1155211) (lf 1155211)) (node (lf 4228243495) (lf 1008906378800791606) (lf 4228243495) (lf 4228243495)) (node (lf 16040714443) (lf 5903624713299868942348) (lf 16040714443) (lf 16040714443)) (lf 1720444884563640414)) (node (node (lf 10403111059) (lf 123156845821996) (lf 10403111059) (lf 10403111059)) (node (lf 11437512784544503578662) (lf 963882478497087564) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 50033349713947) (lf 8781397857995132813332) (lf 50033349713947) (lf 50033349713947)) (lf 3195173)) (node (node (lf 10404368998033136959498) (lf 139652339056726) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 17114325175) (lf 1103473177297993736) (lf 17114325175) (lf 17114325175)) (node (lf 123710025212113) (lf 855785094605422618) (lf 123710025212113) (lf 123710025212113)) (lf 3539297))) (node (node (node (lf 1335435) (lf 983051) (lf 1335435) (lf 1335435)) (node (lf 819750800901554310) (lf 1144013269854912564) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 120410282221763) (lf 7305586267904576503816) (lf 120410282221763) (lf 120410282221763)) (node (lf 140753461969072) (lf 114361021104176) (lf 140753461969072) (lf 140753461969072))) (node (node (lf 918828891447050372) (lf 774702703623634968) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11215908654132681342992) (lf 8633995066380284166208) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14027432081) (lf 8781343810401557757964) (lf 14027432081) (lf 14027432081)) (lf 2105569)) (node (node (lf 117110136283269) (lf 139650057355316) (lf 117110136283269) (lf 117110136283269)) (node (lf 9076626847213796245654) (lf 1008922871475208276) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 999919527894007962) (lf 111060607123476) (lf 999919527894007962) (lf 999919527894007962)) (lf 3391797)) (node (node (lf 10805829787) (lf 15704342630) (lf 10805829787) (lf 10805829787)) (node (lf 141300197695649) (lf 1103469879568367636) (lf 141300197695649) (lf 141300197695649)) (node (lf 6913024067) (lf 828759099197227040) (lf 6913024067) (lf 6913024067)) (lf 3424627))) (node (node (node (lf 9463472261) (lf 100064887078966) (lf 9463472261) (lf 9463472261)) (node (lf 10994466657705893576714) (lf 981883681524891700) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 44535388872717) (lf 6493992579054663139336) (lf 44535388872717) (lf 44535388872717)) (node (lf 1728691) (lf 13960151120) (lf 1728691) (lf 1728691))) (node (node (lf 7600842271574581133446) (lf 8633895965198249279512) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1466419) (lf 963882476215304264) (lf 1466419) (lf 1466419)) (node (lf 14698569875) (lf 7305793435686459179020) (lf 14698569875) (lf 14698569875)) (lf 3211529)) (node (node (lf 100615985504407) (lf 12885737536) (lf 100615985504407) (lf 100615985504407)) (node (lf 12685041835) (lf 8634085150467459645526) (lf 12685041835) (lf 12685041835)) (node (lf 69825364451415) (lf 91269531746326) (lf 69825364451415) (lf 69825364451415)) (lf 3293511)) (node (node (lf 10625756950164884619280) (lf 819749698234925100) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 14161600707) (lf 1103473178908606496) (lf 14161600707) (lf 14161600707)) (node (lf 13208400242012121219110) (lf 122056528871456) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3441023))) (node (node (node (lf 1368199) (lf 1008922874092453972) (lf 1368199) (lf 1368199)) (node (lf 97318390292645) (lf 1053942375476953142) (lf 97318390292645) (lf 97318390292645)) (node (lf 5436465227) (lf 882806691161735176) (lf 5436465227) (lf 5436465227)) (node (lf 17114783927) (lf 122059347443786) (lf 17114783927) (lf 17114783927))) (node (node (lf 11879456905) (lf 8634058094784834912280) (lf 11879456905) (lf 11879456905)) (node (lf 169328347856916) (lf 1144034160575987784) (lf 169328347856916) (lf 169328347856916)) (node (lf 12618104422856248672326) (lf 828750302298767380) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3162391)) (node (node (lf 88520954929301) (lf 13691043916) (lf 88520954929301) (lf 88520954929301)) (node (lf 12685058221) (lf 123153356193888) (lf 12685058221) (lf 12685058221)) (node (lf 140202699612367) (lf 6125039693076896153626) (lf 140202699612367) (lf 140202699612367)) (lf 3473749)) (node (node (lf 2885984291) (lf 8265060173910305767468) (lf 2885984291) (lf 2885984291)) (node (lf 116561924366530) (lf 1103490771497566246) (lf 116561924366530) (lf 116561924366530)) (node (lf 876621) (lf 882806693175001126) (lf 876621) (lf 876621)) (lf 954846692946640920)))) (node (node (node (node (lf 286739) (lf 14362402902) (lf 286739) (lf 286739)) (node (lf 12148121765) (lf 94566053871660) (lf 12148121765) (lf 12148121765)) (node (lf 40136939708425) (lf 16443326538) (lf 40136939708425) (lf 40136939708425)) (node (lf 140203773485231) (lf 108863060230186) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1155085) (lf 128651921129578) (lf 1155085) (lf 1155085)) (node (lf 12819243183) (lf 1053942375477182518) (lf 12819243183) (lf 12819243183)) (node (lf 8781650092566125297862) (lf 7453151215494289850380) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 141304358887615)) (node (node (lf 7748434236364146507923) (lf 11543707692) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107957911) (lf 8634085144969901506636) (lf 101717107957911) (lf 101717107957911)) (node (lf 1558295504352788506) (lf 7231916391796985692180) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3162407)) (node (node (lf 981871590588432522) (lf 128657491050586) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 140200551833759) (lf 1103490769484300296) (lf 140200551833759) (lf 140200551833759)) (node (lf 141302345490593) (lf 108861986488346) (lf 141302345490593) (lf 141302345490593)) (lf 3457383))) (node (node (node (lf 1597603) (lf 94564711235595) (lf 1597603) (lf 1597603)) (node (lf 1450151) (lf 918833288083767348) (lf 1450151) (lf 1450151)) (node (lf 129206509461699) (lf 6272586614173472079880) (lf 129206509461699) (lf 129206509461699)) (node (lf 811059) (lf 891820490707484740) (lf 811059) (lf 811059))) (node (node (lf 1187975) (lf 774702706844860440) (lf 1187975) (lf 1187975)) (node (lf 1450159) (lf 954868680830386240) (lf 1450159) (lf 1450159)) (node (lf 5839167571) (lf 87970325725196) (lf 5839167571) (lf 5839167571)) (lf 3187075)) (node (node (lf 7822230218758660702340) (lf 123157516910646) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12416639157) (lf 116555078467668) (lf 12416639157) (lf 12416639157)) (node (lf 15101305045) (lf 6125012669280108625942) (lf 15101305045) (lf 15101305045)) (lf 3522871)) (node (node (lf 10671579287) (lf 7527082324569524437036) (lf 10671579287) (lf 10671579287)) (node (lf 9445602264933595480224) (lf 134702523645972) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 15772442787) (lf 891813892027105312) (lf 15772442787) (lf 15772442787)) (lf 3408249))) (node (node (node (lf 11074117765) (lf 105562176946240) (lf 11074117765) (lf 11074117765)) (node (lf 11611234467) (lf 1008905279423381556) (lf 11611234467) (lf 11611234467)) (node (lf 121509793849541) (lf 90169080578056) (lf 121509793849541) (lf 121509793849541)) (node (lf 2023543) (lf 107764890763326) (lf 2023543) (lf 2023543))) (node (node (lf 3288473613) (lf 918817891968155672) (lf 3288473613) (lf 3288473613)) (node (lf 12282405043) (lf 1053954470104891464) (lf 12282405043) (lf 12282405043)) (node (lf 186922681647124) (lf 6124994653782087483412) (lf 186922681647124) (lf 186922681647124)) (lf 3195149)) (node (node (lf 6715326495144419672198) (lf 13690830920) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12819194011) (lf 1144031961552814166) (lf 12819194011) (lf 12819194011)) (node (lf 105785658228184424395685918) (lf 96767089967126) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3457353)) (node (node (lf 106113677861009) (lf 8043645201829859950636) (lf 106113677861009) (lf 106113677861009)) (node (lf 8338874188302428700867) (lf 1103496268653133856) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 61030076604459) (lf 7305703376888051138596) (lf 61030076604459) (lf 61030076604459)) (lf 112159246352395))) (node (node (node (lf 79791760533807327459983364) (lf 1008923973335646294) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 103915728511141) (lf 918834387595395126) (lf 103915728511141) (lf 103915728511141)) (node (lf 5302214727) (lf 999900281473581064) (lf 5302214727) (lf 5302214727)) (node (lf 25233924214) (lf 130856782774366) (lf 25233924214) (lf 25233924214))) (node (node (lf 14027202705) (lf 83569729634328) (lf 14027202705) (lf 14027202705)) (node (lf 103916265447573) (lf 8053882952) (lf 103916265447573) (lf 103916265447573)) (node (lf 135804653068487) (lf 8781370836397368541204) (lf 135804653068487) (lf 135804653068487)) (lf 3293463)) (node (node (lf 101715631349911) (lf 119860995244116) (lf 101715631349911) (lf 101715631349911)) (node (lf 11732696719070564040734) (lf 1053965466160939104) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 9371954918371161194702) (lf 7453205266386399789082) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3424599)) (node (node (lf 12013838499) (lf 9371864818334892130348) (lf 12013838499) (lf 12013838499)) (node (lf 116561924366468) (lf 1103490772168654896) (lf 116561924366468) (lf 116561924366468)) (node (lf 630829) (lf 7674728331454972461094) (lf 630829) (lf 630829)) (lf 83571944243224)))) (node (node (node (node (lf 1138821) (lf 1106020) (lf 1138821) (lf 1138821)) (node (lf 1368103) (lf 8264961099116549947444) (lf 1368103) (lf 1368103)) (node (lf 1663051) (lf 16443621486) (lf 1663051) (lf 1663051)) (node (lf 1958065) (lf 12349472816) (lf 1958065) (lf 1958065))) (node (node (lf 95117487743109) (lf 117657945423896) (lf 95117487743109) (lf 95117487743109)) (node (lf 16040452267) (lf 1144014369366786102) (lf 16040452267) (lf 16040452267)) (node (lf 53331750363153) (lf 6272568601973985820684) (lf 53331750363153) (lf 53331750363153)) (lf 1153061708850118878)) (node (node (lf 46732801122309) (lf 12080185396) (lf 46732801122309) (lf 46732801122309)) (node (lf 135802102669479) (lf 1053954471044661324) (lf 135802102669479) (lf 135802102669479)) (node (lf 121510733373595) (lf 8781442893991406600212) (lf 121510733373595) (lf 121510733373595)) (lf 3326247)) (node (node (lf 4228128799) (lf 15033221216) (lf 4228128799) (lf 4228128799)) (node (lf 175926223028272) (lf 1103512759717183496) (lf 175926223028272) (lf 175926223028272)) (node (lf 1013431976714698912) (lf 8781587012478017601562) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3162479))) (node (node (node (lf 1409359877) (lf 1008905279020367879) (lf 1409359877) (lf 1409359877)) (node (lf 12416491657) (lf 954862083760619572) (lf 12416491657) (lf 12416491657)) (node (lf 8634058124478226456714) (lf 8781343808202534502408) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 2007267) (lf 999906881764573252) (lf 2007267) (lf 2007267))) (node (node (lf 1302667) (lf 7527082313574408159256) (lf 1302667) (lf 1302667)) (node (lf 1450157) (lf 9371900858127027437632) (lf 1450157) (lf 1450157)) (node (lf 14430150867) (lf 828759097855049740) (lf 14430150867) (lf 14430150867)) (lf 3252619)) (node (node (lf 30238247673875) (lf 12214796342) (lf 30238247673875) (lf 30238247673875)) (node (lf 12416639129) (lf 1053958868151615572) (lf 12416639129) (lf 12416639129)) (node (lf 1826911) (lf 84672461881366) (lf 1826911) (lf 1826911)) (lf 3440961)) (node (node (lf 14966579351) (lf 810742498980167724) (lf 14966579351) (lf 14966579351)) (node (lf 4765294659) (lf 1103492969312894996) (lf 4765294659) (lf 4765294659)) (node (lf 1603336999258325028) (lf 999900283084193824) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3506553))) (node (node (node (lf 13221798021) (lf 963882476215304203) (lf 13221798021) (lf 13221798021)) (node (lf 15771984035) (lf 1053941275965554740) (lf 15771984035) (lf 15771984035)) (node (lf 114912724033677) (lf 91268592222216) (lf 114912724033677) (lf 114912724033677)) (node (lf 8121147447) (lf 108864805060676) (lf 8121147447) (lf 8121147447))) (node (node (lf 5435957257) (lf 918817894920978456) (lf 5435957257) (lf 5435957257)) (node (lf 1499315) (lf 1053958868151468104) (lf 1499315) (lf 1499315)) (node (lf 121510330671253) (lf 7305586274501646270484) (lf 121510330671253) (lf 121510330671253)) (lf 3162383)) (node (node (lf 7896026205551422750854) (lf 819272) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 104466222497946) (lf 8634085152666482901082) (lf 104466222497946) (lf 104466222497946)) (node (lf 123710025162959) (lf 7305793441184017317910) (lf 123710025162959) (lf 123710025162959)) (lf 3293515)) (node (node (lf 864779649745617040) (lf 918828887084433452) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 46734412161093) (lf 1103478676735262756) (lf 46734412161093) (lf 46734412161093)) (node (lf 131407411765419) (lf 7674728330355460833316) (lf 131407411765419) (lf 131407411765419)) (lf 10200743943))) (node (node (node (lf 10268778629) (lf 119853479051275) (lf 10268778629) (lf 10268778629)) (node (lf 846771849111306380) (lf 8265105215404137693238) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 7449731143) (lf 107761266884616) (lf 7449731143) (lf 7449731143)) (lf 2105565)) (node (node (lf 1812111379) (lf 98967589650476) (lf 1812111379) (lf 1812111379)) (node (lf 9002857885867424759956) (lf 954875277900152908) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1108007568553951430) (lf 7305649324896429572116) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3195163)) (node (node (lf 720660063086346376) (lf 128657088397396) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 17114341567) (lf 1144042956669141092) (lf 17114341567) (lf 17114341567)) (node (lf 9371954918370892693662) (lf 8191102050933888303130) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3440987)) (node (node (lf 15235080355) (lf 954857687056285740) (lf 15235080355) (lf 15235080355)) (node (lf 56630151028807) (lf 2007224) (lf 56630151028807) (lf 56630151028807)) (node (lf 61030076833871) (lf 108862791794726) (lf 61030076833871) (lf 61030076833871)) (lf 11543085067)))) (node (node (node (node (lf 1204359) (lf 15704580202) (lf 1204359) (lf 1204359)) (node (lf 10846928735012479320070) (lf 8265006135112823734324) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 99740291233316286277107722) (lf 6493884492663606050824) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 2105553) (lf 7453376415266868084784) (lf 2105553) (lf 2105553))) (node (node (lf 774698310208405636) (lf 128653061865496) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 8781505959783715651750) (lf 7822338327135587500096) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14027448525) (lf 6272586616372495335436) (lf 14027448525) (lf 14027448525)) (lf 1148553160883421374)) (node (node (lf 117110136283283) (lf 12080414772) (lf 117110136283283) (lf 117110136283283)) (node (lf 135802505322663) (lf 963886876543598676) (lf 135802505322663) (lf 135802505322663)) (node (lf 999920078253867210) (lf 7453367392674450538516) (lf 999920078253867210) (lf 999920078253867210)) (lf 3211569)) (node (node (lf 6375596059) (lf 835684) (lf 6375596059) (lf 6375596059)) (node (lf 106115691389089) (lf 1103490769752735756) (lf 106115691389089) (lf 106115691389089)) (node (lf 1153045214430625952) (lf 90170691190816) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 3342703))) (node (node (node (lf 2483134469) (lf 98962757812231) (lf 2483134469) (lf 2483134469)) (node (lf 1515697) (lf 8265105214304626065460) (lf 1515697) (lf 1515697)) (node (lf 44535388921925) (lf 7453205256490795139080) (lf 44535388921925) (lf 44535388921925)) (node (lf 2023635) (lf 999907981276201030) (lf 2023635) (lf 2023635))) (node (node (lf 1695879) (lf 810731503863889944) (lf 1695879) (lf 1695879)) (node (lf 12953460881) (lf 105559962189888) (lf 12953460881) (lf 12953460881)) (node (lf 14698602707) (lf 909828289194442764) (lf 14698602707) (lf 14698602707)) (lf 3514795)) (node (node (lf 84023517438318590189256710) (lf 117660629778496) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12953526425) (lf 8634058128869695373398) (lf 12953526425) (lf 12953526425)) (node (lf 69825498701911) (lf 87970996813846) (lf 69825498701911) (lf 69825498701911)) (lf 3178821)) (node (node (lf 53330676293663) (lf 8043600165833586163756) (lf 53330676293663) (lf 53330676293663)) (node (lf 13624713411) (lf 1103512760522489876) (lf 13624713411) (lf 13624713411)) (node (lf 65428391780423) (lf 7453376406470775062560) (lf 65428391780423) (lf 65428391780423)) (lf 3416479))) (node (node (node (lf 319495) (lf 1144026463994478603) (lf 319495) (lf 319495)) (node (lf 26941055131661) (lf 7822284278442500816950) (lf 26941055131661) (lf 26941055131661)) (node (lf 936861435992506508) (lf 7231916385199915925512) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 7986798679) (lf 130855037943876) (lf 7986798679) (lf 7986798679))) (node (node (lf 10805715085) (lf 8265105198911463276568) (lf 10805715085) (lf 10805715085)) (node (lf 1466515) (lf 1008923970718318664) (lf 1466515) (lf 1466515)) (node (lf 9003002017000365523092) (lf 6125012668180596998164) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3293455)) (node (node (lf 18143619768329) (lf 116561923440716) (lf 18143619768329) (lf 18143619768329)) (node (lf 1548469) (lf 1144034160576069722) (lf 1548469) (lf 1548469)) (node (lf 140202833862815) (lf 111060741341206) (lf 140202833862815) (lf 140202833862815)) (lf 3342673)) (node (node (lf 8265006124671624741008) (lf 1053936877918814252) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 55531042021381) (lf 1103512761596231716) (lf 55531042021381) (lf 55531042021381)) (node (lf 130857655943338) (lf 114360215797796) (lf 130857655943338) (lf 130857655943338)) (lf 774702707851493400))) (node (node (node (lf 106507) (lf 1053965467167572064) (lf 106507) (lf 106507)) (node (lf 3288719399) (lf 963870383869182006) (lf 3288719399) (lf 3288719399)) (node (lf 14966989007) (lf 122054918258696) (lf 14966989007) (lf 14966989007)) (lf 1810621)) (node (node (lf 10134659219) (lf 112161729380396) (lf 10134659219) (lf 10134659219)) (node (lf 1499191) (lf 8043744298613848326220) (lf 1499191) (lf 1499191)) (node (lf 1108007568553853078) (lf 7231871355800711905300) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3178785)) (node (node (lf 828750302635262088) (lf 123159664394326) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 140200686117039) (lf 1103463281693196296) (lf 140200686117039) (lf 140200686117039)) (node (lf 193520556818512) (lf 828759098794573850) (lf 193520556818512) (lf 193520556818512)) (lf 3408225)) (node (node (lf 1351717) (lf 8265123224305089069100) (lf 1351717) (lf 1351717)) (node (lf 98531217821735768159698950) (lf 16443228222) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13503516619794991923246) (lf 122056931524646) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 12214919222))))))
set_option maxRecDepth 524288 in
private def p25469 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3ace3268eb288070f142014e7780ce39da7cfc065035205bc0a741c5838a01b2791c1a900ca059c7914f9d810203dc0c14f4f8b5a00c23ccc0d51e9d1cc61b382728ddf033c02f81e504c63af410f4549805e08520a1c7310f32050c2a486ef07620dba398c5470a8a1cc41b7440b80d2102a7cdc5750aee3e6625f85249f2f180c399c6a10d390ec63bc873287530ec433c83a88eb31cd43ac46f58f761bd27cac0f502b604f236ec145021d01ee031807a8443017c11040ab8dba02aa7c9c47f018d3e462728afe9e873d0c04a475b8dee1b1236bc0ab0eb61b5a157c2af018d3e3e19b83228d5f016c3574b3f8a7e2cfa7c6c7430ea71ef43a94f8b81160a340634437811a10da7c4c2bd018d3e1e07581d89e5702ac795813e9f070a74308443b811a10ea0cec19d01023e0a7c2c303001d3e0e07c83030f313dee7bd843a9f0300d404a46df81561b7c3bc879d0c013df6233805b07763df27bfc05b1efb10441fe4f7b8046031a7bcc4a7018d3dde14b86108dc31b840554f178dae02aa3dfcf1704411e960b9812a8e631cc405547158f7e1e9431946d58daa1c527b9c05b1ee53dd636487209ee700e40364f3582be034c13f800e9e430e54154400f80b63cd43bc8715043e003c0028f209e6b016c36586ef1e691cc636e879b0e613dc637586f88d67004c05586b30d613dbe07f8f548e931cd43a44f439e8602aa36cc6d9015507167a981c49edb016c065809100de3dae36486d09ed312d429c850a9ecf14e45b442478106091a36ac7790da93d963d887369ec7248c7b0c89f022a25da789c4b11e253b4e76985808eeb1efc3ba47b18f661ec27afc6df01551d8e3df87629ebb08a41914f079e0e0b9278ac4a30c4d1c3e32d853f0d151abe78a86af0e1d3d6e16083aa9eb3037c79347c18f861f047854f57891a15d279fc0dd1e7d1cbe05880b70e5d3d5603281b50626053a38cc7bb0e311c4e3d587129ea71c04364c7ab0d913d3e02f8f4e8f3301740558f2b02851abe357871d05511ade38986b70f3217fa7a8c2e51e633c1c33746cf9e621b3a38dc71b1e633cc41524eb580923ad27a7c03700d93c26784866e9e9b036479b4f4b8f7a1b3a7a4c7bd0e353ce602f8f389e8f021c071809e9e8b064c05580931e871b5c3dd86cc9e83033c13182a49e7f021c023809e9e53242c4908203133d1aee38787150d5e1aec36287471e511b6e36d80aa9e533ca403847458f561d1279ec72305493cee24285789e7307ac1104f3781561b5c357871d05493cd6036800302790a8e04882a31e671b3c798c7bd0e3d3cbe23d80c69e5b3cac05546ed8dda02aa375c7ab0dd53cae37587ab0db51bb636e86ed02791c8e35d87229e53001c1fe4f27810e1cba373c7bb0dcd061602e81849e4b017401c80d302be3a0e03680ab1d061b1237dc79b0df53c7678e870e8e83066c09e46ff8f761c3a37bc7bb0e811ace3de86d8830b03e405586d70db21b6c35786b30d6e1bfc37b86eb038e061429c813e9e4703fc0a74f21827a01b478fc6e71e3b1eec36246e38f7a1b8a78dc2c107653aa60468ea89e331aec38a47918f7e1e4278bc71501561aec36f4f1583d6087a741c7bb0dad1cbe026809e8d83194474141f78d821cba0fac1f503ee1922789c4cf0d7f1da433886bf0f6d3c4677a86c38d861f02787c14b064d3c36329866c9e1719443454f0985ce3c1e3d787278f7e1c9a77fc64d1dfd1af63d886bd0e6e0e5a3b6c76d0d871b0c3d686709e0b0a841cb475b8d5e1d6c24c4f0381da0772780c65f07f2139a77fc2cf05ed3bf608882e69df718c41734ef98ca219c277bcead00611ce63c186bf0e720e6277ac65d0d153bce0e083988e5b1f0c3964ef185920b9a777c64b05a2049417b4eed8a5a1a02775c3f91cc93ba609d83089dcf129c31347658f661d92379c6bf0de51dce3b987c30f591e9e31987770f661e9a772c4e70ec23b8e3e1876c8e531ecc3944ee1858a0ac615880c69dbf00ac01685b09dbb07ec14b825889d3198c09d84e89db70a4c12c4ed98a5a10ac22e4ed78cda3b562bf8ed38f621ecc3c04ed1895e1332767c019005a0fa2766ccc904c63872765c1ef03da0d62764c35506b23b1e04581ed052a0962762c37706a93b0e33b867f0a5e076c0ec81ab07553a561e28e948907023424183c508753b06326833906c60bd275fc0ff02513af6152870f0f761c7275dc36106b13ae63528eb786ca1a02758c0b50186076274fce9f1d6213f2202c06908093ad603180e502e201ea376c79b0dd93ace1af82d105e93ac60d68e9f0cca15d2757c0b9017e00c2756c1ef03e2192227cc4f91d5701a42418404880701a424184029d53121421d4ea7891a031a752c10509913a8e29884609d4318f432184fa9d3f06b42b842f182e60bc40994e9d82ce3a6e07f812a9d3314c42324e97815e078605d81dc83b7078405881da9d2b0234241843289ff13fc31f84f88b27164c2c886809d27162c2c386809d233a3c27c4e89811a0efc7444e8f88fa15ce03483bd080915be2b980c30add3a360d6858d1d1711fc2ba4e89889211ec2194e8788fa100a3c4c7bf0f113a1629886809d0719bc3448e818f5a39fe3e187c09cfb1954338410d821a063a73dc6570ce139e625d84bd006139de0f98293044d39d629c8e73896a1422738c3f90829) (q (ReplayFast.packedGroup 6 0xbf284dc5cb04b1426607590978356031a84ac0eb035a031a849ce350826391a848c48b0811423e025807a8f831f043d6430d80ca0c32846d085018e02241ac508ba05639ea186c06909fd0c16182862b0619341e13f82831a0d1b3e068803f0d9d42267a186d0a10f379470080d508e63caa842c08b052a031a841c0d500d93cae02e8f2a9ee3066c0c18f71027d420602b8030a0ff1a8c34b42b985720d9483ec09b04e90ee61dc83b71c3d1b3e22182630d9e025283dc1af020e055a796c489081105060ca8f2d02811ca63948736a0f30dc416b8352a0ef39fc3435075895e133a3b2c4af0ec941ce2c087830f911d9638784cf0eca1f1a838c2b3076541be10782f4a0db049419d82f6a0d714bc34050698a5e1362833c6511e2504ce25f8520825b04cc00c812ca0cb0da438743ef852a0e421f3c3e7003a0fba831c53d0b01418629584b909b5417e16883588a23151c288505d8972137a82dc33b05f941660a590578cd2140282ac6690649414e25b84dca0a314fc2c0504f85920dac184504d8a5e412e25b84daa0930d8c340504786c60bda822c66902960c92821c2531d7541063538680a07f0da41aa503d8a5a10ac28f503b8cd2052c27d450d8a7a406c28650398a7a143278dc6a91e3540de3548680a06b07042c250338972147a7c4c2ad1f1140c61b08680a05f182c063502d8ce240ae7b28398a053128c2ca50279d1e1362812c2530bb9408e1298352a04307b412c501f85660eaa80ecf6920371ddc80cc7b10ce1405e23f84a9018d4056258850e8017017c3a387451e321b6c0058220a02702142398784a023021c06f80c6a01f19fc22e500d8a5a1492805c0510141402621b843b077e3a627d1c0ed1f451d0e7a587429977035c06580d51975401e1fe90058eb601c27c9c1ad01da3e4a656ce23187f103c70e4c21984230fc0658cac9843034c0668c20a00714a4298818f00320282023c04701414006044855d0aa6031c7ffc01f031d3ff62b08ffb897e147a28dc51b021916762ce86770b2d3fe60b5814e9fef0684181813c9feb12fc29485510a3d3ec61de8fb09fe70344020844701293d3e2d78f4e9fe316c43244fef87920f1c3244fed809201ea7f5c53108b93fa623e84049fcf15743518fe58c121a5a78ec1e51ee63c7410f4fe3859e0bd2793c0e11e4d3f8603281b5018d3f7e33286a30ab21a6a7eec1b7029d186e30d86809fb7180c2ef46b78d6e3ce2312c6250d013f66065803500d93f5e06284aa9fab14cc3404fd387220b5c1ac4fd186ea031a753c1b91d4d3f3e095813302060bd27e6c3b707f53f2e30280c69f9303fc0ab4fc787820fb27d8c4891f613a9e14e8ea69f8b1b943684f539ea6071a7e1c489081539a673484791ccd3f0629984da9f7f11f42554fbd8c3e1a02138c2710d013eee01783ea9f730b4416f81289f6f17842d782149f6b05cc0eb4fb383d61c641254fb189e2102a7d7cead04293eb636480709f57122c2b94fa98d721c927d3c3b707f93e9612d809e9f4716340ee4fa18cca1a5a7cac1b51f0303fc0a74f7f84e2027a7b6c695053a0e423b8c7710c653d1607c81930d9a1bd40c14f438d9201b20e2c193006e071279ec3bd07d93cd6094802b04293c9679e86ca9e4303b40ec4f178a6207721e0c3c3078219223a0c06d1e3e1d0238dc29d0d1e0e42124c6a30cca156434b41e784fa09740f3871b04913aae3c1857e8547033c01f826305451f0e07684aa8653033c19447bf89620f5c26643298d9e0242190c3210c820ca2051c25b087a028a3dec04701ba01ea0a1c1a5028506160cf81848a9300742a442a380fe0a8a3ddc07f1e851ece02f87be8f5703347a246af84fe1aba35dc0610d751ea60ca8f248f470f1475547a185023c820cec28703391e7e03f8f6c8f3b06547ca479b832a3cd23cbc4691efd1e3e03f8f8085e3014c178407180b601c2036c05b00d901ce02d807280df016c03741838102060a10fc05f043d025603f80948493020c12441878102061a1fec06107f9024603f8090883b021420e43fb80c20fea1ffc06107fd04fe02e813e828301740a0413d80ba04f220dc0850835107e042841e812701fc049424b8106092a3b7c7b30edd1d363d9874c8d6b1eac35a47098f561c22372c7ab0dc91e163dd8f168d5b1eec35647518f761e5a39ec7bb0ea11cee39e873a8e571cf439547838f0a1e0a3b8c7850ee11da63c287688f1b1e843c7474f8f421d3a35cc7c30d711cd63e1878c8be31cd42f847958e6a1e7a3bdc7350ef51d7e39a875e8ef31de43ce470b8ef21c2a381c79b0e051ac63de86b08e0f1ef438346338f5218ca35cc7a30c6517c63ca85f080271ae400946b58d6a004a358c6b100251ab63568012838b034c02d81c48e8303e402e87409f3b064c7ce4eef86be3bba76ec08b1db93b6e0458eda9d0f01a47434433811a10ca053c087014d028e04380a285f3193417c42fb8c9a0bea21ac08d086910e60468438844f019c11342598116096226dc64b09b5053e032814e82ab01940aa415780ca055a050c0870141027e043809e814b021c052415380ca054a0a8c06502a1138632584e089bb192c26e44d98c96136226fc64b09bd0bde32682f685fb193417e42f58c9a0bd2086c0890219063e044818e880f01a4203440980d210227b7c16b1edd) (ReplayFast.packedGroup 6 0x2ec057806917ee392c71e8e47081e12ac71a84550c3e43547d1400b80ca002c6a9815f1b69002e0ce80bf015e01a4033806500c601640be87f10f9638f46a98deb1c8e36d420781950956034c71a86730c2a188c22487ad1c9a385c7228e7f08ee0a242e083bb218a3e14005870f07fd33de76a8672854f103c719419d80d206741538e3c990708e467b4497806a422404942a799060a9c0ce84971f19207e40b85e5103d3e3620980bf017601a40118015222e395c3f2c57120c20fb224bc0bb015e125c3f0c17303b1125e641819d092e01a43f08dc30fca0a9c05f80bb1906445c2b8819d00d2104c72b87f90a5a15dc60588258d421a023f2c06900ca356c17787e48ff3008c00a83ea8fcb1f943d7867310491f960ca815902221c9c3fc82e905ce3dcc16482cd215d1f8608882a71906067424a80bf017601a46059117222a15c42bb87f10fca1fa429686a10caa19cc34087af0f5a0bbc3938ee30fc20b9c31884e6854f320c153815918ea4452674c15f19b51f9e03480651a7a057467442a79906104c0ce8069004600543f382a71f1a0fb472b4f8d817e01a40328063096e445c0bb90611d3d1fb62968ffe854f104c0ce8493092e1fc433987af0f6a1edc3c4878d0f0616043f682a70fdd1f7e3288686854f1f2c034806500b2194c2d085c90b8a16dc7b982890bda1b1436587a90fbe1e1439182b7037e0a9c6a647f38856176a3f3cc830826067424984971f1a1fc433987af0f5a1edc3b18e7f0f06160408884d50fce138c034806700ca356c6fb9123221a1fcc3278669223e1a2a7c6c069004600540b98e571b860fb403480671bee01946ad84e3017a02ec891910d0cd2447c19f83911ca1320e0ce8c2b80c601a463c4849897215c20efc39f03bd067620880bf0176018c87f86a1033a15dc63f419d892a124c20890ff0d52184c3509125033a2124033806318ad212625f84e30a06018c424851d190234ec63d4849817a02ec034806500c6320c28085c10cd20e4461588489da73b4c3394d3b8776428c7c6841a833b125c249841121fe1aa4350806318fe02ec05f857709c602f4033806500c630a462b8d3b186a19a40ce839118e5449605f80bb00c615d463f50ff881a104403190ff18ed44861dd841aa143066c8504fff81763ffa88dc023002a0fb287fc023002a43fc1f6439d817a02ec1ce50ff8822124c24b8491017e02ec031864b222e31b489091230ae241842958681223643fc89246df80ce018c62b80591902444c14486dea24b0bbc033806318ae0194614801f002a04a40ac8173188644946398695224f08fc31351258606447c1fc8848a237019c0318c5700ca30a433386910d26444c88d8c72a2471994886512180ce018c62b80651852192c05f80bd0176007c00a8d3b0aee15d433484e320c214ac34082ef025205640b98c43223e31cc1cec39d0721447e02c8303050e1f340a048319062210c1018888a23b1c9c1724fc581263f1408c4c699c5e31a2803c011000a401a09cc52d209104de09c81370d6538be20884131c5d1bde36286f707f5446e1818848a233104471f511780d2018c63f84111cc5445603480650822356c0af8dc2a22701a40318c810b8231e2736c0bb00d201946b08e61060617047298f6d1cd934ee05f80bb00d201942bb8d3b0ae944466a28c4f02be367a887c06700ca018c62b8d4702be368a886c06900ca12dc27e510b80c631fa69dc4bf09f9334e69d815f02c2334a69dcce702ba34ea884c0bf015e3bb42554c75817602bc0ec4c2b80ca018c615830318e91df683b877c9d571a2c3e4ceab0f91441e1af8680a20b0ddc881c35d075d440686b87d8a1ff019c032838705ae0caa3b8c65f0ee23c0287ec6691fdd002e13f800aa1f709fc3d946bb8d76088287cc6430c8e07f287bc25905ae43d61b08354a1e707947d6c28904411d767d6875ca1e300740118029005e39e426e50ef891610127f2c6a11fc943b61df8432a1d7199c34c50e98506033c36d4757883a17fc3bc8756a1cf01740d18f5ea1cb037c04f50e3898243861e68648a1bf14b42118ffc8d6f17042e786b6a1bb0704815d02b0ce5409e2ac86a30b2a12dc81384f6a0f30d7483c50db923e226c08a8972a1b3019403181d302ed435e3fc8115101543561ae8680a1a712dc33486489d6f1aac75b472b8cd213ea314c6290c561caa85cc66706fa42e2868c1ab2109433e16a811f05f5390629e85089c730dac1cc4c719c7231c42078e40a19b0d8c17a50c38a62430a865c1d30765431e04680870052005c86350c98c661da426650c18a524302863c3ed08c5431623986dea187023404384a308c1430604680890aa6148a85ec4b1099d203604680890a5642f23eec7dd0ffa04544064ee98cc63ba23b5c4b1022a1cae26782e70e561daa85fc087011609d285ec4b90a4942ee043808b04ed42e6352869a86130d9c18450b386ca42ca85bc2b704e942ce043808b216542d6046808b1fb542ce15982748613083c13b41f78cae0c2433881f70f7141263269048a0e30d9483850b18c06189a857cf1f027942b60a584b709b213ec27e90ab891215ca0fcc1f903f61922854c64903f60d62853ce750a721dd43bf8580a14b017c0f286aca14711cc1dd85c107fd428607c8f2a9833033c06c8c18a13f0794102509d8242))) (q (ReplayFast.packedGroup 6 0x17de2078dab047217da001c0d504fe1e1479586c5000601b243ec159025121ce00586150a6e0c34034806700ca38f46a98deb1c9a13942e088729087002c29b830d00d201940318c7918521394031806718ae185488988728ff319e461085988f931aac34083a30b311eae03487c90e97210c6924745847e1b6631185c380d21d1471e839d8822391a0f5c537061a01940318c4318fa30a42be84e510dd002e3d585c30db2002c208840f073a07ac311823f1c8d105611f8e34873b224472e85871cb507ae36c800b08221eac2e186a7082a07ac7238c210b3d07ae3d585c30db2002c20a840f0d4e019c03287f90b321d2c6de8e351ab237c461f80d302be06543cd827f1f0a0bfc727839d0d2a0d141a18e5f1b1a382c23b85c1010207ac3d947f98b1a3084725474b90fa1fe220ac40f208208164328c0480171eac2e186d90d4e002c0348e3d1cc2302c2098e5711223222005c6d900ca01a46ad85c3191e16346e1815f01a6002c1028e57007601b403280691ab616346e1819502be034c7a9420580ca01a46ad85c30db2323c2c68dc302be034c0338df71c7a12441e88239082a37743a5803903ca3dcc39386c70e0e08fc711879b1de209941024c938cd242b23a0c0350e81323e0348e628b171044646858b0b7e391a646ce4b047e38a22c7c6a30d5602f405d80650b1e162c6e28d610f360bfc18183911ca5322e0d08f848db3170c3d5806900c61b6463c874500c62e5463e840d18ee22443538c888f831f0477c4c898b3e1a04610c173003e005417781289123008c00a84d7111b14c41f4474580c631b236cc5c3221621f436c46db854a1c1c38f46d9817e163405d806900ce01940318059004631e46148c57188606544418c2300fe03343fc8c77076e188c30a8c652226320413f84770db61b6437086df0e8a1d4c3ca868307fe17fc27185cb0af210d42818c7b088a106a441c0af002a028243fc27f03ca098c3dd809507ee1b44389822090fb128c2e1487b8cae3cc477848658046005432583ec909336cc2088dae907336e42088dba8b8720e4005884910ca10443f0887d017e02bc03383f90b8621bc6fe9123221a12ac2248615110618f42ed8e010bea21fa432c8491072002c033806318ae21f42e1c88107f2170c2e0886f0cda448c3d6907711052126005806310ca212488d887b18ed212600588811072103c432888d0ce51f86207841100ce37c43f085b89073002c03488391092219472b887b87b621ea424c06900c631e441c80bf017602bc0348e631cae104c73084ab0a66136425b88489073002c3e987ab017601a403280631072223c63c8e3d1cc6356c11c80d71bba08fc711827f1906370c88a81950f361ea43f58f8505fe11b419f8e511eda399241cc023002a0fb400587ab11021fe4448845507a201a43258e3d082a1d2c3a78fbd0e4e1ed4177866d107218ac173489180d23982447c06900ce37da446c7af0ec613523d5c0690f563492418c45701411eae3e4840f001620c442187ab00ce18542e78d1b0fc233f2421c4111a5520c63e484111a5a34ac03180650b1a336c676817702be1f623f0c5c110f91f5633686b90f591f260318c2481fb21ec2f2887e801715ec005806900c603f463c45bd8c8618f427e4137803e005409540fd801603f430a819d00ce018c6408c570b82308207ec19d00c631f207dc27f00b21b647af90fb0d623c642e185bd01f603f410f86b9026e1eb433687f08017067467b800a8e9b1d4c38845f780ce01946f28e1d1c56353c6e8844908ee0a2471280850f5116fe11f8e268283088417f8e6c801717dc207874d001606740118015111a0fe40a088750b720fb4891910d1122193c3e486868b73396c30a8e5e828311dc2f987d5081e02fc057806707f217042dc85bf17d637f46f884ab0c3e188c22a84490d0237946fd82ef0506210c0a087f118ea443a0a0c0671bca03540328d4700b205640b98da3032a050484382c901fa3ea417345f780161d340ce80bb015e01a473086150c4639947118cf7111a08e46ee85f70fc2370a2fbc03900d2019c6fb87d501aa0a240328d5b02be1ea43f8806d0bee0cf4362888f1f6620c41298e0e990f0cf40984c858d524352641c17318e9308667b888c91131c9c174474d80160674610874c8f0314cc825474d990633dc444857f0f021d342da8414990701a46414c218016067420787ab0b9e34aa3d5c023002a192c1f68bb28b9f02fc05784ab087a188c30f861500ce1eac67f8d231a1e11dc06a85cf1a3e112c22690d5191a01fc74b8c2104c608e467a45cf80ce33fc2e0828908ee019466a80bf015e12ac21e80bd0176016400f8021010a0eec3ab85cb0b9e342c12c825b06c23cdc884819b031e33823d5c43d0c46112422b84550f563ef2610c06500b2035413f8f37054a1c7c7a5878f190e065464247ab817602bc033806500b20d841ae81dd1842338c67d8ccf1a06322406981951a0e021423780350f761eac12f8cdf069633e2610c06500b2308466e8d1719de34a464980d504fe057c0ca808508de00d47414c2180ca018c02c8477191630846758cd91a26323c0af819500fe00d47c64c8b8b820a2423b80bd00ca0164010808507761d5c2e585cf04b233446458d0919ca00d4065815f032a3e3603686c921d1002e005819d017e) (q (ReplayFast.packedGroup 6 0x4102010c00b00c6008410c815d18d908660328d52830b00f403f80f5032a17dc06686d10d9a1bac35a8785043204f2010c06318da008406a80cb003e104420786d91c2a384c1518cb68043002c01b806d0b8600840c280651aa6018c00f800b022201940bd8c750b1a0c3472584e50fd1061636286e70d8e002c01b801f0222019c032806300b205d43e584cb1b6a354c6f583e90f3a065407a8e4508de0eec0c244cb80c6002c088806502ea1f2c36286e70d8e007c208803700ce01646d98d511bd21e740ca80f5027e0fc41fa8185830a1ac21e9c1a309ca04fa0c2c2190f09008600f840f00ce379c2088e330d961c8c36287510dfe02f40348063004218543118c711c2611dc2e08283054a3ce42ff825b2136380a00fc0691c7a01a411f8e23003e002c61580d507a60574265888f04fe1e64365872303090fa6011801508923a2483083e889970f4c0ae80d5006e01a444787990d8e3d2c6658023002a024c21e83ea87a701a40328d5a854702bc00a8830843f098c0f2827f05460f4c1c986d10e121c4c84f821f05c20bfc1a043d384c6024200fc01f1856002c03484cb07a51b8e0e983392201132e0348c0b047e132c1cf83a300d202ec057859303b2056465680d500d2019c0328d5b1bee394413f8c8a899708fc034806700ca016465680d51816356c6fb815d01ea1e6413f86c50dce1bd47fb8e511d2e164c2c683451cc6363c0cf80810f0a04fc2a2818687a7395c2098e60823302ec0578f16803f01a400f8daf023208fc6d44119801601a400f8daf023230aa0c2c0af002a1be208cc06900ca34f407a81110fce019c6d087990d8a1b1c3718f4b01aa00dc08c84cb030a37043d28db907ae0f4c0498cab0472367485280850f9e11346df47a580d2008c00a83e9087a115c0498caa830b01a401180150922104c1f68838803f01a4032801f030a06546ad418580d23984615800b02c2034c01b8185033b15ec0ce476d8a5a1182372c65507731db4273401f80d2019400f81950326065c6998d55068a007c0ca806500d206646ae81931a662f04749806500d22f0405f80af09561fb47de401f9856002c0b080d3006e02fc05d80af003e1b94255843d07721e943e98fbd0a6614b422a818f10161eac0348065198e355c6c58f450bed1f4e034806510ca2f046008b9f01ea3f143d5c3db102d1e9605f80af095601a422c8c0b1f791c0622c8fbc877302fc05786e5095610f4615800b0772188c0b080d3006e01a403686c50d8e1b2c37a8f4b0e4617dc65c87a1198a0d147ce8ca2877302fc05786e5095630ac005816101a600dc00a8457089a01b436286cb0e463dfc057801507720adc04f43b981a600dc034806700b218541dc87011be637e414190128e03034c057801504fe1be67d282a4877301a470f808500d2019c0328de31a9a38646e780f507724292372cc2b0016058406980370dca3d0c38046e58af630ac005816101a6071a0cec57d033917de06680928b2f0c3443a449782321b9437c43f380460054297888c83d730ec620840d1879077e181879a830b3d4c036409584c6025209bc6a70b3503ee13f8f3680d7079410f400f8c821402005c00b10e601aa005c00f0046007c00a800b0a6214bc1f480fb02620cf4095400b80d6003c05f80af0956115400580fb80d2018c6128d25081e3482005c00f00d602fc05784ab08b214cc22a843d001614dc186806500c6320c09b815901f6203c2728c29081e356207dc06900c631e46e18ccb01a6125a035c00f001614dc034801f002a170c3d5806b190603ec6158e611b86104c88a857d1cae1fac26b8c8681f714dc0358c830a6e0c34033806503d610446fe8d611b8a057c00185be80d7007c00a859d0a5e1e92007c00b0a6e0c34033806500c61d1400785c30f5601ac615847518ca31f46148c5701b609fc27287d10472439c6278f1903ca087c17f830318e603ec2e7859481f702ec05781eb02e6077a035c5c300d601a4447853700ca39847118d5b08d609fc11c8ddd01f6320c6e1857d0fa61ea207dc0bb015e16542cb86ab1f6901ae2e18537061a019c0328475082237f46b08e270472068c27280d50006377c3e8815900d6079487d83f301f5003e3a2800b0a6e01944218873030a003c20782050ff217dc66d47f98016003c3a2884310e6061420787f9040a14dc18680bb015e21f468a800302b2057c3e481d719d921f620782050a6e17da3fcc2050a6e019c2fb8d04801f002c3a2884310e6061429b806900ce003c6808be70bed003e0058745108621cc0c2853700d201940078bc10bee335a007c00b0e8a210c43981850a6e01a40078d1117de17de3fc8fbc801f002c3a2884310e6061429b8069001e057c6928c0b1b861fe42c9400f84fe210c06a800b03461d1443981850a6e003c7c282ff00d234946058e510ff21a042e7c0bd01761aac3518390830b01a403380650c2a173c6928e231816356c6fb8e6501aa09fc7de81a308f230846e1815f1f0a39441a183451c1e363c04181848b9f185405f80af0956007c00a840f040a3ef42e78c2105de17dc448887d10fd224623a8537061a019c0328d471c02368c272823905061f443d48dca90ff0354207843d0a6e0c340328059000634fc6ac81990472115c6a28c9b007221fa001c47500b2068c27287d10005) (ReplayFast.packedGroup 6 0xa3c84c40f981f23dc2142c4b50a2107160b081c4848f0a1412346eb81b21e82371c0350f3d075e0d981d6823306cc08c45f7807a17da36fc6a920e11b6629890c68dab199481346d181aa3062361c36320d91aee1b58ef48d6b06e47b6468381c60282300c1ad1f45173e02e879c8b87032c3c745bf86ba3b12266c6a50999132e16884ca8a3706cc28d45b98baa3b722cbce0d1c12103c62d458f809e08521f4c5c107d1162e290864706b1160e2468297018d15ee32083528a9f0b5c191454da03639d2266c37d21d5132e1af8352882b191c19343f785a20d7c1aa43f582aa3f240bf43f381c602921f4d0070d750e9e24681b90d2a15d21d2c665097e158c27b43a38ac604ca1b6c6a30d350c3e0298130861b12bc27542a399a631b2110c52f09b5087e32f86550cb62dea023c0dd008d086625c8520830b19440c24205877a3a1a0f9c6a90c4d07860f98eda83af121428e8574838f16b421485da834700dc84141a181fe0c3c7fc40bb84a609ca055c7070e210086028809e803f16843ea400b8b823eb2001c0bf015e019c032800b003e008400181a1006e103c2088d471ab23584151823f1936353c06580ab0956185421e8d650b8208e46a280950daa43ca055c06500ce000c00f800b004206846a38063082235842078d59047e353c1518c9b019600dc08880ab1ac616340bb8239043e3512055c0650342018c08880ab02ee34fc0b087d881570684032840f1ab20fcc5e185370f9202ec05781d700ca019c0d08d47081e356411c8d4503ca14dc18684111ac208fc6a7827f0546326c065811107d2357c1dd846f010a00dc02c81590f321b143c280ab033e41847ff8d36834301940318c28817b1b4438482068157016437f822107f202f43e886ad067a044c055419d8a66137a0cdc4b109990616361868682870dac3e041418d7a19ca08cc51d031d02f643083f910d902ae41a83f91081000e00580f50042007c0888067015610440ae80bd000637f408c90d9047e389c06a879904fe1b1437386ff0472377c78e81e505fe08841e98e6d1cd5046605e801f0156104420780031cb60fcc0338dfd0016057401081191cd6050c2cf85bf00ce37f40ae80f501aa1e6413f86c50dce1bfc11c8ff71bbe394c78e81e5073e05020a1c01f0822163c2c54003801602ac001815d00c6044403281770fb1046629b84e5061a1fa2001c0bd003e02ac005815d01ea04442c6830d00060fa415181190fd213940c24003817a1634186800b0156057400f840f00ce37c472e8415000630fa08cc00b022202f486c858d061a06f42bd801f0156057407a805907d20a8c0c281a308ea13941e981190fa22134378877b0ce615342a787b90e760e641cd836b06da03540a14185803e002c01b802100ce37fc6668e67191a01fc1dd87990d8a429411c8de08233139443a40bd803e02f408c853709ca165a08cc01f017a2204055800b02ba104407a80210222019c03280630fe205dc0de85830f0e1cec0c281191bfa0cfc427823f1c4e1e6436286e71fee0e6208cc40f040a02fc05784ab1f7a019c08c8455073e0cd46f88e4f0606212a0c2c0bb015e066a05ec01f0156103c102800b02ba008408880bf017602bc0328063017a12ac0c287eb0fc205dc22a8fbd03370e8c0ee4185817a002c055815d003e104420780f500ce188c0c28c3f1be216e43cc827f08ee170436286e70ea20f4c7fb87c10c01061600f80ab0ce61edc3c180bf015e02f4255843d0016057420881110176019c02c82a308aa446c830904b0ae2066c1f884e507ea37fc66681850b0502f600580ab003e104420781111cb6067488d806500d213fc05f80bb0179067600f80ab0822103c72d800b022202fc05d8023002a066c27287e51cd5066e00580ab02ba007c208811100ca018c43787e90ce605dc3db81bd0f06161205ed061224615d2055c00b003e04440328063074e02f40bb80ab07ee1fba055c3a700c6002c0888065017a05dc3e58c4300ce315c010801f03360bfc1818c730156018c005811100ca05dc621801f18fa10340ce8c770fd60fcc2e7859e81570654033806318ae03d405f80bb00b208fc632827f01b202ac795870309c6139488581a10c2a15dc34186de834315ec0e3419b8f96065403180f500b21ad437680d9099502f61d38021003e002c03181e118fa10342348c770d6a02f42e182190342066c639421981ea018c02c86ed00fe02146118c7b08a2220a0cdc063003e078463e840d18ee1b641f9819b186a0d1410c40bd80c6007c0f08c7d081a31dc36c83f30042002c07a83a708d20e940338c57017a02ec05782ff060631cc1c885cf0d0616547b69001186a02043a2819b18ca036c36f46d98042007c0f0800b01ea0e9c0318c7d08d20e9474b46b580ce018c62b827f0995170e03180db099708fc63243a580ce018c62b8059074a0e7c6328c7304fe036c18181a10dda1f2c19a87cc83c3018c0338c570042007c26581e1073e31cc63a8303066a1ffa0f0c0af003e0784265c0630b1a0c3463f84e5101d0e9e0318021003e002c05d80af02b2056c62183a718ee103463e81d7022231d42c884e10dc50e9e031800b02b6310c0ac80bb015e0764005802100c6056c6218b9507e6132c1d383a30d01132e031800b02b2056c62180bb015e075a10cc063172a)))) (q (q (ReplayFast.packedGroup 6 0x21b67c4862690cb169432987d490c314c4420c6a720511c2638487c6906b190c31e84f6906306bc083818e899f19c43d787270ec6133a407cf070ce5202e871843a847b08dc11e8278821f17d46384059822a228a007c059001e127c243810f0cee200e15b86268a1b291c52d8a5914aa14f4286479f90062d145aa8b630f3e2da2401c957134a260429f8e631cd6103472e47ff80620b7c3f6c4c30c91043e2438421093e030c05a80bf056e043a3e6cfe50d421fb2087c3610fce093c241808d082e189c33a86a10d4e07741a68465013a043c018479f8a8e17d4737457d86d21f02286c5f50309043e16f824f049a16c428690f506d20e443d385a30bca043c4cf81110afa2ccc3cf8b348b4726b42d18b5716de1d463a88b468f4f130c0a690568f3f17d4360450d83020434324864f101e1ffc5948b3b16721434591457d934a15f45b38b55168a1d462a387c08afb268c3b287c10a7a2cf2087c10f16662c9c590884b1669043e2be810f098626044d289950a7e1f044d1457d828a436c2be8b6716aa419c5b445a393561f0429e8b3e869b114413c81bb80ae0fb2007c2b7049e016421d801d0ea200b409883bf079a0f2c01187e7049a120c04685a304da202c0dd81db001e0d3433b844b1006189c11d82391eee05ec0ab838721ed0d3621d83bf00460d8423284a721a220c2007c00f094e119433b867b0c4e3ddc3328649069a1a6a007c24d018e43440d4800f21e906ee136880b08760d841df80230fce093404687a7018e200c23287e91082213c2f2808d049a10ec01180c707960d8424181bb06d20e147f088350f9906ee127824d21ea43dc0dd82c70f3d213e2f28944908326641b087e910820da4426c9ad131e26ac425c53d0f8121061b08831a1ea18ec7de48038cee112c3138f7707161a6c32090f48fd30e2c3f847a7894e08ec07845a386c2016421d87510796008c1268483011a105c13c844d0136114c06387e90b4606f486881a921ea190428087a70bca213c4ca47a7909a26622d1c41700b2120c3f3843b00460f2c3a8836104f21134229808d049a026c06387e90b460da41c583851fc21e9c2f2884b13291e9e4cc8977135a1dce4c789ab126a12c473d87731c81168e1278361049a43d487b87f103760b1c42085a30bca1e7e09a88028b4720c43cf8941129625344a284b10ca2168c3d38e409083252409a884113591fa61b086a7026e1a0486887e8909f17944c590a7130121364c790a71305212e4d287cd0c9e262c4d189310a7a3c423e6c5010f99200e4d189a5100624c2420c9ab126a200e1b581f68ea30adc3a847378e6e0e6a3a8c059087600b40c781a7035e0d3c1a8818106c21d4413c88411005210e8498c6c9083202c21d802d003a04c41df83cd0796105c2f2884108961fc44218b2716662c8459a850d8ca21432421c98b1346269480a865120352106232867b0c9208ec11c864f02ea436c420857d164d21062be8b551e262d9a41ac6351f7920c62f28abc900720c41b08279087600b40c781a7035e0d3c1a88181101610ec016801d02620efc1e683cb082e20d422587f112ee200c3248999135a305429e898e906b119433d8649047608e432781751ec21ffc2be8b28906310ec491836104f200b40c781a7035e0074098823b047217940ba82a31179202e25190088ea3016421d834f06a206041e683cb06c2105c226845310161d4433a86490c9e203e2f289730ff3262c3fc89a290171d4433a864912ee200e32787ff931e26ac3fcd01b20291fc6350869b0fdb18d434047eb8bca29323f3c361049a023435482bb0fca10ec011802d077e1f9c3f582790fda112c0f987ef06ee3dda3f7c6a905760d8411c83aa8fdb04cc232863b094e3f4487a47eb85761f94046809b08a6031c09983750fd318ec87a47e7869e063c0d383ae8fcb127c24381f287eb0fd40be40af80a609e202cc059015d1f862d285f50ba11f661ed8ed08fa70acc13c413386ca40da057c52d0a42131c323863902660d8487a86810d4e093c12680ae8e6f406439b40af8d42108c04684270a5a0d840578369103e42341c287cf0fa317943e6c9a5132a268c4c087cd12611f3e4d689991356260c49a87cd8e1e1f1c3d88e7a856b2ef45d88685177d02be057809b05691f2e0d380c68f430aec0f9475780ae09e202cc75700b2187c3d047ab8006200a3d0c52d08ca19e421184270f411e96032806302ee44042be47a1811a0fb400a8057050e1dea3cfcaaf0f3b179455947998bca247a3c7c10102611b8e0d381dc80b31d5c2968423084e023412d8361031a0d441a7824f0d0201643bd82b580620ad4077821104f10ad62328057050f0ad413c40598c6a10f400a806500ce04c4195878f089201a4033806300b21e6414390d700061b8a143cbbd17622ecc5d58bb516fe0694020828708ea032c3dd479980ce01945ce8b9917360c0c3ff478f90ca1192371c06700ca018c37187ff17162e1c1818b808eaf108c04d87568f0f2c9c2f28b288ef709340c580c68ea31d44340457d99da34ac2be8d2c899f3bec2674757811a09340c5881f018d1d4631a869b1eee189a3a2c6510cae2862384c7b11df11ade239875684fb09f435b4707897e40ea381c0db05511abe06a86ae861b19541864095807e025237cc64b21a51bb601c909e8a23) (q (ReplayFast.packedGroup 6 0xdac38744f98a5e1a9c5b2859481fb13e429980fd103d321e29e86ba8c53179431489a29693151c29e8b4898b707841a9481f98b6136240bc35906aa0a5412c4629902e003c314881f1907192c2998c848c5318a400a488f892a15fa314c5e50c5103f632384bd111e03f475d4629801e205c31485330c96320c3509031141918a6299864b0d4e18a2641c945102e105c4ca8a0d06c226944c5853d1df21eb43d88e7f0f8e1aec16b893098eb0b5c37c4629a06218a2447c647097612f4447835a98e3151c5a24c5b86c2114485b4b3d8c8a0d4a314c53316ca04dc3148b3c989f213449b4c418a5612e426c9061187f0efc61ec05507d530ee25c852b09b130ae2d28b28902f205c50646298d4e18a240bc015001e13e440b48e785ae0e0c1a948178a56108c21384b90a42062c3d285e506c2023440b88e6984304448304c198a5612e402b8c0180a6137a3e3c53d0eee1f1c81c8bc19e16060481f4bbd85421af635e866e973b0e441a94b999daa3be25c3c2d706b52e062578b4096f31a845bc4b7b96b617ac5854b6588f62d9259ec43b167a40225bcc2b70f4d1a1e2fa86590d0d1f5616487d496e304542674b6b805e09625b2c4a3086d2d5e5bb85eb16312d1e12c8352967b0074872481f8d52207c21b410f831e043c1ab4b2987f22ca2597c18b0716148431f869a96532ca433847358e6a1eb2594c7b50f1a1712591c2c90cc21ae258bc3691e092c4655785ed139927de4fb8b0f8bca24324fbc9f71341295e08a8894801f003c52b8ad5921a268255dcabb1cf524362f6890c94af003c506c5e513ef17a448449eb858207ca4f4c4a30b350abe16182ae8407080c4fb4891892217cc3134853809e029a101c203109b0b2417248418796438240fc2c10f4d203e24380c68ff31fe440785ed0bd627aa407ca0d0bde2c423fcc5e70bca17a44f447f1809e02823e6c2c90f9918a623d8594899f18a426747e98fd21fae5b285eb161d1fa62f385e516191f461388b748287050c4d0445388a62b023e7c5e70bca2c4a1e6c3cd0b611f360ff82e48f4f11ec24386268f4b131c0c685208b7f19042df479f870e199c34d4285945a179c52b400f801e0a1400785a392ca15ee2f389a08a1b2bdc2f38b3088a717ac55342858bca050a138c5eb162d050e2f58968802b17942f38964801f003c1b0801508a642da087c18f1fa5008e2bd869a802b003c00a802306c2023408784a30d4e04dc818879f0c760d4c4298890821f0d84007801504e2043c3f4834d050a168c5918b3916522acc59d8a730a7a050a142c00f021e0054061843b0796120c20b850d05091e7e0d381ab06ad14361b087e9069a14341b481b1036a0d6432085010fa11dce25884af167914361b0835306ae19040c081af0a0217943fc89a50cb62602142c00f06c20d3400a8284869b0b5c1c28352850b030c21d83cb06c21fa4241828506d206c40da83590c8214043e7428586c21fa44d680c308760f2c241841706a60d5c3208181035e14043b98284821f0d84007801504e2120c1a6835706b20da4163863b05ae40c438d86a107220314156843b04e60efc0ff8239047614344bb85e5166a2cbc0878ad48a1b14343cf87a50bca2d545b38b63096221923d2cb57135a2dbc5b28b6b0962194400f479f909a179440789a28a1b248c3f585e50a190d361b0800f002a09c4241818f005a0b7c21d8353018a1f341b483910f4e0d322d1c5e512e50d36241802d0876127c24385a3056e00b41a685e50f3d09c61b086a9057609cc13a87e508a609c421d863b005a3aec2c5c35301fb06c40c74015801e14b41b0858b0fe2207c4208b47002a1e3c85b844d01fa3a5c3d24b47811a003c211852d06c2162c0c5818d084e239a55dc2c91e0d22467c48891053a189a523c09d04e9239e7c4827304ea02741058030903f14b4211836102660aec31d827506a611341b986110f411fc61b0852d0846003c04687e90fe20e2440f88919f1241f40634853890e200a3f3c6650c911f4e1b287d289f314cc32583610d021a9c127808d10a6008c55d8e790a66214c126824f11221f9c32583610d021a8455d84f9004614cc046841709b2136c1df843b006202d4061811d11ce07742f289951316251452381c11135291e6e3853d148d13e64298abb0a660d8432586810d421f9c448824f004614cc04684d909b613e41df81db023a00c255dc533003a0f9404e8a198876127c23248e7890600b416f87a7087643d43a8c0c3072113e601184830a66023420b84d909b611241f283bf087600c405a82df01fe047403d90f509f20da44d588e7129228643a88b70943328640e0889e9433429c6218dc51b86104457048e795762d5c86e88e69123093c4298023011a224473c8a18911b023444684d89433214c1278a18967f14fc59e4a47969e429c5af4a198a66136444880230a660234446c3bf111a00c2142cb6f168e2d5c5b8865520360a12448c019003a223e0c780c30875223608084da90a714cc25c85210846109c046881f015d1dee1b5908a8007000c42940af831a093c1b084b90a661dec018809b07ca119426f80ef015d220e061814e825f00b400e812e91030da418340bf8c62143a011c023017d21fe260803090fb17945bc4875856e09e2439c65d06d61a2205fc0bf087521be25186a71005) (ReplayFast.packedGroup 6 0x35742658f8b07550e8e29583a29f4b052c0be4fa381aa3c94038449988ce12627c6c05704293e166d0803102360bda7bfc2d10c913dee1af82fa9ee312142194f6d8c8e190427d4f5b8f4e18142ed4f538cfe136a78ec3631e3924764ca891d12853cbe218851e923b266c32886a9058217b448383651e86247479781ff04723d441d582c906e224ba797c5ed120e0b0405d8f2e9e8b17cc3d04f438672083c7594f398bda241a798c4c309f93cbe2f289989e570cb477f4f1d865a3f8a78bc36505761aa41d74f1380ae37623e8c7cf0bb61f42788cf9308fa13da226c1a7011203b479742479f4a091a149c08b0526031a1fdc46f07760fea21ac47b089a0fcc050801d009e02ec21a4f0f8c06177210cc52b043138b66f583031c591d06350869a8197032c3a04f078c963212782c0db07353bf620b85da9df712444f54ef58a661362779c53d17813b7629586809db71a848754ed5814209e2767c36120453b36812825316792d965b290088e070a0c3814b578d4a2d5a691c6a11a4535461b18d5081770d8405d4095819e02526efc35f1bbd1b5629786d480df104c01d806e9d8b14bc2cf4e9780aa3b3c0954e91841e09e2744c36720dd3a1e1b386809ce3055c16a82f69cdf157c2cd4e6d8d320a5c53683570216063a733c6a30d01398e304902e9cbb08e413c4381852242521bfc38106fe031a727c1d5075d2d5e1ae8b569c43052c0bd4e1f9a3231b40ae8d529c3714f477a4e13810e02342314e11811202342924e0f8f463fa422e4e0d829a13f46e584fa8fdb36743f64315862a19225acc22303f92d26334814b09f92d065a48b4116b1382e16b8b50999f13041e74b518cd2333a10fc21f16a1382650186269c0f0c643244de58c0e37943134e038c0e17724e7c4911ce1066e0cd89ce9bff022404583589bf7381c70b825f198537660468dd89bf315d40eb8df383720d526f4c47f0aed379e7cd85229bcb0a3414885dc99ab02c466a4de386d21b026f0cdd31986098c70b41af835e05426efc2d105ed37760d78107029d37661df803099d337646768ce9184904fe07a813e9bb3376461481611a7d37660ad815d1885374624f86269b9f0f2c2194323864e0c8c0da815091cb1a2c77a88e49a5302c46944c8d991a14926e5c4890809197632e904e9b8f13948504dbf884e1172357cc7f1c2238a43578dfe98c7318c70d840f1c4121264248c389a3738b472586851c992e0668d8b81164936ee6a98c6d1c2e37ac3cd8db49b730ef46d04da9864e042432447ed8cd21fb26d0c2d305aa00c26cec2d91b39282e0618404940702cc05a861093fb282c501853913f9367616d8030895711fc2554d8f8382125624a8584968314fc5a04d8d8cd2130c16d86489b1712d42a38f009abf14dc0c24a958cd23c3a475c14b0641239632c8a9491bf38b470b83951b69237646e88e50a8e237a471c8eb0a72238a081c103020a19225a8c65316a129763378ef914b935761b98fd088433a8c80484211d51134e17184d294c713f47ee84f69197298c465813b1571356e05980b107213566111832696d702cc5b54d57877a101a6aac4a10952423267cc48719f1354619c8f1a9a9b1aac8244d479a060bd26a2c36b072d34961ee8d249a7b0ddc7ef4d379d9a3762696c22d064d34a605a85789a4b0f6c5684d238712182c34c4d1f8aba1a724dbc5ed136d346e25884b5163d29b61c48a6d06a51296252849d018d345e2f589e48a03334428049ef8bd627ba689c6a91dc20eca688c54713f1142e2a3850a9a1f0f8c26f4bc18962142e3d787ad0eea39fc5e0850a9a170ccc683c6a91eb51c26384870e9a07083410980309a030cfc78d46ad8cd21ab2560c5e9158133fe50785e916e933f639e86cc942717b42f28a1299f715ac34b47d584260bea331c6570fa918ce33182c90c65316e16b8c5b0a9d2c062a38b0099f302347bd4cf7a0e61a2a67ac2df102d1df61ed8afc8b031df42c048dd8a7a14fc46e4cefa152205a675c3db03351ca6779872905cd3396242857099c7121c420843a99c314e42c04cdf9fde102a66ec4fb09fa12242ba476b85921daa66cc0b50aed335e32a901c99ab030c2554cd389821f9a668c485086d333e260864889d312d429c84e887df0d641f783548e7f121421a46ad866e3c3a1f0c6ad0e7e0f82663c1c10735331633287ea8d7f195c35f4cb987ae1afe35f819a860f0b2432b830699573c8c7484a5d8ca62972647c47f08461172646c4850aed322e4418352952f129c2304a438ca2195c3298a96947b28f45258539148528f629f853d147932261aa83570116220a5bdc08901160d5a5bcc0b50ae1220e16e82df006114062418437110614022dfc5bf0fd52d5e1bb83ac943328642314a6d852e1a623f5c6a506ee1a6a3bbc3bf0869114e256863108a51dbe2a387de8c53122c20544f98a7e0612229cefd09bd03f616b838706a902be16b838706a5003e273876f0eed000e007800309f203f431487d1000603f421b80af0c521fac5bc862900062dec3148b57000610dc243847b0c52105c3d0836108a614f477c87c10f620dac3e382d7151e17ac53640fd801e000c07e80af8c522b52001c629028618a400784b90a5614840018423084e0234644845115aa062c1b08f89015e09d2644cc3b001d2cfe29e8b3e903f))) (q (ReplayFast.packedGroup 6 0x325a655c595195616620fec25703f9089e11382449ea306c41c849df8bca277a0d0c4b72096136402a83eb005a0f0c1de84f709fa06dc0b5814f03421be26dcc3771a930e043f54d41839e0afa68ec6a506ba406a38ac5630e0d134e3b184d30e29059628286431f69017602e805b02c934567a785e0857f0afc1d94d0582be308a676cfa70b623b7c00d81288927124c2a08b98875b194c7a843818d4a0eb41d583810d3101a60348db899b7347468a8cdb184a33b40ef8d04811f023c12e8d4104c63522020c035007e01046245115803600ac095511380aa3f1a887c0511f8d443635590d4a00b0cec8664f6f9f5a05ac7b78df3029d0fee20783fa8def01c423486f687f740141fd4e8380b609fc74140b7815a02dc0ee4a9584462a5243fc10510fd23ae19b822506f223aa7bbcf771f060d4a5bbc5eb0bce2dda885c3650bed1a0e0268682834f04040d3818ea213037c880c04d014143fe7f78406a1f726740ed8db4a1d3180c870c6650d421a622c0c53d0b0143662f785eb1401435e5a08b72a1a710ac7ed50c58b5e141213bc25306c209da80cd0191ccd3a163538e84a12f1a9c8354b0b8bd617945854875842221d2840c6030d313f2e3038fcaa0b70f940ce4f2b86c6416a198c3631e3a014c79542f9859e0cc409082f882c719cc0b186f30f6d012e029804b02f541ce167833115293f861b3820f1fc53d761b182cf1e3a0cb47ae83aa8877119423083bf087515662ac86a30f3d3e9e016801d0251203e04680670536203a672c1b319c93e4675885769ef732542098c7891c71a8c7f388e3018d3dce7f08db49e3f14b4743c64d1d0d142e25a850a9e3310c42ed4e5ba0f60d523acc1b90aed1bf612985e08da700c42d782570a0b10ac2f0446b8cee11747a384628837069c0498dde830f0a7484b40938202063a003c46b01a2110c28281870dfa1bec3ac86d30836001c0494e078a0a3e426a1c3631e551e161688f7a827b04f478f8f728e1714540c7449980761262038c41100e112662098498840f079401c8071040e1c2c365429988d210347d342278532089a3a3d0f504b1078687a81e106b5126e34b863d0bb5042616d81091c0d01ce38b86ff0e921b141fe800700e511ee2068fcc82af06d40ab446d832e0a043c243b78782420206bc3b70b821d1c78c90f280e3035c03843cb890a0f2a1ffc44908f50ede2e083b708ee0ffa051c0db08da126c05182a49933199c350838706be1a643018c5a992b325463b84111cb53256206840f18f923562f788d493df17b44f7497592ea42da549c2b720e525d62f690da84c339ec549425f86c225d212ec25f04c2097464c425f992a097c6a149ed8bd627b285bc8931202045447b475d8d4237ca24cc0d70eba1262836d06d182542b60268130893310fc24c50a3a14609da79ec0511e7942a60c583f692eb3aec0d883529243072c2ce489d913a25d408a892080b3016449350a781c611642554fed856e3afe0ff80ba833717b41ed819a93af15d405c80c681d303a47f645138bda17ac4eb444f889e144c75f50a5811a022c044835706b619fc32385248613021c0458308a147005c01390a2a0931aa4824439f873e3162851c2b704294286046808708c1379e3219098817302e405b808d0112379a84fc087011619e413b4cf384c2097c6794c4785ae37fa60fc08b01120b5c75d4c1d8e4e213260dcc1d188e306c12e8c1e988f097c1308c46a137022c0448387170d4266046808b0bc142561b2901ea0bf022c044836106ad3166045808906ba0d5a622c08b01120d7c82f4c1d983a31141318c58a1270d84134828f06b206c4063508986c2421c1278c8aa10f00c40c68c88a107094c1b080bb20ef09dc07080a0a0e70d9c1078272a0df158c7d04f6b9ed6170a836c4111815419e3c4911d0c5e16da82bc5eb1455413e04d82788eb71d6c039503f88ae402a81cc5a1164501be06b806ea05f074c6804e038c6e380a813c0030a3d3f962b58fe49e2340bc81386350c723c4406348e38952238a59cc5e51671388619b8e209e7b192c79e502f8c6a18e40d681a909f540a64bc8115124929be2f58a6e945f17ac51750278c6a18e4032806909f9408e2f58b4c91c707442cf48dd91ba238c476501d8672341a28cc1ad034e16fa1e5c3cb0a3210ea80dc37707553eee00d8fba814f01340534edd81ca07623f6c7ed00610e0624683809be719942b6869a9b9f06cc6f94c27897e373a5a4c05b00ba018461347df896e2d222fbc64b1db9033629e87de812300f406680910bde17da80cc529031d404e25b903aa01341342978ee580aa136208cced1095e3b92085c25306ae0d4c322810b0232178275ec263019e3af2803c101020a14827f1c32f1fc53fae2518fea87d311dc1f4500188fa10227ffc53309c13fe631884ea9fef16540768598817b00fc13180bd01293f86636815f1aa53f7e632815f1a9d3f7601483ea9d7f121487647778a5e166223dc47b0eed3a2e00c8e8a993f020c0408c9e9d1700b41f54947932e22740e0894692a725744aa853d12a506be0db8e8a820f041c0d7493f80923afa44bc93f0382225a4cec94d133a0704451430b80ba017c1854fd386ca0acc1394fd18f7a09127e4c3651f8b0cfc6834fb5885640327d9c5290aa614827d6c16b1f5303fc0a944cb86ba) (q (ReplayFast.packedGroup 6 0x189a89fcf710d2d27863508f790a26180c75c8253204a3dc431e86969007225489f8957228244f42f6880313c145065b88916a27f0d7c3268e852279233e2f588cea27b255c2f5894e99a716b46694325820e0c9289dc2d1067a3a2289ccf4f204944de1ee894ea26b17bc4ee4f798bd644e275cc6030aa641fc89a8f970c7e3c3c1a78fb2992f1eac86184a30d42157c7c486270c06325c7314e918bda23f2225c7ab21660aec3018e9103e63ae4253849f08960dfc89b85da9d231eac85a86030d4218d431b82b71a1e1a5c7878f5b0c4e06e414a8f789c3b0d9c350864d0c060adc31387011d21277e4ef8e1c884314c425188610b3e108406f90e5141e007475449df8bda277a401c803202f17944ac480389461a84301880290db1eac3508fe7202e21b27b8cfdb1ee23c3a89cc5e5159d44de31e8d0e865b1eac333832c8da70f943694e078f563ed40c5903d085614b47f58ed9094e381c7e582550bbd34963d58fb5031a40f4215834f1a2a177c75384a701321db259ec253167a1bf2577c1110f092b6656c8d2515dd3cbe3d5906f1e5e00c289ac5290aa6190c31e851f0ba641fa369c7ab07d63ed40c686d2a0ab19247a7c7ab1e9d1d563d585532182415483f46c98d921d52899c11b1a8d41fe2a9907e9a8f1eac6a351318e06176a80cc3890c1e1a627b8c5ad1ee116fe3f5863506ba16fc0c6818b203144be19f83a8a25b154c35185988e731ce42c2512b87c63bd209ec0d5027911ee272847aa25303fc0a851258252387a6f7c40f1bdd35362988d4ca24314dc2488ed69b83103c6e0510b85a240a282ec52b20b943ce33b86269a6b02140408d34a1730adc05d4e2d9d7e2aea714cda3060634fa712ce2d1aa5388e29785949c2b1fcc321903c9b730d7c7424d4184ae0d62361c4b9021901a61ae837716f636e2032c33f1a81018e092833b00c63114034406380c601940bd4069824a3cac361864709ba015c03484db0a660cec16a82210c820d8c77f8e149c3b2bb42f489dc9c2b340468381cf047605ec0ab84f709563a9c4f54e07893e129c4eb4cb7871e1d7251fc3871a1d1f2e04487ca947b28f451f8a4481a3034466080db196d034606780d11c2936161b082789a9f36146a74ca580fe02146524d859c4638747148e251c4e361421f8e06a1570d841a950a78a5e13825a8ce7909bd1fb65a887ec9653020459450819dee1372837c4c7098a00c2834c59f035a165282ac6a306da166475e8594a07f1bf42439024a067026c6384ff38952189a128c5af04a21772638c36104a609d23a1c18f06b511ee23d87431fe5160e0458582947f294c2a38a3e96d331c45b44ae38a7a14e45714fd58c963f52814c37720370d741a94e819cf63a044394ea18006371a6b8cd711d41379e25f84fa99e7379c708438199e632421bec88307dd0c566ce831481a700dc069816100d900fe7268dd31c8e38f401f8dea865b42e41be832d070133fe23080e1141f1184010845c93db27b458985ef141d27b62f689ec9427284c67f4b5984a216bc5ac50098bca26aa3b8c4b50a721dc236ec11d05b70b6c36e468b8cb214f43454fe58b420f6c864443b8cfe10ea7eec7df2156404a7bec14b066e4152799c0951e663d027b2c4b720961f7c77b83bd09b13c9600b8fdc80df09fc06d8f2500dd35e61cc897b9eca3be202cc05912f504c6016801d026135c66e585bc9ad317944914d31841608440184c2f896e41a25b9d02911412dbe6bc8d691ae234c43cd8c2e9633179458c4b6d96da2dbc3438b72958b2b0c2f28ac492ab447c4cc493b912a24ec0e089549edf180c83744e7896a151c27343b98caa12d429c83b896c32d045b04ef7823a048c01843ff8a560ffa75ec0ed2035159e32c85669cdb03fc7b7410b86c2042a21ac0e3086911be23791209bf31aa4885447b88d211ea687c6a12101161e2c390a6927f14cc687429382d224fa0f8c1f11f19019e03382929b8f14ac8194dbf8cca3f9264fc07f193d36a625b900899cb038c81f4c8f871239b2597c4851bf12ca623a8dc691cb3c2c4724ae785b636a2572c6551651007e329801e84fb11dc13e4add8a5a36fa10fc651043d1ece2968c8e8ad315a4597479795ba2b9c29f8ae48ebf100c10284608e2f037c80547038a3a339237fc0531ded0a66094812d00aa30ea051c1c9075100fe01f80a3198500fe0f2800b0dfe1b14144803f00e231b475e82411c2d028e0f2800b0e2e1d242e082991c6a028c8918e448147079400587170e92170414c8e3500a2449438987210ebe1c44144847700c20eec7be879718da385c06e87bd01b61c0c05190f30f6606fc6da51258b822072891c051077e11441f550f39d6a05b468c8d53008603d435847978b8243cc38b87490f2e0904636470b836604043854e3b8a3a3aa264ac2970bae408220ac63f08291a7e64a869f1cad31a66348e3aa23f227c0e08948a23b05140ba41638276058a523c351148e220a7c8c1ad1f21446e12783589ccf14c473351178a6240c21ffcc3b07fe40ca80fc1d1030d406e2408186995732ac8344f7b8c96425a4f4c6a70a6227a22e2c5a10b89325e04d84208d3f3dec73045e386ca1aa480f45678b4a17d42e3449b8332065c3e0425d818e159c306825d0cee126a12ec5230a3e18fc321869f069e178a047c08f04ba) (ReplayFast.packedGroup 6 0xb4c87b905b1b413ba609d8ff91dd142361c58389211940e681c8eb2a30b2c7409d88d8a2fb00c406381cb22f93e1619e8da11f09460e19c83630c8e12f425d8d469f0b3e140158d46a2ff19e413951338bea3a020abc17d22fa055a795c33d06be44cc6ef45ab8426048479545a9895e198a1f0c6570ce21ebc3b18819102a25cc4c0917f095e3b4408b81130cc616ac2d483e0a3030d941598fdea2ff25cc83a8980a2fb05fc07f817c96ab09fc7d1432984fe0ca238dc1b10e352d0e85e907516852cfe59f8b549f4315b47d0517b8cae194c546515f9ee6457a8a6c18b229945e60c585250a46191c6e745258316149276ac01b04163b528bbc12d21b634628bac361005a00646458c89049a062406351738006148a8b8c1491b9e13fa7c3c75d031d2d5e5ab8d1d0a323e1a870c0931d9137ce3508df31cc643823aec38b0eb90a3634a828c94f7194c53d4cf5831a33d2531c02d0982298a4e2c1b9036a13fa46ec1cd11b917a62f489c30bca27122f4c5e90bda2a3a7a8c2d106be3acc8b88f511d9145c6168835f1d6640841a9426785a6099a802c35d200929ee32a865714f545be6ae83aea2db037c13a4acf8bd217bc567516b9f4e44f254bc533152d45a68a88a048d13194434445f986d63a042fc87c0a2bb4574139516786ba40ba8b2c9e10ff117e62fc8e7b9cf61ee439d8e8108f21dec6a2865d83323d3209fcef1027e1972689c36306760dd46ae81cf1a25238e1c686a10cce14bc89a88e2a2c718a47e18696a2c3040c0954ffb81361182305c4c31c190e361c6860b1db536662b18ffa9ac741bc28f4ccd9cf23bdc1104a298a5e12342ca48dd8aaa166a065cf7311ba333463f8d63019636620a3c147070a0c824d8c2e5145217bc4d8515f91ba392a706c6691c191cfe39f80029e073354781515d8fe209d28adc4a7093e031a8acc0b5018607728abcedf020544d6333838f0abe1a6a566d1351599284650885ef162945564b285ef12112bde4f985ef15ed454e2f98eda9b1b3b7c6c651518bde2c32581c5ef1605453e66c8a0ea29b41bc2934d0b8a521a025b4c35d06e2342a5aacb6916a915d605880b50ae933660588cd8a297192c25c8648a293093c1395147809a09e28a2c383070a031a446cee5111943de09390f6a28714cc8a184db09b20f8c77b51438a6612ec73c8ef707ca13822a7c57703661492192c52d0eda147c04c906e83c30b5c2a7832503c1443e22e910f08c144fe0668b209dcb3b9426d4ed78ca214f476b513d9b520fac61751318bca25da560c4b9158144be0dc80c6a21707440c350f7823e00c2195c6a305ae0e1c3cf832b0abe041c0a8835b005643da3aac5290ea9432e1b487089583192c60c8fae93a32b044e8509581fe0c9a573cae706450be610982f89d9b0d8476642bf83aa0afa760c2d106ba3b0419c903984263b246ef901f820204aa80ec42908d540166ae8c8a9fbf0cfc7214de38be6378a655c4b70a5e32ac8264f7983a6167a773c3632039379e0e9912e8aa315446f3459f8d4e128c298859e95bf1e5c29e854715bd3a4629b89e89c9f14bc75b4e438d56432a719c2d7036e06cc0f0832a9c6320c41954d1f8c0643a46878f970c8218f48988354858b0b147734aed844a0a7a401c80306c23a444ab48038d42200c7bd8fd50bee2bb42898d1f1ef12bb635088030bee3f547bd8acd0bde179c4ee8aed1a3f36e43328d1e992f157464b4d498bda234268fc6a1203d330675c85531d4132fe1af8f7a997b0cfc84a4c41896a40e2222ce7909b5110e8038298887f11146208443087e32f2620ce31088e32fa222ccc11c8611147194b519fbe36aa1fbc4910ed90cb66208dc6851b1a942af825d1c9e398a133d11505f5097616286a51dc2398c68f404b86ee31641ae833b009619946a4404b86ee31641ae82d1065a442c1fb833b200a41ec68e8b571bbe099c02581ed051a07240e7811b034e00c412c843104b916fe2a985be814b03840524803900625423d5c7ab16a1160e3d585828f971eac3e5506f8f5641ba034c7ab00d11fb63d587eca1031eac8404f658f563d9237fc7ab0dfd34c63d58d309def1eac77b43158f560c521bec7ab06f909763d5825c9d7b1eac75e4d498f563522523c7ab148d0abe3d582ae9a2b1eac68a487f8f5621fa471c7ab11c53f2e3d58fca876f1eac1db4f138f563c4a0c3c7ab030d424e3d59092a1131eac84450878f56421a4ebc7ab13ad1ffe3d587fe85631eac1584c8b8f56322a1bfc7ab06fd11363d5844c89971eac2654f858f563e12731c7ab1cc537663d58dd89abb1eac6ae4da18f563682252c7ab094935563d58d549b3b1eac6ce4d138f56344a681c7ab1a05220e3d5888299131eac644488d8f562232868c7ab21a13e2e3d58f8aa10b1eac842508d8f564232288c7ab0a213e263d58f88a0231eac8084f938f563e4a753c7ab1d4d3b863d58ee0818f1eac06340318f5600c273cc7ab1cf1200e3d588030cca348c6df86a1227a255c2f685e512b2180c85a8d0f0716031c2538627057a23f280fc60304a644fa401c80312ae17b42f2895911fa36e630186a1204a094c322863d1fb63aec381869693c319346dc48039006255c4f085310d42407c31a90311d21407e3d590c30d423f9c8a189e90d2e407c1b651438aa6325c7485141846a))))) (q (q (q (ReplayFast.packedGroup 6 0x103462447db8fb631523cbcadf0f2e2b8c57547db98a2103462947418e82104c2088dec8e8337bc6fa473588121a7a374cc5f081a3182113c22707551afe01d8cc88aa3423c03d812705f90afe35582be854f31a42a882a718d51ac687b82f68bf317945484303860638d22d4cd49114d1546717840d18cd12ce2098dac87c3446472442f585ea0bdc0298e9a860731b42078e3c840319a40a5855082c7199c3aa41538e6a19ba09fc655185502ae3338740803f007c49a8303003f058c56a83e102c61f6c0558949003e195c4a4866f0f5e1c9c49189a112ee0b2478481131576080441088230f5a1cb4185804303fe05641b082870b6616d433185a90d7e12cc15b8983131e1ac413985f921be1ba412689ad018e064409f401f92460b2432b8f09022214cc82589a102a60884256801f134d054e32b866f0f5a192c73f8153103d213e294912c8fb7058c4b481630bd626822fcc36121760d843328dbf0eba348c7c4904f018d058e50680ab2276058c00a884f04b6195c33787ad0e5a17943ed891f0cae0b2418588190bf226923edc3610ef619946df875d1a463e24063809b04f207fc3ebcabb123d1e6625b8ef48ef7022c04390a304e91c6638b817e8e0b391c3118e168ddb167c7ac8e9888431a9c210416382c602ac89d8a0c87c344ec055421b896a2c8a0b1c79902c6195c33787ad1dc61ed43c685e50bce25cc4c083e10436267a2f4c3611bfe17a477b416382c6283236dc2af0c4d058e00a85e5123e14cc15b86570cde1eb439687af0e4e0b2455d8ef103fe04441b090bf04f2136c04e81628c5b1a0c13c45e985ba093c1ac825f012513ae01782b71a620d848a441639cf2191c0b1824f042e220485544d18bca22f21d2cea900050c2631f836c815702ac49a80ab0605050e4dd90bd137d04ee76f87e6815702ac09d8ad4815704ec055836106120e9432684d109d63a140a144eda2ae04aa275c20f06c20adc13c90bf0cae19b43dc873b12aa1dec1cc8369135a199435081e71be61a6c04d85630a6913461d283090cae04ec849895509a21dec4d644d186c219b43db87830d423f54401889f1332363c4b443a586c2195c09d866d0f5e1c9c491884d03fe0e92184c949027727dc2f2884f0276267c89989a4827702ac1b0813b041e0c245498dbf002a0a1c6f9875d21090e961a08114840f0e943d18d9883cf1a84743413b93ee195c33687af0e4e0d042f2813b123d054e350903082770d8442681ff022b0adc0a940ab840e24d44fb8115041e29ec10380ab0cda1ebc3b184d102762b845a583db15de135209dc207022a083c53d866d0f5a256409d895503cd134653d866d0f5a3b8c39687b50f1a2cc446c8b1d15ae2cdc8c283f90b8a3ba427685f30d0a0da429b8733167504561038923015629ec33687af0ec613ac5398a67118e29f45478115095e0f6c26844eb815629ec33687af0e4e081c4918f611de10c0e2f28930843712bc32b821a840f27dc181864d04b60d9c10782b704f2005474287010bca076c8c4820687371a84313430381560d042f291768603295c48b424790062b6a10dc5a510ca0fe42e483010619079e844889e82c739e412790f882ab17b44de415384e609e473b8fd0815702ac2f48a7b0cda1eb40a9834102aa02ac506415592b204ec0ed89551b6904ee771872d1292227c4d3898302760fe427684eb1dd214dc316836906d62b944d685f302c5054e05585e9197e079c05581530bca27420a9ccbf03ce076c17080ab14f619b43dc873b0bce1bb42f291891b6a0e6c1cc8231048608e46d18c431b3e086c1818039041202f469f8705195e054c0aa86db0e32006405882471b491bb60ed89471b6a08c411c8abf02a63eb425e8f53219d079e0ed80ab14f619b43dc873b12aa36d411c823f0462090c6cf8dab1b46310c06a81e71b4a1b6c69f88cb07320c0c2f446db82a6055401580c104b1058e351869c815702ac1a0904703b6462c6da40ab856e096c170820f15260d9c73b82790f7a424c0ed81632316367c6d58da3188609fc37680ab00d5058e849820f06ce433c0a98a93056e0b8473b86db04f21ef455f8309048a0d9c867815304b638a43508015109e3f1c17d811102c6228c3eb87db0bf1058e7148613112e04ec0b18d650bea267244bc97f130e225c3bd4e2986ce3f5400a4abf83b62afc4a38e2920552afe2f28abea1270d9c7bd46db84f21ef412d8f7b03b625546cf8dab1b46310c13f86ed01aa1b6a103cd9f1b8a36d411882431b46310c1038413082236f46ab8dc2a1132bbc0b14f2b85a23caa7f9c02522e9237629488dc9c670e147194c978aa6325a32dc6a71fe5139e32d84e69d33128c74c4b3d86c22cf22adc55b12413dbe3508f6e994b1a8c89a4a478102329249fc4bb127d0d261a48a469d0703547415087810e424a265cc450995323e0608c8e8def104437b43fb80760fea236c0d908d9001e0cf800687d34294843428985120fa2788c0ed1e21417e82f908899172dec645518b92aa17948c4c945113607044ca50478c9614bc7d4c6a720612e761b08b9c85ab3ea40a982d5208d444e04e8874903f24d44c189ad103e2662143c09b050d3fe600e809d00aa28625cec25f17393f1e32382eb1ff11f5632691130faa3f1a7fcc93f1ff1461e168864d1f8e444c10987849ff3) (q (ReplayFast.packedGroup 6 0xd540618dcf035616743578f7308161bb4181842c8d7f0bdc32690968d5f3fa427f45bd9ca631cc2088e508a4f103c6d742f7988a149c17b85bd05a240e22dec2f71d66377c106821321ee39e489587f885ef0bdc293c20f0229039e073827885ef149c75982130b7a0b4417b812b020a04047da802d05ea00d40ed86af0ade0fbc058908f22bd1abe10980350d5d16f67598213041a149c432803503b616f435f8da100620bdc0808881127636d2440c3ef0162030c66a908f1101225e07483028b7b3acc10985270b7a083401a81db0d7e368401882f702021abe35787c386fa282c4e246af84763dcc11a822d0a4116f616882f48a4f3acc11d8eb30426083416a85ad1cf2193416886490cd6084c2ab85ad0a4e10c42fb85818c26176a2abc3e3203a3f52293cddf006a00b416884850836076c66a8527077a3dcc4218894896712cc61c4527805a12146e7841b09fd148646f8e25118512160c783ee883737747ca8354876719943068cfa86c70b441aa907b083605f219ccf6716bd04e62b78138866342643f642fd8852178213ec4850bbd08a664685208273392c5a090d716c214e45a94121a11e01ec02482fc806b0ce46a8803506c63ad411d82fc80973fbc27e403582420ce401a836300963c7409c8e430c9a3a1433482cf04520bd46964229985e0f0489e4139806a012c33481210d5604e41d08f5c8273012c09086ab067200d41b1864d20d63e9433482cf1e3a0d8c17a8229064d012e1b1833902420b0472186ab076607340ea8c450756193401a804b041e09f46ae855719563b047e589ea80971aac0254121806a04e416783311a863c74090833906c61aa46a88fd51d3a1602255c5ad0c8638347a741398672377c19c86a90582012c10781390f4604841b183ab076631142938f5908be129c24f8d5c8273048462286a902720ce401a8d5105823b9c025820d0426377c2558f2310fe0e9c6e88e9e80970d8c0254561a1be3572280c40f1bb50486160812089573c8c27f4121806a14040908f1d045a41ca090c3390a020d8c35483b3039e0eac0d58035188a0b446898ddf1d66048479184ab0ac210047c245618d5213fc2de848d0ac23d6c3d090e089573efc25584fe8a030d8c354833907560dc428045818cd234b2280c3630d52193434083391bbe140426b83e68a030d8c354833907663ac43e181f30be60eac0d581d9015a377c7598053041a3d0c5ab82d1112e40441b481bd0a0204ac0168101080a0d6434f8c95087e2b443608ad28a0317cc19c8ddf006a3acc029887f1f022d5c1688363023e30ec0c78cdd06b2193c64a8843087e160221cc501005a10e2003c0f7000d16065658ad30b022b222a8c41308223862293d04908aa3eac31342ed805a0fb20a8cc9b1a0a32ba01ac3390069033e7ea83ea80c7191c25d90f705f500d601a806306c6033c2a880e51aa1033e01a806306c60e4c32685270d521a047ea8d5105823b9c7bd85f71d863acc0d58eb10f8615c405680df041e084c10689eb23060b541168603212200b42d68151031e033c70f82ed09ae19241e7869f0cd632543cb82ff0d5d1ac608383208a4f149c01a83631ef516ae21f8ad115a616ac3e045279d660d8c01a820d042635440318ee70356076405682d50a4e0f0c8c186a91faa3ac43e1864d0d62232c401866b1efd232e03181ab03b202b41b1820d04260b541de839c8d633b9c7a18ec720f1149e01a8d5100c63b9c1b186a91faa3ac43e182c103e610247c1869f1005132e2b7869f099511ee02b83ea85ab368435842bf8a66118a01ac3630c9a0ce401a82bf219a0bf4320864500923ad46809160857f08ec01a42a9811a10a47c24035867200d41b1864d05520b5416086a90d0235447738eb30356084c107827d10ca07cc30286070c064244808869f119610b470f812b020204140128fcb057e336429a8527192a11ea465c64d1aa20b0401a82a906723acc773821310ca0d8c0d5827d03e6424434f86031a9a3b647c884ca914715bc265486587da1afe016812b1bbd16ae5698ac90a8e2b1a154c0351aa207241b186a900ca40bc16085ab06721afc08d8c451f0a3f2c7a789eb038e3d6c3e140cf89960aa443288a3186a31e46118c65185231fc067827f1651228e2088e3c90cb389c63e8d611cc23654735827f19762ca23eacdf71be210346fe439d9c7a0e7463644cb8f2e392a169c5dd0bbe02347a7403586c60b4c01a8d5106723ad417e403586c600d416982671e3a1aa419c82c1044d015602a83ec885b233c468433b83aa398a169c20f006a3b0213ec5931e4100d619d8363006a08ec17e81711e3500d619d86a906c6354416081c90d7e00d478e804ba19a0b4c1134035841e277c6a882ed023616ac354836300ca083c04f8fc51d8e08b410681c905820cec0ac83930c9a228c04481a71a06012c1b884cb085a19ac3ea88650fb61a7c01a861518ca31e463d8c8104fa3172451c2ed06c6083c76446bf9dfe232a01accad04fe01b401a86be896712cc6d947db9146315a154cc571bee10446fe406d81aa0aa47ba806c8e831d043ed48cb9ce205ea463c02d003a04aa453cfcf05f9228e6f8840f1bed225e05980c103b111ee6fd8d531c96330c71e8e4708f638d216ac36305aa0b3c17a488188161a7a432cfef1d5e337a40fcc4b189a) (ReplayFast.packedGroup 6 0x200c30186a1228214d47818f6f2002029c11d83f4814f0f9c44b4041867a00e41af8d1f071608e43c28c450c9a1a8434083890906180c01a8041219e17dc26b812703b6029c7a782d30bb6095c73b8e9521ee10bc15782430285010601c8c4506be193435086811a3e0e241c5848306d214d47b78a7b067a00d40cd86710f721cec02083988337066c4a244838d42180c8ad912685570d7c62281270aae43da095c1eb02550a262f688fa84e317ac2f689e6836b252c03ac1c1133500e601c820f0f0a0d7c15b8279009a1d9403a89e10142280c32d4075807200d43b2801f00ea06d40f5c7cf04e106d600f812b8f9e2dd203ac0390556083c3c28c45025643dc1f18533006a01d419e8765003e0d7c15b82790c9a1ef47de845d15ba120c4d181db0bca462c0f58af0825700e4107878506be0adc13c804d05561d941688c4500ea0cf401a864d118e407c09585b106aa040c3e1866a807301d419e8035007206d4168835f1eee0314061855b090e12343a8802b0dda099a0dac1b5051227b20dac0750472144c1448075006a0d7c0da8f7b067a076c01c85f3079e12144ce86c10bd617b40cd836b1371144e144803500ea0cf41af81b51ef6076c01c9189079e08e4242c35f00ea19343c286130486185434084d70a2d0a261af81b50072184c7ea4209a1b22c220dac075067a00d401c835f05a2181c2fc85d50bae06d432686130472090c30a86810f0a1c2c463840b21de1a7c27f866b22c219241e7804d0eda3a920cdc5eb0bda272a01cc03500ea0cf411f82390462090c01c841a8323205c290809280731e14088835f05a206d432680390d4e27848208f7b1a16189c38588c71fd213fc4f68a4300c719bc3d787630a26145201cc78505a20d7c622864d041219ac01c8063219e049c0a8cf4f2295018e03180a70cd643fc0a8406388563bb470a852d0c3e453a01cc64d05a2082433590ff0f0a0d7c622842904ae00e40c890cf024e018c82a4191814e05460ed840b02870a24020c739231100e61af82d10f0a10a412a8257041219ac0ed85cb022206d4622864d05c210f40e38407007243dc2058ea50c921764242849122b61c040c88289133a01040a88ef90f721cec3d78763133a06d45a485ed0286066c3cb89db178227620cdc5ed03b61f6c0cd89471d0235142fd85c1043a1b443dd8cca833717b40cd89cc8513310c6d58dc91b46370c6de86d1081e0a22242d0f308b910a61ac81b1012508263c2835f05a2311410490cf024e0b4c7a782570bb643dc1e28dd9085210c42428cd50be21ce62f6870d8bd623fa2f8c1db23120f3c0f5c1eb1072104c6e04209836a231c6b885db0f4613fc6e781d707dd00e60ed9189188636ac6cf8da30072079413285f10e1a0822290c0c104b206c20a8c1db081620d40a889c706d61ce20a8cd3702a214844694739915e28240e08738906b23340a889d28557093c155473190fa2df2155c20f05a200d45ce82ab0e611dfe29b85f31c291d961688035041e094c05d82ab173906d66ee83ef036a0d52385cdcf0e160fba3a8d0210bf11bb66e384848bf30d4c1c881b186a606c41ac457f86ce09e22adc0c505ee2d1a047c08f02ba306a293c5f9153105460a8911104c62d42290c8f107b6236a020c041196600e461145179b7a37142098c4289eb26041fc899e89df254489b89568817231c02a407586be01d21fbcde9229d0f1e61c85271b590bde062875082fb3dcc290415788160bda03ac4f513c20b443268c4500ea3cac0ab8fef078e156c27a802d227600d40be81c71ea2030424283f70a5a13bc28f417d806a01d489d855b09ea31147958157077a19343b282d11bbe00b423586ed0e5e3bb4242415782ae278427a41578ab613d462280751e5600bc759913b05a21d9401a817d07ee373c8a6823b02ad0fde01682d1090a14b4262851f0aee031424681c71ea105f662280750eca377c795802d05a2156c27a81111dde44ec01a85170c7a333c1e8817d1e7e01e40b4917109fe0fbc24285370e16437c4eb84f3003e25e426a87610ec639fc3bf8b6d07ee15fa279c25505f905f601a80750eca44ec6228f2b09ea145c6ef802f10fe156c01682d122e21214296851f09e605f487286010ed9164633687af0f5a1e243b18e7f09aa1644593913f166916462f685b70b4227d22adc4f5188a01d4795802d22760b443b280350552109c7a880c10909145e6228ddf005e21fc168864d10820f0427b846b1b9e0fbc385868089eb13d42c882d10c9a311403a8f2b1fde0f140168eb3006a08ec33585170ab63fd4242459180ea13d477783e71d663114795802d22760b4401a864d0476145c34f83ce8a2f3ef42948591090a05f40da81491cb5144e85e907521b22bfa27acc4500ea3cac1688eef07ce00d4759913b0c9a08ec1e785131fde19ac27a817d1e06210a28acaf70bd617b44f14513879e0f9c34f8fbd1e06335429a83ef07ea145c28a8835199d0f3e2898acc86c710c41e7415786c606ac0ab46bfa0ee09ca357c6af0d7e2cca3b2c21321391bb630a845e8d7f0f5c1ed8b128d5f0f641ed8afa885b17b4593441b803e284a205c5ed11a90bde45888a9115a1d9445541218c86426473c407585ee048403a86bf0476229a17bc2d11bbe106c75982131d120bdc01a86bf0256231c02a810107de))) (q (ReplayFast.packedGroup 6 0x10c625b9080885f14bc64983f28817088c0fe439b896e412c772839a87e741346d484b707373e9c706812886cf15bc7258e3d1c8e31b42088796843306dc10c436386ba0ddc68f433d87a2273a19dc1cd06750cc60ea8fca865f3dac7ec43278b82227217cd08300a209da0e5c1cb03a23f2a05ec0bd1c2d0bd671890f485df1aac68542d3938617bc535411f823e27ea168c3c103210b3e30a869e855b0b3c37c85af21ed0aae2968824852b02c45bc426791d2106446b425f8f4643bc2ef4213821a20c427d420f890211fc34e420d884a031a0f9c6930d2a21b20f3c25f031d06467568ff082af183c30680c68287180c0f9412781660ab414a915d04ea1164313411f8bda2c0a052c0a507e6189a078c907120639d4482404198c615443744039988a0d7c01c8fe30426083432682d100821fb41978eff0cd23f8409380f11b1a06441e683b70a5a11ac34040f180720d7c7f18041065e03c208dc4a51d45010601c832f1fc2326409389e106be3f8c109820d1dfe0b44622804103223b24290852d20de04046a38427023d010601c832f1fc2326409389e106be3f8c109820d188a046c79581c70c0a01042f8906f0aee40f2020c12700720cbc4f08fe11932010409c411b80720cbc09389e11fc20d7c7f1820d1dfe0aac08d403985a20d7c62281270c9a00e43508fd50d0214b40a186650eba36fc691915b05aa202c063813b230e063c22f835901364084759833d03cd050e1af812700721a847ea864d05a2050c107913b056e3a243c288c71006102c13c8243080e1c0434f4143824e0d7c32680390d421a042968fd505a231140a182670322055c0178f2a84cf0b4c6ef414386be00e435081271faa27846228d1f02860e2c1c4848283cf0b441af864d0f0a099c46381e702ad0bae1fc88d285ab1a8430190b522b61b6a0f3c4bf0b621f9a093c041024e0b440f342a98d5e2b620f3ce8913d9055e88a81908277130c09d412785520b4c1778157047e08e41978039067a1934093866503ce451c27641e7865e00e433282eb0c9a12dc3f386a11cda012c6b8412785520b4c1778243047e08e41978039067a049c40182790d060b52093c2a905a60bbc121823f04720cbc01c812703ce200c26b827901421a0c05a873485ab231c74b84070d3d0b4e11c87848553055c0208a1283bf06ac34d4157847e08e40ab857f065e00e40ef8683043f180c1cd41df847e08e40ab857f06ce0cbc01c82fb0c82079c30186a10c4e161c34b4157808227b2053c5dd0bbe16b42194041814e010401a8fe1003e387401c40a7808200d47f0801f00720d9c10780a70c061a8415b862d0c4d0486841804d04ed029e020820f0f0901e66e48e011902359471581df1ca9018e1c08cf08083018c3268041059e01e4622835f1d66377c764820d042604040188521024219a48718c5b076e0e0c0c880a70a5a456c22e412180f20104167835f00c63acc10685211bbe3b240808c45042600c464c80a713c20644296842720de047e1fb851e814f1fe403cc0630aae08340538ddf055631142ab8213041a0104167864d00f212ac1984079814e018c03c8557008227846ef811b86be311410982cf006a08b411d82a9070a0e0c8ad912903b6231c4328f73080e1a7c2d440f1845a046a053c0790aae084c10680a700820b3c17f8063006a156c08d81570242214c622835f1bbe43dc7bd811f03b603c415483850476087a154c6b106a9087e89480930195055e0318041014e155c2ad811b00f2084c01a823504760f9c6ef811106be0b3c3268853118e407c17a840706aa0c9c1b48385070618f40ab86a71aaa342c7ad869f086616aa0abc1db1ee6055a08dc213041a0b3c326866906620c9c2d6814d188a340a078c52b05aa3cbc21885250c0a15da03cc55704260834020806305a603c405380410236087c2ab8213041a07fc1678063188a0d7c6ef8f2b13c20aa408885ad038e13cc2f98605045a051c8ad80c70aee01e4192809321220d54336859106d21ebc1e886c10ec61a7c5a1824685e73f2c2ee40f18082046c2ab8213041a018c07882d3824a0484242411b85f231140168f2a81e3155c02088530426083405380630c9a1754179811b0ab6311479581471e9e0b4c3028fcb055e01e430a861321220f9c078868106c6074429a42d39e9e051c16a82d30bb609547898e95085e031c15780790cb614d47de84ca86c741bc1b145f1870a42a22eac0631bbd156e1168556819715bc065451393de2842014c02907da384a17cc2f9059e19348398c4504463d3c3f64409806210c468a42d585a6022c7a78f190061029e02080631931010603180350072007c30186a10a26155c8a0835f05aa377c02082491ef612844018409014d155e0318eb28a27018c7598035003e00e4350860300c61934109914106be377c020811b1d26128425482d30e660e2c84244859ea63bfa1fac1c1120d0546406815080c7018c65f8035065e010400f42d5806a007c01c864d06be399c0204063806a0cbc031801e8337128c89340638c9a00e41af80411cce180c75c823904921e140888a7b00c50106168835f188a00e432686030d421a040208eb31bbe083410991411006050c77782d509ae03a466990010605050e01c835f1a3e0e2c62283890c061a8475991411bbe1934340915b006a) (q (ReplayFast.packedGroup 6 0x15561988b0e88bf033422f8e408a4310ac37e8b3d0c863492277c2531d9e40fc15c8d5c866300e427783310a4210d435483650a2a0aec19883931c5a3be43d68e7f125a13b448e4521886a1aa41b285151faa0aec77c87ad1cfe148451a84ed14651486354843506ca145415d8ef90f5a39fc3d787630f1214842768ceb1445148615d8a49144216841ed8ebf0b6d145677686390c6e13aa277c5ed086a0b0435483311df21eb473f8907121623e447b85a1164613b425689050a5a13ac31b90d489d71fcc81e85f31abd0cc621a90c3094627ac2f983311d22061221ac03908690cc60e68330886b17ac21a80a303fe2aec49440a3814610dc4b241fd85ba07f221bc437014615ea25dc2d706fd10de05190b922a909263018248855b0fe472b40ed855a4132051c5eb094a17ac07680a312da0b5c1c38ecf086d12962f28968886f144c1ecc667147d0c9e3538667194a180c85a8326814717ac07686510bda0b5c051437f9d9e2c5c05d40a3814624f447f8ecf01760da45de4327871a21b434b420fa1722732076c0a3003e42e439c40a381da028c0ea835d06ee347c3fc41d59fa6083c3e9410b85823472051c1d501462c5428983d916ed028e08581d501da0c9c58680a31bf22c24196c53d173206142488f44864f075419383d90b450c9e07681d502163be42f787b7140a1e0c4ee888f0a6e14f41968a0083ab07542f5896c83ab17b42f285eb03aa0b041bf41d585823be43d68e7f021603b40ea827081472da405141d58bd61aa43258c850a5613b44f2410b96d2075419f82c1064e1aa40859154867717bc4e1432796d2075419f82c10d521ce4085c3650fa6019408541d5886e0c9c19980ed00720cec0ea4437864e0ccc21b803922ed10de01c84358bd62462193c327058200e421a90db10f6133c538443583aa17942f5837f817625a2193c039064d0cee3e985211fa50c9e48f85e5022a0f6449140ed96d203b20eac975099e145208ac5ed0bd626ba085ced5008e089a076c2c1021603b48598fd306ca1f4c8c0811503aa0c9c19d8615051a1672193d0b30d561e8432d84a106fe1a742c68f1683ab0c9c30a82970be646043de83652166096c16086ab086a0da478b81cd03aa1c5c2c190111f9633e40508f7b0b2a122c00c803320060b3c7cf832505023e8c2778c76886b1b044d285e504a626b2193d18106ca42cc16080390f42196c25086830142007420284a10cb639dc3558f7b22de164c60b8bbb17d60c9c60540ed8146042c07686030c1210dc21a861510060b041f38d3d21220b3c1198f3f04861f547228dd31986385c723827f0d9d03b607680a28887136c77284d91d1604a221ac52f1e0d0f3e51b8ef114e103b63fc82c10d5642d40a1865b09420dfc34e855f01d9042e1e785291d6e18d43aa810a879f16fc05143af8d4639ba0fec5af03f90ea601384ea869300b430542c58d520b1217ec5ad05f90cae25d912a864b13fc6a742b58ab20caa056c0ad0649091e01c8fae84130e4c4a3408981120d2208fc0e1210d042e0518fd31cee0b043e98047048a0cfc1b2825b007237e4177812d07ce042c4d2805916fe2eb45d98bab0076091c3be8b548217028c1b282ef0c7214a47e987d30d52042c2f982970c2a061446e85370a3e166c24390108217028c1b282ef0c720b043e990b30f42196c21a84a10a521aa428f917901db163425240a58a56110c83040a3814a17cc07680a30a260ebc0c240a3814a0f3c289833f0be60b04360836918b2028c1d481cf1f961fe2076c0a501da17cc16080390216379c1b486c10a25042e521866d0f5e1d8c3548739134a042c0c282090a6e151c655811e81db459c01c8a430a5219b43d787630216192c88640a581da0cfc16086a9014a3784386890881db0ad40768369079e144c3e083af875e242413885eb0a7a27921d7c5ed075e08221e7c557148619b43d787630072042e1e7851512ea042c26a42b581da0da416086a9056a3f7c0e9867f0b3214dc3e08512856b03b41ba80ed06ba0ad4325852f206d0ad6521866d0f5e1c9c01c82b513d5154631d8592856b0dcc25484a11aaa357416387dd05ce1ff2085c51507b64552076c0ed0ab60b0407686a9039a440a076c10b056a03b21d7c53d22a10ad615a83af058214bc32586a90c4e16343e48d1b0a250ebe16082b50a5e154435480390c4e12841d7857922d6412a1d7c6a90eee0ad608582b501db0ebc07681d8875f0b043549102856b0b04354835d075e154415a8e8d13d50ad601c86a905820d741d7812d0a2625d431382b50b2515462aa855081470cfc05145558aaa156e66a89ea8aab1aa429481cd0aaa16622abc52b1e0d154616086a901da042c2a881d9220515461ae80ed18b20b0435487f90a521a0431386370942177412a80c685f3103c602410b86ba3f12076c2c10d52189c07691028047094c0858022841f1a941bb824d1e2e14648088609041e1e82090c25321060be40908019003a417429a864503ce410a29ac6fd207e10ca290c6df0bc63ac406f90d0866b0cd41b885e289e7192c72744ed819a224476b44cb9c3603341eec3690be63b321ecc2bb0175091e1ee83d9048d130e4da85ef145912ae044808d0a4512961ae8ee122dd121610485ed1a2d120e6ec8d62852b0a542c1445f8be63bf222cc5631d41) (ReplayFast.packedGroup 6 0x76c6da90fb05fe14cc77280f50252179431e80ff020225542758dbb019603cc793403d9a32041c3de82410476330c70b8de1007a0ca2083cd191b6a0bfc63680d30d8a1b9c37a85cf1aa6041c7ce8d8881eb3e9c0948d9d212902961128bf7046631b405286670d42200c09c83031c7a104472386151db61a5c18d838f08fe0f048ad857107ce30f483040f397ee0d9c30f9030814b01d41168dd3045e385c1198c6d044a2da417f81db21f6028c6da849b01ea04b47d38533080e071410c8299014a354c079813c838b15bc1b3861522b60e1468d40f59b6a385c6368d1901ea041c18e8d8911be071203acb6900ea199c350820902733cb4848869680eb2da409c80751f4e101c71e41398272418411442099c7a01d60ed8db51296261403a82eb04110f861f08c6e8b6717b48c4422996e634620d1c63f045103d66a98c6d05fe387c68c81a301ea42ba0cac02b003208520c9c1950326354c0838d888b57175c30845a9a23a00c22d1cfa721e1166e8b6915c8aaf3ab42ab44359a5210d22ccc52f1ec9164e09490608b2308547c68c008b1b456c232458786c203f21c0cc910702098c684457f8ab20782283cfa7127d0b6616c850687e700e41f940a5897208640528ee519b23e4403d8f72893b02d4212849d141d04661ed81188453190c3238ae68433041c10c822888173f041f584dc82330fe432f8ed102321d9c29b878d08161a5a2bdc2d71d9d013e0278f46895f12bc32f90c88aef100c3af84628ac316b46b8455d9baa375c208881e89431a9c2508a290c4d08a629582288ab7456c2ad8a0313d5156e8ad80c70fca283a2abc1f90d7d152e16b83871d9d14568a28ff287530ea4018450784162d62106c2f31f96095410685da845312e411444ef80a608520f0c667070e0782269c4252289132e16c8a94886b3cec507440b8be617121eec2d708150e86312846086af14cc6494175871e456a0a2c14505b61b8c0ba43238d42180c8588d0f0d2e06e48ad42f980560b64111832285630adc6384277842a07b47db425d838e177412b803084930be460541558d520d94277408980720222099c3d10b6d047e1b0825304ee027404d82fd010e220c64581b1211a055c078c4250bbd02ee1b08253017609dc17e8087013a220c64582f7023d022621a8133003e03c404486a106c2094c0118fdb07160e2421282d4811303c4099801f086a055412483a10c9614cc12e83610ef6290c33787ad1cfe02241b4835705621af415080bb03fe2aec49689390d1624ca158c0f102aa09241d08435026609741b0877b06ae007c325853301120da41ee82b114c90f763e0853d12810d5e21a8133003e192c299808906d2290c33787af0e4e094c17e836107ba1af415080bb18e207fc0278abb05d2220c5458a810222142c8258a768113094c17e83611d9a3b3c1ab861b01110f7600f8a6105633fb455d425d8e8a19bc3d687b91cfe249c39d825d0562007c50e84cb1429097612e8a1e87430924099815501e2007c21a836104a61dec17e8a430cde1eb43dc8e7f0e760e841ee8939157625340ff837f84ee0dfc04e888287bb04cc521866f0f5a39fc1b0825b07ba134c3d68e7f0a0e25bc643892a8a0f1eb473f87af0eea04cc00f85070a7a12c45e0864508bd141e49688111026263443986bb0bfa39ea269c66f0f5e24bc4c4899712e22aec2d084b10b6a134a1eec01f1282250c29e80cd07ba1f021d0c133124e1cec48a825d0563244c643891a84bb096c52288371076285c52788730d76351471c85fd0bf6152c7a642498266055407884350aaa007a0e6c8730efe1aea0aac4350266007c07885310d4e0d8412990311c0618ec2fc40f1886a04cc00f81cd049217b415c80f102aa19ba078c133003e10d447b82b90f5e1dd43d68133086a007c12e82b1120a23e448580f112061684591850719ad0ae6350860321d236fc7d0838905a9097685a86030fe6190c31e8d251a1d09260e684350266007c35086030946189c1178249038e101c8a0819b007d073612e81cd0bda19bc47b87ad086a23e443d8abb059204442d982b886631b4c703425d84ba073433787af0ec617b4198890111fa33ac4824331886a04cc00f852d08560cc476c846100a20fb42d684c509d50cc6099801f086a10ac30f86150a2a1fcc2ef864306963ed20e6c6510cae073215cc6b9095a3f02146c22f007d04ce01c813282ab195432b815482870d741bb8b7b0d563a1431a87eb051a1a62099c5e50572192c0a184350a6604ca15cc14307420ae419889ad06ee25dc2678fc91ec1155629680b90a410ae621a90b30576094c63882fd057202748028605093e1e82277c52d08563bb431c86370a3e40343f981b30c0e3f2c8ad8ffa8743050c1d0892288970ddc01143a1886a0cc4859844b0e8a28ec33787af0ec614845258ceb144d0b1685983650a62410431d863709dd0ac650389c113f231044ff414382862434198836304b9050e486843521860cc40a1825d8bda24420e6c5ed1391050e25182b1028607341d0825c856327a425185310c06050c1d7855d058a0ac2198c5e500720cc449a84350aaa155c4cc82bb0d52208c49183651df21eb473f87af0ec61c9c55d8ef103fe0a1c4ac84ed1906263c4bb8f610fb23f242b089828aaf155421a84a30f4217cc0c2853710c1)))) (q (q (ReplayFast.packedGroup 6 0x762002c4e3080a00145e98bc9178a2f2c06b8bc6800b101402d806117da2fd45c48be117de103c0b0800480c301845fd8b8f181a30245f3819702c202142398e8280c303640388061170a0fec5ed4071971a301c6018bf917ca058423b8085032e3a0a030c0d900c230441fd8b9680c3018406b847717d211b45f1405b977e2ecc5d48bb501ae2eaa01bc6390c961934806818d215a00f479f834f0a5a022c281843d141e117405980c901c2037c04c86271f5601e42e5825700620ed401b8071019e016c0698bad176e2ec45dc8bb508220a040428467074d033e5c98b8917162e445c7808508ce018423440718d8a1b2c39e8723083e2fc43758bfc806f2e9c5c18bcd179e2f2c01b80710d92107a03cc64b04b200bc1f6403d8a5a0d841d080cf22f200f478f877b056e01e413c8273013609342c1915b0c4d01e6067852d06c200f43408f1f0ef614848bc83a103fe01e4126826d071d01e615b863b06c21dec29b82752156026c1b48ea70c4e1244251849f228a35748468130807b00e41b080790cea033c29686a10d4e02e41809179074200f42aa83611f1209cc354809b0d4e1a844eb88e70a6e05f4354801f0d4205fc4a5836b126d05fe00f873082fb007c398801f03fe23943e28727189e2492098c01f1352069c39888e51d561f145288c1d151103160e88d18807b0adc1d080cf0a5a3ff43d980c500f21a8435380b90cea0c0404e837d06c245e4354809b03ba09cc11d8039007a0e4483d905f07c604c411c822d02ee05f201ec52d06c21aa435086a7017219d40678301013a0df41d0807904e61ecc01c809b04763ff40c6917903ba34c411c83e3026205fc01e4079819e14b435086a7017219d4180809d06fa06341d0836122f21aa404d81dd0aaa093c126834f06a209a413685830062456c0638add1ffa12241f183c100721e3c33583a90462090c19b831900f2336c44e8f630bea01621d4c03d007e08cc0bf437d86c24034323911b20dd033e1d083610a5a147421180cf07520df434043a986c218ec15b8dcf21ea0d64842809b094e13321bec2b7019e109c0468d3105bf0d8413c917f013a093c01840cf88560e841e5842708461474046852d06c200ac00c82df07d2373c1ac90851f12093404d82790b1a033c33a86a90d421a9c1be83a90eb1033e00c80ce875319a40c843a18a5a12ac24d852d0f4a12ac28f8639098a0c0404e83a8860314b41b091790eda0e84180915a899b0d8413a827908ca093c789449b8a4200e4001449983863c142c24497870e0b5c3a14175871a1a84313817521d5050624b8667071a05043f1832309a2248a0a0c141092f22fc04488bc8283185c15086a1099a43ac45f88b506d20502246c36906d615ec45941538ca6054c2e34443984e110a067c0cf037510b6595848d0f0e2cac5b48aad085a27c4433854b04a615ec59683691df21b043dc85f30e76177c1cb8b27054217ac6388af50136134a246c089164d122e24686951f0511b604284698dd611b438e440d8a9e15ba1e9c40d08d20f4c27286f10e923f3207bc0f7092e3e72238c01905be410c04f4447805a372a0b8c04902e20ff2221ce9509ed102624680c6820b04b4094810509b10ff601c81288757015c12343a7832e1b5a048c6c71e9602421c7d15b0ed90e063a6846e86e30dc41d54367807228da197c15d065d0ce63a58c24851b08fc1464325874e2cbc2ef432185ae3df2180c24d04e90bc60c68408853717cc77d42198a6e11c473441d1a1b602245b941a78cc2196454d4167807201be430859d0672028c10c836706020e040378c911a4234ac223894e80df01bc2ce86a710c20ce4051823b1c4604b4098830f05e2059c02981d312420744015802522fa061c7e5829b0642007a037c61707020d9c18088610672028c24584870c0a08b443080a3047601bc6908d2b184a1264693406f8b3a1a9c2ca8861014608ec2948e23025a0bc40b381a702b20c945678e351bd6391c0378c6c870321843538e2307cd0d9e35388611c460f9c4308339014608ec11c88428603201443086a71c46253c2ce85e712a20c040e5895886732184194c96b0bd6268a18ec47f225d023e2f588b680e717b44524063811e0e0403140118112130a002c4770b8201cc0058011000a1d6c1fe431b9b86310c2088dc485f300c46ce8d5882371db408d857484e309c47e042ed85920dac39442eb86d215ea138c4bd0c863ffc1f2825c84530d84129810e844b220c1ad421981be1fc2035c27f00d50826309868081ab035459f8b4e838b09c48b441a383da00e410a4193a086191437e4139867e41c2083c4032002355c22e40fb8f5e1eb43ba8e7f08bd03d633486670af103ce3c0900a81d32c54535836b1549035659f833881a323b4462836b1191032e6de8dc3081e310a052c01905d901d60598fd6807b02946f580cb007a199c17c880318da37ac02f838d0d4204e471e830308221c1472382a104fe035430a82450d2e39347c68f9308ee170412d8db5103a064c79b403d80ea02945fb81a316d200f2065c2ff0f7a090411d8cc31c2e374c13f86ee807b37ac02f81db21f636d424d803d1f4e101c71e80cb0f7a03a4120823b1986391c0688e171bc201fc23480fa81973e9c203812d03b636d48c480cb088630f429583031145032e7d38407025a) (q (ReplayFast.packedGroup 6 0x3cc20dac1b51141009601280a5807204b426b839a804b00ac012802d1dee02920f6c1ad0811079e0f781ed03ce3b2a104c3ed00a209e20fac02b00323b7c3ff41f39f7a1a7a0c3c1871d15077e2f58afc836708fc15340af8cce0d8407e8387015e1e7c0d982950d3107765b28ea2834f1a8c2af81df075d066e73180c70d320a3c3134197863615cc28b418b91260fd447d4187805600948a180a482ff00e41a0417d8bca226a082c10509c101e603c873e82e319542a641658a6212720aad0b302a9058e2d783dc82c342641794157866e132a093c29d024d05062af81f28097130402541318cce0ad208dc6a7033503ae2408a2881af19dc64940cf94a202b40378a4c819345142bd40ad949e29440568089149902b60648a5114ba1eb473f87b50f1a294c05680cf124617d42b386870bce1b0410b8a2b06d2000c01986691479033e0648a5114ba1ee439d87ad1cfe294c32c8a1f015a096c41b883b019e1b04785902d072e17ec2fe865c819f0bac05640c994a2287c41e8a4d01123c34333838d0f721cec82b8d690183343c58b8322815b26cc2f68a4c812b07fc051408f909e025401c85290aa6401c0b890c10d4615a43aa863f0a3e3ecc14c85951fee05cc22683890d3a023c0ab880f07fe0c3c122409582c6025406080ac812b00e475c85530a52025483f40c1807216fc75c801f2182154c294860922160d046609173068a2dcc05ccbaf041102b601c8eb90aa614a41b680958c7e409a047c0eb0aa61a8c294836d0d3a18fc148851f090e43042a987cb030e0c247d9408b887a10da03cc0030749019e01c806680e71a948824067917e22f46b4807300ce23040a0808e80cf01bc45a848d0f8235e40338537037a22e429e88bb13d2023a033c06f116a123403387c10be614dc70a808e80df2da40444067917e22d424686c080c335748a2801e80b726ac4c8841912d5013e13388f4807b0b24257403385ae0bd2014c58900dd000e01e80050cf200e40148033009e006c16b8817006e14740014037800a14b401b861f08b900a601b803d000a1a9c29686a1017219e421580291c0e45e425f83f6809f001401e86a9083500ce01c8037007a0014019846a806f14b400286a70d4202e401b83e309720cc401c8ea107ca00cc01e86a90c3e283c66c841b06ae0e6a01bc0050d4e14b435080b90cf200dc0338257009e01448378d2507d2184c0e34037800a00f435486a70a5a1a8405c867900b645e4030803700a201e4230403780b614b400286a70d4202e401e8679006e1aa433a861f141e0fb405a802f098a0f0c241840d1426382c00f4079a2b6239c20d40618a5a001402d803d00c2187c5078b6b07d90186028861f08c1016e01c803d000a19e435484270066000c00d8e3b00b6205a027c52d000a1a9c35080b90cf210ac033917908c209548ad4037805633d2019c0050d4e1a8435486790cea00f4001852d017210ac21184271c7600cc25f85650856109c71d888319de19a41f740338eb2220c1aa40298a5a001435386a1017219e421580671c2a45e412b8619015a3f2a002c0050a5a00cc01e80290856019c0d185491832013a014c03d006e018401e8029000a14b40198549046a08b40278fd5097230645608525201a068c1a280790c2a0a7c8ad407981161a448a0404f809e06ec22e4061800a00f429680330a92000c75091730a3e18e431f8681068a1a6c045804f8376013c2314005800a019c03040298a5a00a2033c52d085633cc0b290c521a617842ef82f10316190c3038fcb22b6147c04c811a8053005c406802880c300f400280610a5a019c1ae8c83190a0b048bc90c70c7640a480d83730ab5019e002806100f2007c03340798a5a00cc16b8079012a15a41c3838d0cce02ac84d8b871db6456c887851b031a398c230845d07c60264018859303ea3e3a04ac03d0a5a022c251849f094e188c30a80b9228a2e1c0c58aed22b5022e2308071141d01e616b803d0a5a18e433e8e110a4a147c1a988e70916456c67f862680e303847044067807a284a030c0050a5a00cc01e808d0846109c001851d00ce321403c8061003601c4112407980060234320835b00e306e4157848b0c4e129c8a2841a80c314b400280330006147403080678cfa18ec1ac4061879a14b40198003079600f4642864900b70b5c20d4005807a001401bc42b13ed00ce3269106801719f432440058a5a0014340834706860d2c80684b9098a002c3b684630946127c1f6801b0c2a00ca005c52d007a0014340834b0a463e6480684c51f86131c25c8343068e0d7c6428f3f215a002c04f8a0f00360144251849f0c0200cc2c181b7059e05dc674889480674034321863f0a5a148c3f986990e8e03047cd400b800a14b4340834b201a12e431f8347094e443a002c08b0a5a140c21e86390cfa18ec31a85250a3e00143b684630946127c253915b00ce3e2c2c1827b14da37a42718e8f00662f5c5fa8bf117c22fbc0f28381001500ce0198be917362f9c5ea846f19fa0252019c033006e3ccc5cf403783ca00dc388871f00163d045d240378ea63d2c2378095174100ce5ef8bdb17b211dc69d40058c7240341a7818d0a5a147c29286350c7619f4325864d011600f479f90ad006e128c24f84a71e8e456c67280671f16160c00e803314da37a400281dd1f8a) (ReplayFast.packedGroup 6 0x1482061c0c30bda1fda061c77501020214435885d202a000c43b40b98bd62062050c0a10bca2082050c8870172209c06187930f620282061c0b9103a021404187e1111502e640e80a50f5e1e4441380930726007c0428083110e16941c391530ba1029604b882681433be444540979e1a2072049c801103201bc41340878bda255a007c5391cea12d432f83f9001d01d601c883280e7366c6bb85c11b2101a62e08ca280b701f406382ff0102020c64f8d7b20220374070831306222dba02bc88b0bd6217a028c1c120c5011e1298b3d03261c6c2ef402f99ae39d40c08417032500a677c87b70f0614fc44787ad1dc613e43e0828b09ce05c46c5802387e21ada00ec159005200bc1ae8d0706ea3c6c5b482c10d5207647588edd0046037c7ea801d1f763a2c113814f00ae449200ec5a318761014219839d087e0072017c35d1a0e0dd47908f1a80530d74683837506e63c6c01485511aa900a60ac8b6906ba3c6c16086a91ef6189c09681d1005202e2011c12d0189001e8238045000e008c791802f008e13fc3008eb503b605cc1ce8050805f001c0118eb5008a30bc78181db02e60ca4044884312ad008e011802f06c20adc72e40238046001c61e83c3187e135c02283610c960ca400f85810d01008e6da8007005e006402284b7185e008c61d809700b60ca461d8125023a30bc0888019008a007c04480a3123e07fc17487251cfe01a421f8cd500ea08a2034c0e9161a2c2458a8e1b14d5016e74a830302d213fc27e81d719a21904821405192ae17ac00e4047877a30f200ec95701122b42003c019008a414c8308047000e13fc034805a800f414c7459061096e0114017904d008e001c0c7801906c20074028806985ee0ef474a83eb00ae028c59e812a803b414c74584b7008a00bc8269061008e001c0a7818f1f763c9400c8069077a0fac7c4801c80d30d84028c05109ed001e0618cd521da016c0a48ddd004606a40bf8ce71b6636dc6548d6b000e36c202dc57309fd011e826802f008a0d8402381b7035a016c0bc80231b69016e0bf823d02ed014632083ee808f418400c904d008a3d5c8298e8b031e12dc26d844f06c2011c1f5805701461f4432283ee808f0f0c2ed801f2012268a017c047003201141b080510222013488491010d0602c46ad805b00d23e040398c2f004612cc4ab8fb901120d4c017826d1d6501ce61e8f73077a0e7444a406980a2016c3418047008a01a461e912307860ef41ce89570dfa02240f54069808a014408e80192202356c05a80b1009a021c1b084b70c9630bc61d80930aea01cc27b8557088600c41e480690dfa007a034c40507921bf4095405b803201148808d5b01620d840bf816b00b630bc61d80930aea3db41aa405ba20230f489184d70786068432080b5003201141b086fd1eee007c3e84051810e00640228361096e4134034817f20c2414c02d81871f7601440588d5b0aea00c40c783bd09ee01ce320835480d341340238019008a01a438c905280d3011c0ed8069004601cc04bc9570112256a039c4b3078e038c7df406983b6011c0438e8b1f763394028900b224600c40588d5b07860ef40a782a3112a16f442480d10dfa05f488f402f912a2a745798ae914d20bb45124023836a02248c4401980320d8401186a50895008e1b0864b0142192c33284b70032048475680230a560e8c4468d9880470064129804506c212dc011867709b613642148c3d0c8a0efc37e402384a619941b083b30046029c1c586b50426110c0c94019808a006400f83610d4a3f5405183770fdd00664148018803b0d8400e87570861006600c802f228604aa017c4b7003600bc16e840b0bd214ac103405b81e6414a00cc05b002e0d8400c86a50cca33142b1856d0ad6084464780c7012e1f4a02dc3610032199401c80450c96016c1598073198a0ddc28c839f0ac601a464485a3077a298a034c665031e00b40fa405b80321994034404f8576166c36f40198daa19940228361096e05fc0ed805b1bba006409186a1014a17dc0808439009e0a8c11d80e682470d8432580a080330064052c3610d4217dc7c3405b8c9612dc1d186d5008a19941b0805b014314cc412405b836a076c0bf843900b636c2027c17f03b6007c02781b51b6101c60f3803080970d8401c877a808b01c402582d703de19a425b864b01421be40c882d1079230bc052803919da08ec0ed825b045a08d46f5918b078e36b461c8ce71b4e01145aa40a58472012a050c03500e2012c16b81ef0cd212dc32586f905a233b41b084b709be19dc19982b306e101c616b90130fbe122432590fd0809012e05280a100e2052c16b866906c212dc3259053024642ec35f804b03f23bda052cfdd00e102861ab807186c20b5c05282fb03de192c15b827304f236340388cb708b2063c2c340718cd212dc32586f903f216c400e83c1127e137c050867701c601c2052c0a505ae1be46b882d7014a19a4325804a814b02940a642258aba207c2098500829b07bc61d814d044a14cc7fc414d829a0ff2112c0a30255039e3de80e700f507be16b81ef0df216b42d780390cd20d843259053044a053412a90bb0062014443a42558ef60eda112c5610df107be33480390df216bc2d681ef056e0d8425b864b217e3bdc85f8fa70dfe451c09441ef896e05343958669088e))) (q (q (ReplayFast.packedGroup 6 0x1994056863d0c06176c20186671e1e39dc0628b811352010c40182a907ce0fe46f68ed11cb216ec3b08b2314de00f2062c665001e02b45a685eb160e14c435186030946046c3138803020e09041ce403d952200f45a640ad801e18d405680c506c2399a062c667012a284a056c6670256025605c801e8087010c5998095004e2ce204ac0431352003c0478b250cce29d43328b1f007228e459985a104361c9410140438072199c32780430ce21ebc39380ad14e2025451b40ad8cce0222021c00f0cce02e4044801f007228dc53885310142193c31e8abb004e05944f982650e6e128c78781bd043e0ebc1618f8a801f199c332864f001e02e400f8089015a10b433887af0f5a1edc39387751dc61e0c06e8a7116363bc4426804301be031459084e919c203dc7b440df801e02b432786710f5e1c9c33380dd011229c404ac0951099037600780ad0cce02241b340ad8cce003c04480ad01a700e448f40ad801e199c04480ad0c9e19c43d7872701a3028c3e689308187180c2ed84170a1e14240cf8182815b199c00780890172007c01c86650c9e18f406184b10ce21ebc3d687b90eea1cb439d86030bb6105c2878509033e14dc7cb836901a202b45b18a8710f22d1455e8abb060e422c2a28397043a0364132807e81a339d45208a790ed60b2407c81f68187199c05c801f018a262a007c00f0186031431a82ab06c2284a061c0c31352199431e812b0c06176c20183e710060aa415640c38cca408c583400f8cca26144cd89a9001e034433380c30a4d03462d085a516e9030e06182c90cca2e044d486330ed2200c3b88b250fb22d72007c0d10cca2e0406189a90cce193c31e86031e1e200c2ed8e77082e100c06e83f9001e37dc7328a8901a62d9a06eca7f169a0b247f2400f87f2003c7758df716ba2a14069c5bb07b60b2486440d1818626a43338665085a2c7c53a8b2516660b242d087711005031631e863f0fe61a4481e40c38072296401c89b7007229646b480278c7a180c8124017804e005c10a40bf8376082205cc10b0472028c0a181d506c627da054c11710f5029614b87a70b55028655780a101122ad2050c79d156a2c4433985eb0f5a2a7c73f80a1085a2ac41ec857b00062adc1b4868b155502865588aaf0b422c4455a8039143602841d682c914be19cc1b087af0f1217ac2db85e5153e0f445598e851d32094c31b809b069a0582050caaf03fe2c4412d85e5041e2aca04fc6a10c3a03bc34c869703720a3c18e880d0ae102061b783b10101025e3258ead075613bc26e4001800211a2049c0011d05024600086b2810b000487340138002004a041c0010dc102060008f5e80ff000479b407d80021ea203ac5b3031501ce1f28e7880d317944c7405b9612179c5ad40578122034a026c25305e2410a017c4a901360772006c38d0afe08c409840098a8217ec0c24001904e00043d780968003029400080390ff50006000802f001217b42f5882a801320bc2f7885c800300bc1708075014201fc041800100120f9413b81a3224608e465a400980ea1c9c00081ff05d204441728631005e4174004400180ea14cc050802f0e4e00041f28453001a10ac004c77501020214004400d8a661c9c1f284530eea020404282bf009a4174004c0b90bda143c416400180ea0cac03e872700ea015c01787b50f1a02fc000853300fa028402d82570889000603e80a100ae016c12b80311cf20b2400480a901020214088810101fe0ba47da80691eb23d1c04f8f3f1e4e1cbc05a80011ade34d46198d8302be04f2000c0ff0202192c050800d000202042eb85d908a2040c068866901ea100c40e809300e603140618d971a72364c61b84e50ded0316315862f018a1722049c09301020c5c18f8d6b1b0e0e546bf40c5801202040398d2f1ae630b46ba8d6702be0f4a061c5c1186235b4699879b1b0101a603e80a104ae00c40808ef70c96024c1c9808100fe291c65085d70bb205fc653810318ea207418b840300d2327202dc2c90c5e01f406280dd00b6327c08080c300610376050807d010202140418d7d0bc204047a7405b814201f421280d1018600c4080809f0e5e0d6c059805a81a3037441340c58c5e14cc03e80c501a2114406187aa81bb022442240d1810a020c6e682e31a19031603f808319620b8c64840c3904e028403e802b03fa16bc12e8217103a17cc0a940bf80ea1eb473f80a100fa02fc32184bd1cf2097412b85f302c602840498827011221144398f0f111502fe03a872705ce04447e040578c8e0b1c1738111127e416c441402f812601d43dc873b0e4e028403e8253005e0bf41bf80a106c23f5403e85210a66024c41382530726021404181ff05d20b9408882c720863b3c0d8836907320e5c1508c710d8620c426f84510bbe38146a580470be61a3c19b815b0d821fd2017c0a10e4e01d441383610f5a39fc03e802f0bee028c0ff8c1905ca0b1c8218ecf031a0da40a891390d1a17cc3448056805f209c04a80a10e4e01d404988270726001c1b0877505ca18c405c85eb10ae21640178f7b10b502e604080850a1e21da03ac0a100fa02e406180c510aa148443580c50172030c3dc873b10c601d43ba87270102021406881ff017e0b92062c0b901861dd40408085202a2024062881281a30284413809309760222062c0a100fa) (ReplayFast.packedGroup 6 0x15c4b7890516e20d84129857b208622641a68325021a40ea02bc5ed13150156016800d132600ac33987ad1cfe262c2f6897d120a0bac3874053805a00344c9802b0ce61eb473f898b0bda2414022857b20ca25f2021c069131500f601c891a807700bc88b40379c6e31bc2078e3e805b2da44c8802b8112262a00cc00d005618f400c86730f5a39fc3d882d7007200b43fc87e9006e010c1b08052805b028c0ff86730f5a39fc3d787750e4e00b428981c5090a117c31884b5136100b61b0857b04a614d41c28383005a043a015c03900560d8400680190ce61eb473f87b105ae00ec01e87e90086014e28587c7019a3b5c2e684411609010e5bb8b19162900f60158361001a15ec1298369056e457405a80a70be61b044b685eb134900ee1b08993006e15ec12983690d8217cc05382b7016a457201bcb0b00b500ae017800d014619cc16b87f90a2607140158649095a03ec242402b8c86025a00cc02f0146001c25b8669048e0eac02984dc801b00bc01c800b0d4200ac1ec838701560b5c76d86671c66182400680a3006e00ec2b8813b18ea00642dc8496807700bc2959031158100de84d838d07b2238c2ac813104560782006c02f0cce0f641c380ab1c66426c76d8e630c120e3416b86a100063f548ad843b19c6026480783e3006e15c4471800c806f00bc84d82d7027631d424b81fb006100ae019801f0056028c08f808900062a0c00585330c06211c35082b914f22a3400783f9096a0ee43728a870a6e05942518f150d3a144409b402b805e007c30180330112211c350800b007200ac29990310036163c7c685910572450474c863f093e406404f8322805700cc044801f001629ac19d80190075009e2d7802b04ae0b7401385050b15006e2d7802b00360972019c2ff0112251417f80890072247c019800b006e0bfc00f887b022242d43018270807736e4301808f1ef609bc13584a1014d00de051803903fe0bfc04487d680670bfc04489a505fe007c2e5865706d600cc33786c10f8240b43d687b908f20664396873b072e0a0c06c85ff0f2a1de4041808500be0c12019c2ff006e00cc4bd8d44806700e41b582ff0112195c36087c1205a17f42fd8537037a066406c89e9014607fc55d8a2d107e00ca01bc08906d6195c00f866f0f821ebc3d687271cfe265429e898b039a0344069402f805e090c5fb402f972a00f4017864b006e00ec5f98c0507ce3cf41de8fb1087a2e8c02a81bb17862eec0218bdc807700bc5f980370f4600f401b800f0826304c02b84f11786185460b82830076192c32680590726372c036815902ba04bc5dd4059807a00dc00784131826185460b8c0f08e6015c2788bc305062fdc11c8bdd00fa18045e840579e5a00f201bc00f0c9600dc1f38248806f003c1248c0b001e104401e867b0c6a18e4609847f0946112402b840d09fa00dc0d740578c2a129c01e847f0c6a18ec33e8675211a1a6201ec67b0c6a19d43258639007a2e540078c1500ae13dc12483e70892115c21e84a30a3e302c6078ba308ea0eec30a869701aa17b42e186cd0e7a179420e4057807a4004043803d172a015c30a8bf7182e301401d8c1508fa10141e28219005a18d433a86970c96193431c84fb04622fac0498f55025e2ffc5dd868500b1024e0ac816f012606645e84057810e2e5401e867b0c960f9c22b83bd040a10f4863805503762f745d18bbb1e66015c13d8f1117a1021e0178bf28087098c197403d972a304c007802f0cea189c02186350c72104c01e8c04808700bc33a862721222e54836800e807b3eac27b40338bde01fa017c23f17ed003e4ab901712b6003c4ab895b010e00bc2f5803311fa253c4378de30af500ce4ab85eb100623f44ad894f000615ec4a9857c805f200c4ae40118be64502007c08912ad002e008800b005e025433987af0ec6003c01c86a10bca248c4d38b71113e200c675811900d21c544c14011801600bc898400b92e6002c01c802f012a268440d899f123e283400a8b710d420adc44d8175100600442f9813f0e2a2602017c3d9001602244ca802f001e1a843018d0f216a348c15c81c707160c8c8b1915b046a0a32017c08922f6003c05186a10c061a5c8909140804f0b746a04011870e0c84057400b8016430c0138011001e27dc1c686730f721cec05c80c105122512013c00b0022003c04a86d902ca14c4351860309463c540d382c30335002e00880270016022401c84c28017028c0088ca50d46023c007800a804f028c00886a3011e003c0098ca5001715641c3869905ae003c01c81950a92125c0c784c90b72002c07e4013814607fc55d808912610046008909b00220e340078fe7064e32940478f89018e196c01784a9014608b4019869502cd0046351808f001e02546878fe7216a180c34b855f0282325c7b880b32109003e0568027002600f401c800f0cce004201ec039002629640098039145e003e056800f0d4618f429886d90c06128c2ed8f15084a0abc2af83af0a223e5a009c0ad004e00f433386650112260401e8667011224c4021803d001e02b431e86670c9e1994047808910f6044c3b98663157607a473e87af01520b243d6872d06161dd401c8f291316169c00986fb0185031655d82d2807b02b400786a30c7a180c2ed803d0a62128c2128de520d20b5201ec00f011e)) (q (ReplayFast.packedGroup 6 0x3dec0378aa915422a9c55190cb0af5008e05c800c800f0e4c0068007003625b2008c0d90059001e003801b0949001e1c9801b0012005c00380890af60da43e086c10be6094482380110056212c580401185ae307c0268c19014500260448039004a002401185e5003600dc2f5801115f100de005801b03bd0096011800b003617ac01b8025146100de01185e50012009449180118d4e005c1b082d70af60da41c283830d82355400840258ce61ebc0ff803d20cd0026037801b0bd624f400d85eb001625b4328801b004607fc33987af004a17ac2f280170f721cec3db87830e4e2464172906712d2201c4b182cd05960f7c1ea857b09320da44b386bd0d820e640048283037e0242012c01b0bd6257a011c0a3003719cc3d78763001e015c00d8003005633ac898401b802e022460f83610ce61ebc00d802507a2419c0ff803707c63f5416f82730bca14cc0228057001e10f4042805300d2000c015802300b612f433987b90e760da41a783990dba462a02dc533049a093c1f282d7183e1d1c080844480472b140118ab8804b14cc00b805701120094299801706c2022460f8057003619cc3d7805b03fe2224088893f20ba067450c84bd013a01c202dc01706c2022460f827904e602741278e791de9009616b8361183e016c04e809b04d23aec0d8805d0d8611740ce80250851016e02d846480bb0b5c47381b122b5012614985330092017419b84d90466105202ec50701ce1ef433f8a1880af022400b82b72066010a025c5331c261eaa021cc1f04a6032402182fd04be1094302849f091d00de15b8016804b2b7482f842300c1006e01c8d690112005c01285210112005c15b801b004a00dc129836111ce0d34638810f013614547e580f0806f0e343338322804b307c00b401b8112005c1b282b3217e0ccc01c86a91a0e00741bd837900ce456c03289eb1f9635a200bc06f002e006c04485ed0096009401b802a804b01d433987b90e761edc3c186f305fe003483189d5004a22c2025c01b1e7100b6141807e804b40d486e8cc70382014406d82811da601740d2853b0101006e006808905ae005c0168669003641346d48c2f004a04a402b8c4501da459201bc0030e7100b600b801b005a000c25c80a3183200e479a8220805b17b439c802b001e10f433985e512062444011c7ad1dc639fc3d787750ede151c011828b1e15006e39c801713c2000c2f6802b0ce61ebc3b190b7217a240200bc04b0126003404489f7002e028c1ab801b0b96022c00185ed001e19cc3d68ee31cfe1ebc3ba89110056026478581850516240c011c4b509ce3c040118e728037430c0b19142802f17b404b8039002e07fc33987af0bd600dc01689af0006006a01bc037007207fc04486730f5e04544448c21003100de04480390a9227dc1ab800f080e005c19b800d000615bc04c823b045a0f8401b8147094e07c41064099805627f429e8d10811f023c23240978096024e2f68900811f3cfc153404b8e7219cc3d78763000600ac675800e8067004c01986730f5a39fc19b82d7208a0da40258f0b0a6e404c0e9820100561ee439d87af0ec606f41cc80a1001e33ac4a2404b80260cdc047803305ae41141b4815703a6080433987b90e761ebc3b181bd073221442cc800f00562b0c67580a08067004c049804b22b20b5c01983610d5a08b404ac2870145012e00981570126012c10882b3014602746c2404b80260d24009804b012600c426081c9039e23ac063840120b207b47c987a08097012c049c08f0026024c29b8707005602544d2853d132902562f68f390a7a2442049c1bd1da63ce44ca408f802619a401c800b008a12dc04b83570145006e297801a810f08e400e402f805e07ca042c02f206d020e0178fa880fb00bc084406d805e0c52034c02f1d09017e017903080b700bc3124059805e3ef202bc02f07810156017868080a700bc4124043983e15ec12980c91d4e09f2019cc1f228a0c82009c089000b00140198930800b00d402180050026022405c80530f5e1c9c86d84cf079d014e77c8260800b014c001800480a702e40448053134a015c015853d1dae0a6c0c240539ef20012009cc83000b028c0ff8089000a031402140058086004c05c808900a600d400289a5132a0cb401583651bf202e404490db134a3be43d787270ec60f3c85e805500550016029808901720cfc4d2865100ae1aa436f85e3037a0da467b853d000a00aa02bc08913290156017852d206d014e01786ab06ca022405c800f09e61a04177853100562694328897319722592021c02f006a022402189b500a617bc51685311909014e4da80cf05821aa405c8a5b14aa3c343d68e7f0bde28b400184ed0055010e16086a9006a02e40448a5b001e0d940298a551e1a1ebc3d687b70ec639fc3c18043019e13b40158df902aa28dc51683d7092a13540de8d0121b5014e01a80b90112296c4918ef90f5a39fc02980cf005e0b041b286a90172296c27685e700563bb45164053801e00d435480b90112296c77c87af0ec6010c01d8284808700bc1b286a91a1600ac04482c509e628b43df8a36807b0f6c007402b805e00ac4c585ed0bd624144b085311f5100b6393878911120b94088862f0266429a00dd143005e3ea4210859f0396006a015c989132200b401e80430056003416b805300aa) (ReplayFast.packedGroup 6 0x4003800a80030064001802106c200440008fd505fa0014021804705620d84013808d013a1144018804b020211c2002c2bd20f9000e0018001800217ac00640038002003c001802b0022179400280150b42006c004801303fe16dc3c5876919d5004e1b08287023e010c05d4011806a004c00b801d003e003c1b282bb0d5200440968055004634841f3845b017e0ef422a87d3046e0ce2011c00f0002006e1ed8008802700041b290b305761aa465e813900ca06ac00986271f96006a009cb69067e00543548cbd027206ac1b28065003e42cc75e8055024e031c8ad847d009e004c1f38e771cae37c42e08e5e803f0d94354801f067e3f54027802184a6006200fc01f2172006200fc035010e005a00dc5e50009006600285e5000300044d140178002228200ac0011351004e00082a8802300045b9400d800225aa005c001121d00260008978800f00042f689a2800b26ac000c0010032028c00780130a66002400b8005066e002c0088007048a188464986231d8a041c0068003028e006c21a83e0800f000400c80a3003e0f941f180110016004c00283370ce61ed43a7800f0a66001c1118357002a3bdc2d4401f800200640518013000a14cc709801f0446450a00fc001000a006405187990022004c19b800f0a6600241228623020e023a008c00500123cfc00080190146004c19b808b000e00448a181e31ba6007c6614011800e206a005c0010032028c0098005066e14cc00b803300220f8c1f2800b1d6a05b40c384db0c7e0be486180b68017000400c80a30a660014019800900220f94872857700260cdc007800b048a188c1ce400b800200640518013000a0cdc2998033001200441f290e50aee0f8c33987b50e9e003c0038223045e005477b8ccd00e600c400582db094e2a5c38183e1003700640518017000e003400180d48023000400c80a30a6600440838013066e0c0c00740118032028c000853300123cfc03b85770035001600b8007000a46240ed8db50002006405180390a0e14cc0088e0f0022005c00281db000e462400782430195004600b800503b6001c8c480190146003c00884490f46090c18d40118486001c00280190146005c8c480010ce61edc3c185330022118424885851329004600c80a300020f9400b81db001e00247a38021016a065a002c0190146000400985330012005c251800500520f940088461141e439405880248023000400c80a3002600e428390c300520f946ce80170d4e008c08d80eb001e001c00286730f5a3b8c0049123001a000c03c802b02c6175c2e980111bb201cc03e806d06b604040c482af0486018c48440298032028c01c80010a0e004c0028023023618a425186a705fe003c2998009002e11947f58f3f0366089400680790462010405285cb0e8209fc03581e50e221c4c7a487210496165c06d82650549008e00080190146004c00284a3001e14cc00480231fd6100c04740238046000400c80a307ca004c00284a30a66002400b807b01620394012c9e9001a000c21a4023800200640518013000a00e42838407005e003a00cc019002600e4000842f00121524203823b0472003c1ce8303094611ea00cc013046a003c33987b70f061eb473f8017000e002400089451212265450685ef12ca003400189a5005600a402884ed1302035c44d4009804a0d840008013188e0b5c00480a30422082c00b808300be00640268022804b005c0008009002614bc29580188047002400380170002004c33987b70f06003c01c86a700323a843f48537111e2592004c001002601140048023004a003c299802d0476041c017c4a3073900b611c8008804b001c00b918903b608e46da40238002004c004820b183e450a00fc2410179002600085330012017a00dc0010656003c00985330072384c77a84e1020a18fc25e833705f205a418140159c2621c4850833d11090026000800907ca19e404a909f002601142998107002a01ec19b914304460164309803e802b00042998013008a041c0078015066e01641ce4015800214cc0098045020e003c00b800700b23dec8c481db0635004647788e11b1623ca005c337002e091411181450061002633c909f0026002416c80011dea444c73c4009800214cc33c8013008a041c007803918761384024802e800b0fcc000c001000e226c00d8b71000e25ca000c0170002008c003800b002620544a282eb002100060028001000e2684004800b8016001c4d24009803e008c01280090d4e00ec00a40258ce6008c00a800306c20b5c012400580260cd401140018046002c0038b3510d2001401b8aaf00021a9c01680118ca2008c12d86c10f8240b435e847903320042016c3690af600ec28640018046001c0028037056e2abc19b800b166a21a4007842d092600040168369064100b6328802304b61b043e0902d0d7a150c0e1802c806f001c002833700460acc1b29181085a00040198d008003001c007800b166a124c33987b70f0621a458d870920a2000470b4023800e008c4b940259de600aa011c023000e002c4d28ef9004a044400780130f5a3b8c19b8007121200dc11d82411e7e378201bc337000e05ec7108135130213d41864025800e00e486d8023899e006e01c8007123d005e5b4801280132654003c5eb0012006c00b800700460d8404480450bca))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25469 : (runProg 6 (evenMask 217) (s25469,get4 s25469 0) p25469).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1.H1 := by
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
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
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4077 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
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
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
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
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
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
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h14 h28 h30 h44 h46 h54 h64 h78 h84 h93 h108 h116 h120
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u120 (R u116 (R u84 Z2699 84) 116) 120)
  have u114 := (R u120 (R u116 (R u84 Z2705 84) 116) 120)
  have u124 := (R u120 (R u116 (R u84 Z2710 84) 116) 120)
  have u100 := (R u120 (R u116 (R u84 Z2711 84) 116) 120)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s25469 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4071 u14 14) u78 78),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z873,(R Z5286 u114 114),Z873,Z873⟩,⟨Z1802,Z6602,Z1802,Z1802⟩,⟨(R Z2850 u56 56),(R (R Z7629 u44 44) u108 108),(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4666 u124 124),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1137 7),Z5481,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2013 71),(R (R Z6880 u44 44) u108 108),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩,⟨⟨(R u65 Z418 65),(R (R Z4927 u14 14) u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1355,Z5718,Z1355,Z1355⟩,⟨Z2241,Z7100,Z2241,Z2241⟩,Z3471⟩,⟨⟨Z599,(R (R (R Z5023 u14 14) u78 78) u114 114),Z599,Z599⟩,⟨Z1589,Z5962,Z1589,Z1589⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z7346,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4107 u14 14) u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z940 u20 20),(R Z5355 u100 100),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1898,Z6725,Z1898,Z1898⟩,⟨(R u120 (R u116 Z2922 116) 120),Z7713,(R u120 (R u116 Z2922 116) 120),(R u120 (R u116 Z2922 116) 120)⟩⟩,⟨⟨(R Z295 u78 78),(R (R (R Z4749 u14 14) u78 78) u124 124),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1182,Z5599,Z1182,Z1182⟩,⟨(R u120 Z2064 120),(R Z6922 u28 28),(R u120 Z2064 120),(R u120 Z2064 120)⟩,(R u126 (R u120 Z3292 120) 126)⟩,⟨⟨Z480,(R (R (R Z4947 u14 14) u78 78) u115 115),Z480,Z480⟩,⟨Z1388,(R Z5762 u114 114),Z1388,Z1388⟩,⟨(R Z2344 u125 125),(R (R Z7148 u44 44) u108 108),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3547⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5043 u14 14) u78 78) u114 114),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1640,Z6078,Z1640,Z1640⟩,⟨(R u57 Z2509 57),Z7416,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4294 u115 115),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R Z5384 u114 114),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R u54 Z1927 54),Z6788,(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R u121 Z2957 121),(R Z7753 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z330 71),Z4798,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u120 (R u84 Z1226 84) 120),(R Z5639 u114 114),(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,⟨(R u121 Z2123 121),(R Z6996 u28 28),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3339⟩,⟨⟨Z518,(R (R Z4983 u14 14) u78 78),Z518,Z518⟩,⟨(R Z1443 u124 124),(R Z5794 u124 124),(R Z1443 u124 124),(R Z1443 u124 124)⟩,⟨Z2409,Z7203,Z2409,Z2409⟩,Z3642⟩,⟨⟨Z777,Z5215,Z777,Z777⟩,⟨(R u65 Z1694 65),Z6206,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2632,Z7469,Z2632,Z2632⟩,Z3880⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4554,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1082,Z5436,Z1082,Z1082⟩,⟨(R Z1974 u118 118),Z6832,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u57 Z3033 57),(R (R Z7823 u44 44) u108 108),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4870 u114 114),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1288,(R Z5676 u100 100),Z1288,Z1288⟩,⟨(R Z2188 u108 108),Z7060,(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3390⟩,⟨⟨Z557,(R (R Z5004 u14 14) u78 78),Z557,Z557⟩,⟨(R u126 (R u93 Z1535 93) 126),(R Z5837 u124 124),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨Z2438,(R (R Z7283 u44 44) u108 108),Z2438,Z2438⟩,Z3707⟩,⟨⟨(R Z810 u78 78),(R (R Z5256 u100 100) u124 124),(R Z810 u78 78),(R Z810 u78 78)⟩,⟨Z1735,Z6406,Z1735,Z1735⟩,⟨(R (R Z2770 u118 118) u125 125),(R (R Z7561 u44 44) u108 108),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,Z3986⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4079 u14 14) u78 78),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z888 u20 20),(R Z5296 u124 124),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R (R Z1816 u100 100) u115 115),Z6630,(R (R Z1816 u100 100) u115 115),(R (R Z1816 u100 100) u115 115)⟩,⟨(R u120 Z2859 120),Z7662,(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4686 u114 114) u124 124),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1148 7),(R Z5492 u124 124),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2021 71),Z6888,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4931 u14 14) u78 78) u114 114),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1364 u28 28),(R Z5726 u114 114),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2316 u46 46) u61 61),Z7107,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3491⟩,⟨⟨(R u93 Z637 93),(R (R Z5029 u14 14) u78 78),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R u93 Z1594 93),Z5986,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2484,(R (R (R Z7358 u28 28) u44 44) u108 108),Z2484,Z2484⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4116 u14 14) u78 78) u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z997 84),Z5364,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1903,(R (R Z6760 u44 44) u108 108),Z1903,Z1903⟩,⟨(R u57 Z2940 57),(R (R Z7727 u44 44) u108 108),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z308 7),Z4774,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R (R Z1207 u20 20) u56 56),Z5607,(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R u120 Z2076 120),(R Z6936 u28 28),(R u120 Z2076 120),(R u120 Z2076 120)⟩,(R u126 (R u120 Z3305 120) 126)⟩,⟨⟨(R Z487 u78 78),(R (R Z4955 u14 14) u78 78),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1392,Z5770,Z1392,Z1392⟩,⟨(R u126 Z2377 126),Z7162,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3566⟩,⟨⟨(R u71 Z736 71),(R (R (R (R Z5049 u14 14) u78 78) u115 115) u124 124),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1653,Z6114,Z1653,Z1653⟩,⟨(R u57 Z2524 57),Z7437,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3840⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4350 u115 115),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1046,(R Z5392 u115 115),Z1046,Z1046⟩,⟨Z1951,Z6798,Z1951,Z1951⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7760 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z334,Z4831,Z334,Z334⟩,⟨(R u57 Z1239 57),(R Z5655 u100 100),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2131,(R (R Z7012 u44 44) u108 108),Z2131,Z2131⟩,Z3353⟩,⟨⟨Z526,(R (R Z4987 u14 14) u78 78),Z526,Z526⟩,⟨(R u93 Z1479 93),(R Z5800 u124 124),(R u93 Z1479 93),(R u93 Z1479 93)⟩,⟨Z2415,Z7227,Z2415,Z2415⟩,Z3651⟩,⟨⟨Z790,Z5221,Z790,Z790⟩,⟨(R u65 Z1701 65),Z6318,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2637 u52 52),(R (R Z7485 u44 44) u108 108),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3885⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4565 u114 114),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1105,(R (R Z5452 u100 100) u124 124),Z1105,Z1105⟩,⟨(R u7 Z1984 7),(R Z6841 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z3060 121),(R (R Z7839 u44 44) u108 108),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4881 u124 124),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5691 u100 100) u124 124),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R Z2212 u44 44),Z7075,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3424⟩,⟨⟨Z574,(R (R Z5008 u14 14) u78 78),Z574,Z574⟩,⟨Z1553,(R Z5842 u114 114),Z1553,Z1553⟩,⟨Z2443,Z7295,Z2443,Z2443⟩,Z3713⟩,⟨⟨(R u1 Z821 1),(R Z5262 u114 114),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R Z1760 u100 100),Z6426,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u62 (R u54 Z2781 54) 62),(R Z7592 u28 28),(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩,Z4014⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4089 u14 14) u78 78),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z902 84),(R Z5302 u114 114),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1825,Z6670,Z1825,Z1825⟩,⟨(R Z2877 u115 115),(R (R Z7682 u44 44) u108 108),(R Z2877 u115 115),(R Z2877 u115 115)⟩⟩,⟨⟨(R Z268 u14 14),(R Z4730 u124 124),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u71 Z1165 71),(R (R Z5497 u114 114) u124 124),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2030,(R (R Z6897 u44 44) u108 108),Z2030,Z2030⟩,Z3254⟩,⟨⟨Z440,(R (R Z4936 u14 14) u78 78),Z440,Z440⟩,⟨Z1372,(R Z5739 u114 114),Z1372,Z1372⟩,⟨(R Z2321 u61 61),Z7121,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3500⟩,⟨⟨Z705,(R (R (R Z5034 u14 14) u78 78) u124 124),Z705,Z705⟩,⟨Z1604,Z6006,Z1604,Z1604⟩,⟨Z2495,Z7380,Z2495,Z2495⟩,Z3803⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4246 u124 124),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u116 (R u84 Z1005 84) 116),Z5372,(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1914,Z6772,Z1914,Z1914⟩,⟨(R u57 Z2947 57),(R Z7742 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z320 71),Z4783,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u120 Z1217 120),(R Z5612 u115 115),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u57 Z2089 57),Z6947,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3319⟩,⟨⟨(R Z491 u78 78),(R (R (R Z4960 u14 14) u78 78) u114 114),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1423,(R Z5775 u114 114),Z1423,Z1423⟩,⟨(R u126 Z2388 126),Z7176,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3610⟩,⟨⟨(R u71 Z745 71),Z5199,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1657,Z6134,Z1657,Z1657⟩,⟨(R (R Z2556 u114 114) u115 115),(R Z7447 u28 28),(R (R Z2556 u114 114) u115 115),(R (R Z2556 u114 114) u115 115)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4468,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1056,(R Z5401 u124 124),Z1056,Z1056⟩,⟨Z1957,Z6810,Z1957,Z1957⟩,⟨(R u57 Z3019 57),(R (R Z7778 u44 44) u108 108),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4843 u100 100) u114 114),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 (R u93 Z1268 93) 121),(R (R Z5661 u100 100) u124 124),(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨(R (R Z2160 u44 44) u58 58),Z7041,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,Z3375⟩,⟨⟨Z541,(R (R (R Z4992 u14 14) u78 78) u100 100),Z541,Z541⟩,⟨(R u93 Z1490 93),(R Z5810 u115 115),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2428,(R Z7252 u28 28),Z2428,Z2428⟩,Z3661⟩,⟨⟨Z802,(R Z5241 u114 114),Z802,Z802⟩,⟨Z1712,(R (R Z6334 u44 44) u108 108),Z1712,Z1712⟩,⟨(R Z2745 u61 61),(R (R Z7518 u44 44) u108 108),(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z3939⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4600 u114 114),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1119,(R Z5467 u114 114),Z1119,Z1119⟩,⟨(R u7 Z1992 7),(R Z6847 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨Z386,(R (R Z4892 u114 114) u124 124),Z386,Z386⟩,⟨Z1328,(R (R Z5703 u100 100) u124 124),Z1328,Z1328⟩,⟨Z2233,Z7083,Z2233,Z2233⟩,Z3430⟩,⟨⟨Z583,(R (R Z5014 u14 14) u78 78),Z583,Z583⟩,⟨(R u93 Z1580 93),Z5849,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2449,Z7320,Z2449,Z2449⟩,Z3722⟩,⟨⟨(R u65 Z847 65),Z5270,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1767,Z6510,Z1767,Z1767⟩,⟨(R (R u54 Z2795 54) u56 56),(R (R Z7608 u44 44) u108 108),(R (R u54 Z2795 54) u56 56),(R (R u54 Z2795 54) u56 56)⟩,(R Z4042 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4099 u14 14) u78 78) u114 114),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z928,Z5326,Z928,Z928⟩,⟨Z1879,Z6716,Z1879,Z1879⟩,⟨(R u120 Z2912 120),Z7705,(R u120 Z2912 120),(R u120 Z2912 120)⟩⟩,⟨⟨Z286,(R (R Z4743 u14 14) u78 78),Z286,Z286⟩,⟨(R u71 Z1172 71),(R Z5504 u124 124),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2053 u56 56),Z6906,(R Z2053 u56 56),(R Z2053 u56 56)⟩,(R Z3259 u125 125)⟩,⟨⟨(R Z462 u14 14),(R (R Z4941 u14 14) u78 78),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1377,Z5749,Z1377,Z1377⟩,⟨Z2332,(R (R (R Z7133 u28 28) u44 44) u108 108),Z2332,Z2332⟩,Z3517⟩,⟨⟨(R u7 Z714 7),(R (R Z5038 u14 14) u78 78),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6034,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2503 u108 108),(R (R Z7392 u44 44) u108 108),(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3821⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4286,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R Z5380 u124 124),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1922,(R Z6783 u28 28),Z1922,Z1922⟩,⟨(R u121 Z2952 121),(R Z7747 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z326 71),Z4791,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1222,Z5621,Z1222,Z1222⟩,⟨(R u121 Z2115 121),Z6985,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3323⟩,⟨⟨Z499,(R (R Z4965 u14 14) u78 78),Z499,Z499⟩,⟨(R u84 Z1431 84),(R Z5784 u124 124),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2402,Z7187,Z2402,Z2402⟩,Z3618⟩,⟨⟨(R u71 Z751 71),Z5211,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u1 Z1666 1),Z6150,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2625,Z7461,Z2625,Z2625⟩,Z3864⟩⟩,⟨⟨⟨Z88,Z4523,Z88,Z88⟩,⟨Z1072,(R (R Z5406 u114 114) u124 124),Z1072,Z1072⟩,⟨Z1965,Z6818,Z1965,Z1965⟩,⟨(R u57 Z3029 57),Z7802,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z342 7),Z4864,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 Z1276 121),(R (R Z5670 u100 100) u124 124),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2183 u108 108),Z7047,(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3384⟩,⟨⟨Z546,(R (R (R Z4998 u14 14) u78 78) u100 100),Z546,Z546⟩,⟨(R (R u93 Z1498 93) u125 125),(R Z5821 u124 124),(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨Z2433,(R (R Z7268 u44 44) u108 108),Z2433,Z2433⟩,Z3670⟩,⟨⟨(R Z806 u78 78),(R Z5248 u100 100),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1724,Z6374,Z1724,Z1724⟩,⟨Z2764,(R (R Z7542 u44 44) u108 108),Z2764,Z2764⟩,(R (R Z3974 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z4649 u114 114),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R Z1128 u118 118),(R Z5475 u114 114),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u7 Z1997 7),(R (R Z6865 u44 44) u108 108),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u126 Z3203 126)⟩,⟨⟨(R u1 Z398 1),(R (R Z4922 u14 14) u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1338,Z5713,Z1338,Z1338⟩,⟨(R Z2237 u108 108),Z7095,(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3445⟩,⟨⟨(R Z595 u108 108),(R (R (R Z5019 u14 14) u78 78) u124 124),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨Z1584,(R (R Z5862 u114 114) u124 124),Z1584,Z1584⟩,⟨Z2453,Z7332,Z2453,Z2453⟩,Z3756⟩,⟨⟨(R u65 Z854 65),Z5278,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1773,Z6570,Z1773,Z1773⟩,⟨Z2840,Z7617,Z2840,Z2840⟩,(R (R Z4058 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4074 u14 14) u78 78) u100 100),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z882,Z5291,Z882,Z882⟩,⟨(R Z1813 u100 100),Z6606,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u120 Z2853 120),(R Z7644 u28 28),(R u120 Z2853 120),(R u120 Z2853 120)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4670,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1139 7),(R Z5482 u114 114),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2016 71),Z6882,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3211⟩,⟨⟨(R u65 Z421 65),(R (R Z4928 u14 14) u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1358,(R Z5719 u114 114),Z1358,Z1358⟩,⟨Z2295,Z7101,Z2295,Z2295⟩,Z3472⟩,⟨⟨(R (R Z620 u14 14) u29 29),(R (R Z5025 u14 14) u78 78),(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨(R u93 Z1590 93),Z5970,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R Z2479 u44 44) u64 64),Z7347,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4108 u14 14) u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z945 84),(R Z5356 u100 100),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1899,(R (R Z6727 u44 44) u108 108),Z1899,Z1899⟩,⟨(R u120 (R u116 Z2923 116) 120),(R (R Z7714 u44 44) u108 108),(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩⟩,⟨⟨Z296,(R (R Z4750 u14 14) u78 78),Z296,Z296⟩,⟨(R Z1203 u20 20),Z5601,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u120 Z2070 120),Z6925,(R u120 Z2070 120),(R u120 Z2070 120)⟩,(R u126 Z3293 126)⟩,⟨⟨Z481,(R (R Z4948 u14 14) u78 78),Z481,Z481⟩,⟨Z1389,Z5764,Z1389,Z1389⟩,⟨(R Z2345 u125 125),Z7151,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3550⟩,⟨⟨(R u7 Z723 7),(R (R (R (R Z5045 u14 14) u78 78) u114 114) u124 124),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1644,(R (R Z6086 u44 44) u108 108),Z1644,Z1644⟩,⟨(R u57 Z2512 57),(R (R Z7419 u44 44) u108 108),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3833⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4306 u124 124),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u116 (R u84 Z1016 84) 116),Z5389,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z1928,(R (R Z6789 u44 44) u108 108),Z1928,Z1928⟩,⟨(R u121 Z2961 121),(R Z7754 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z331 71),Z4800,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u120 (R u84 Z1227 84) 120),(R Z5642 u114 114),(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,⟨(R u121 Z2125 121),(R (R (R Z6997 u28 28) u44 44) u108 108),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3341⟩,⟨⟨Z519,(R (R Z4984 u14 14) u78 78),Z519,Z519⟩,⟨(R u93 Z1475 93),Z5795,(R u93 Z1475 93),(R u93 Z1475 93)⟩,⟨Z2411,Z7204,Z2411,Z2411⟩,Z3644⟩,⟨⟨Z778,(R Z5216 u114 114),Z778,Z778⟩,⟨(R u65 Z1695 65),(R (R Z6218 u44 44) u108 108),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2633,(R (R Z7470 u44 44) u108 108),Z2633,Z2633⟩,Z3881⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4559,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1088,Z5439,Z1088,Z1088⟩,⟨(R Z1975 u118 118),Z6834,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u57 Z3034 57),(R (R Z7827 u44 44) u108 108),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z364 71),Z4875,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1296,(R Z5679 u100 100),Z1296,Z1296⟩,⟨Z2189,Z7069,Z2189,Z2189⟩,Z3413⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R (R Z5005 u14 14) u78 78),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R u126 Z1539 126),(R (R Z5838 u114 114) u115 115),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2439,(R (R Z7287 u44 44) u108 108),Z2439,Z2439⟩,Z3708⟩,⟨⟨Z811,Z5258,Z811,Z811⟩,⟨Z1743,Z6414,Z1743,Z1743⟩,⟨(R Z2771 u125 125),Z7581,(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z3988⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4082 u14 14) u78 78),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z891 84),Z5297,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R Z1817 u115 115),(R (R Z6638 u44 44) u108 108),(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨(R u120 Z2860 120),(R (R Z7663 u44 44) u108 108),(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4691 u114 114),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1149 7),Z5493,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2022 71),Z6889,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4932 u14 14) u78 78) u115 115),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1365 u28 28),Z5728,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2318 u46 46) u61 61),Z7110,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3495⟩,⟨⟨(R u93 Z641 93),(R (R (R Z5030 u14 14) u78 78) u114 114),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u93 Z1595 93),Z5994,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2488,Z7370,Z2488,Z2488⟩,Z3782⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4211,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z998 84),Z5366,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1905,Z6761,Z1905,Z1905⟩,⟨(R u57 Z2941 57),(R (R Z7729 u44 44) u108 108),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z317 7),Z4775,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u84 Z1209 84),Z5609,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R Z2078 u100 100),Z6939,(R Z2078 u100 100),(R Z2078 u100 100)⟩,(R u126 Z3306 126)⟩,⟨⟨(R Z488 u78 78),(R (R Z4956 u14 14) u78 78),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1393,(R Z5772 u124 124),Z1393,Z1393⟩,⟨(R u126 Z2380 126),(R (R Z7163 u44 44) u108 108),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3570⟩,⟨⟨(R u71 Z739 71),(R (R (R Z5052 u14 14) u78 78) u124 124),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1654,Z6118,Z1654,Z1654⟩,⟨(R u57 Z2525 57),(R (R Z7440 u44 44) u108 108),(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4362 u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1049 u29 29),Z5396,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z1952,Z6799,Z1952,Z1952⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R (R Z7763 u28 28) u44 44) u108 108),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z335 7),Z4834,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u57 Z1244 57),(R Z5656 u100 100),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2136,(R (R Z7018 u44 44) u108 108),Z2136,Z2136⟩,Z3357⟩,⟨⟨Z529,(R (R (R Z4989 u14 14) u78 78) u124 124),Z529,Z529⟩,⟨(R u93 Z1481 93),(R Z5803 u114 114),(R u93 Z1481 93),(R u93 Z1481 93)⟩,⟨Z2417,Z7232,Z2417,Z2417⟩,Z3653⟩,⟨⟨Z791,Z5236,Z791,Z791⟩,⟨(R u65 Z1703 65),Z6322,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2719,(R (R Z7497 u44 44) u108 108),Z2719,Z2719⟩,Z3895⟩⟩,⟨⟨⟨Z156,(R Z4567 u114 114),Z156,Z156⟩,⟨Z1107,(R Z5458 u114 114),Z1107,Z1107⟩,⟨(R u7 Z1986 7),(R Z6843 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z3069 u115 115) u124 124),(R (R Z7843 u44 44) u108 108),(R (R Z3069 u115 115) u124 124),(R (R Z3069 u115 115) u124 124)⟩⟩,⟨⟨(R u71 Z368 71),Z4882,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1317,(R Z5692 u100 100),Z1317,Z1317⟩,⟨(R Z2213 u44 44),Z7076,(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3425⟩,⟨⟨Z575,(R (R (R Z5010 u14 14) u78 78) u124 124),Z575,Z575⟩,⟨Z1560,(R Z5843 u115 115),Z1560,Z1560⟩,⟨Z2444,(R Z7297 u28 28),Z2444,Z2444⟩,Z3715⟩,⟨⟨(R u1 Z823 1),Z5264,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1761 u100 100) u114 114),(R (R Z6434 u44 44) u108 108),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R u62 (R u54 Z2789 54) 62),(R (R (R Z7593 u28 28) u44 44) u108 108),(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩,Z4022⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4091 u14 14) u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z904 84),(R Z5308 u124 124),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1831,(R (R Z6674 u44 44) u108 108),Z1831,Z1831⟩,⟨(R u120 (R u116 Z2909 116) 120),(R Z7689 u28 28),(R u120 (R u116 Z2909 116) 120),(R u120 (R u116 Z2909 116) 120)⟩⟩,⟨⟨(R Z269 u14 14),(R (R Z4734 u14 14) u78 78),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u71 Z1167 71),(R Z5498 u114 114),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2035,Z6900,Z2035,Z2035⟩,Z3256⟩,⟨⟨Z450,(R (R Z4937 u14 14) u78 78),Z450,Z450⟩,⟨Z1373,(R (R Z5741 u114 114) u124 124),Z1373,Z1373⟩,⟨Z2323,Z7122,Z2323,Z2323⟩,Z3501⟩,⟨⟨(R u7 Z707 7),(R (R Z5035 u14 14) u78 78),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1606,Z6010,Z1606,Z1606⟩,⟨Z2500,Z7382,Z2500,Z2500⟩,Z3805⟩⟩,⟨⟨⟨Z35,Z4275,Z35,Z35⟩,⟨(R u116 (R u84 Z1006 84) 116),Z5374,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1919,Z6773,Z1919,Z1919⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7743 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z321 71),Z4784,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u84 Z1219 84),Z5613,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u57 Z2091 57),(R (R Z6955 u44 44) u108 108),(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3320⟩,⟨⟨(R Z492 u78 78),(R (R (R Z4961 u14 14) u78 78) u115 115),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨(R u84 Z1425 84),(R (R Z5777 u114 114) u124 124),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u126 Z2391 126),Z7181,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3611⟩,⟨⟨(R u71 Z746 71),Z5201,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1658,Z6138,Z1658,Z1658⟩,⟨(R u54 Z2567 54),(R Z7448 u28 28),(R u54 Z2567 54),(R u54 Z2567 54)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4498 u100 100),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1058 93),Z5402,(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨Z1959,Z6811,Z1959,Z1959⟩,⟨(R u57 Z3020 57),(R (R Z7787 u44 44) u108 108),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4847 u100 100) u124 124),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1270 121),(R Z5662 u100 100),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z7043 u28 28),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3376⟩,⟨⟨Z543,(R (R (R Z4994 u14 14) u78 78) u100 100),Z543,Z543⟩,⟨(R (R u93 Z1495 93) u125 125),(R Z5816 u124 124),(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨Z2430,(R (R (R Z7253 u28 28) u44 44) u108 108),Z2430,Z2430⟩,Z3663⟩,⟨⟨Z803,(R Z5245 u124 124),Z803,Z803⟩,⟨Z1714,Z6346,Z1714,Z1714⟩,⟨Z2757,(R (R (R Z7527 u28 28) u44 44) u108 108),Z2757,Z2757⟩,Z3947⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4602 u115 115),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R Z1124 u118 118),Z5469,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u7 Z1993 7),(R (R Z6852 u44 44) u108 108),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨Z387,(R Z4893 u114 114),Z387,Z387⟩,⟨Z1331,(R (R Z5707 u100 100) u124 124),Z1331,Z1331⟩,⟨Z2234,Z7084,Z2234,Z2234⟩,Z3437⟩,⟨⟨Z584,(R (R (R Z5015 u14 14) u78 78) u114 114),Z584,Z584⟩,⟨(R u93 Z1581 93),(R Z5852 u124 124),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2450,Z7324,Z2450,Z2450⟩,Z3733⟩,⟨⟨(R u65 Z849 65),(R Z5271 u114 114),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1768,(R (R Z6518 u44 44) u108 108),Z1768,Z1768⟩,⟨Z2825,Z7612,Z2825,Z2825⟩,Z4046⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4100 u14 14) u78 78) u114 114),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z932,Z5342,Z932,Z932⟩,⟨Z1893,Z6717,Z1893,Z1893⟩,⟨(R u120 Z2913 120),Z7707,(R u120 Z2913 120),(R u120 Z2913 120)⟩⟩,⟨⟨Z289,(R (R (R Z4745 u14 14) u78 78) u114 114),Z289,Z289⟩,⟨(R u71 Z1174 71),(R Z5508 u124 124),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2054 u56 56),(R (R Z6913 u44 44) u108 108),(R Z2054 u56 56),(R Z2054 u56 56)⟩,(R Z3260 u125 125)⟩,⟨⟨Z469,(R (R Z4944 u14 14) u78 78),Z469,Z469⟩,⟨Z1378,(R Z5755 u114 114),Z1378,Z1378⟩,⟨Z2334,(R Z7136 u28 28),Z2334,Z2334⟩,Z3519⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5040 u14 14) u78 78) u124 124),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6050,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2504,Z7396,Z2504,Z2504⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4287,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u116 (R u84 Z1012 84) 116),Z5381,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1923,Z6785,Z1923,Z1923⟩,⟨(R u121 Z2953 121),(R Z7749 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z327 71),Z4792,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u120 Z1223 120),Z5628,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u121 Z2117 121),Z6987,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3326⟩,⟨⟨Z503,(R (R (R Z4979 u14 14) u78 78) u100 100),Z503,Z503⟩,⟨Z1432,Z5785,Z1432,Z1432⟩,⟨Z2403,(R Z7192 u28 28),Z2403,Z2403⟩,Z3619⟩,⟨⟨Z754,Z5212,Z754,Z754⟩,⟨(R u1 Z1672 1),(R (R Z6154 u44 44) u108 108),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2626,Z7463,Z2626,Z2626⟩,Z3866⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4527,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1076,(R Z5407 u114 114),Z1076,Z1076⟩,⟨Z1968,Z6824,Z1968,Z1968⟩,⟨(R u57 Z3030 57),(R (R Z7808 u44 44) u108 108),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4866 u124 124),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 Z1277 121),(R Z5671 u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2185 u108 108),(R (R Z7049 u44 44) u108 108),(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3385⟩,⟨⟨Z547,(R (R (R (R Z5000 u14 14) u78 78) u100 100) u124 124),Z547,Z547⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5824 u114 114),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2434,(R (R Z7274 u44 44) u108 108),Z2434,Z2434⟩,Z3689⟩,⟨⟨(R Z807 u78 78),(R Z5250 u100 100),(R Z807 u78 78),(R Z807 u78 78)⟩,⟨Z1726,Z6378,Z1726,Z1726⟩,⟨(R (R Z2766 u118 118) u125 125),Z7547,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,(R (R Z3975 u14 14) u78 78)⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z4650 u114 114),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1129,(R Z5476 u115 115),Z1129,Z1129⟩,⟨(R u71 Z2007 71),(R (R Z6870 u44 44) u108 108),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u126 Z3205 126)⟩,⟨⟨(R u1 Z401 1),(R (R Z4924 u14 14) u78 78),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1339,(R Z5715 u124 124),Z1339,Z1339⟩,⟨(R Z2238 u108 108),Z7096,(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3446⟩,⟨⟨(R Z596 u108 108),(R (R Z5020 u14 14) u78 78),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1585,(R (R Z5868 u115 115) u124 124),Z1585,Z1585⟩,⟨Z2454,(R Z7333 u28 28),Z2454,Z2454⟩,Z3757⟩,⟨⟨(R u65 Z856 65),(R Z5279 u114 114),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1787,Z6574,Z1787,Z1787⟩,⟨Z2842,(R (R Z7619 u44 44) u108 108),Z2842,Z2842⟩,(R (R Z4059 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z4076 u14 14) u78 78) u100 100),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z885 u20 20),(R Z5292 u114 114),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R (R Z1814 u100 100) u115 115),(R (R Z6614 u44 44) u108 108),(R (R Z1814 u100 100) u115 115),(R (R Z1814 u100 100) u115 115)⟩,⟨(R u120 Z2854 120),(R Z7646 u28 28),(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4676 u114 114) u115 115),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1143 7),(R Z5486 u124 124),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2018 71),Z6884,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3231⟩,⟨⟨(R u65 Z422 65),(R (R Z4929 u14 14) u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1362 u28 28),Z5721,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2310,(R (R Z7103 u44 44) u108 108),Z2310,Z2310⟩,Z3488⟩,⟨⟨(R Z621 u14 14),(R (R (R Z5027 u14 14) u78 78) u124 124),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u93 Z1591 93),Z5974,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R Z7349 u44 44) u108 108),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z4114 u14 14) u78 78) u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z948 84),(R (R Z5361 u100 100) u124 124),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1900,(R (R Z6744 u44 44) u108 108),Z1900,Z1900⟩,⟨(R u120 Z2924 120),(R (R Z7719 u44 44) u108 108),(R u120 Z2924 120),(R u120 Z2924 120)⟩⟩,⟨⟨(R Z297 u78 78),Z4768,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R (R Z1205 u20 20) u56 56),(R Z5602 u114 114),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨Z2071,Z6926,Z2071,Z2071⟩,(R u126 Z3294 126)⟩,⟨⟨Z482,(R (R (R Z4950 u14 14) u78 78) u124 124),Z482,Z482⟩,⟨Z1390,(R Z5766 u124 124),Z1390,Z1390⟩,⟨(R Z2346 u125 125),(R (R Z7154 u44 44) u108 108),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3563⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5046 u14 14) u78 78) u114 114),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1649,Z6098,Z1649,Z1649⟩,⟨(R u57 Z2518 57),(R (R Z7430 u44 44) u108 108),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3835⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4347 u114 114),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z1017 84),Z5390,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1931,Z6794,Z1931,Z1931⟩,⟨(R u121 Z2962 121),(R (R (R Z7755 u28 28) u44 44) u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z332 71),Z4806,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u120 Z1228 120),Z5649,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u121 Z2126 121),Z7002,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3351⟩,⟨⟨Z522,(R (R (R Z4985 u14 14) u78 78) u114 114),Z522,Z522⟩,⟨(R u93 Z1476 93),(R Z5796 u114 114),(R u93 Z1476 93),(R u93 Z1476 93)⟩,⟨Z2412,(R (R Z7211 u44 44) u108 108),Z2412,Z2412⟩,Z3645⟩,⟨⟨(R Z779 u14 14),Z5218,(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R u65 Z1698 65),Z6294,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2634 u52 52),(R (R Z7479 u44 44) u108 108),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3882⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4562,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u54 Z1089 54),Z5442,(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R Z1976 u118 118),(R (R Z6835 u44 44) u108 108),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u121 Z3056 121),(R (R Z7829 u44 44) u108 108),(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R u71 Z365 71),Z4876,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5680 u100 100),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2207,Z7070,Z2207,Z2207⟩,Z3415⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R (R (R Z5006 u14 14) u78 78) u114 114),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨(R u126 Z1541 126),(R Z5839 u114 114),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2440,(R (R Z7289 u44 44) u108 108),Z2440,Z2440⟩,Z3710⟩,⟨⟨(R u1 Z814 1),Z5260,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1756,Z6418,Z1756,Z1756⟩,⟨(R u62 (R u54 Z2777 54) 62),(R (R Z7584 u44 44) u108 108),(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩,Z4006⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4084 u14 14) u78 78),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z892 84),(R Z5299 u114 114),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1819,Z6650,Z1819,Z1819⟩,⟨Z2865,Z7668,Z2865,Z2865⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4702 u115 115) u124 124),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1158 71),(R (R Z5494 u114 114) u115 115),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2023 71),Z6893,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3242⟩,⟨⟨(R u65 Z431 65),(R (R Z4933 u14 14) u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1366 u28 28),(R Z5732 u114 114),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R (R Z2319 u46 46) u61 61),Z7112,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3496⟩,⟨⟨(R u93 Z644 93),(R (R (R Z5031 u14 14) u78 78) u115 115),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1597,Z5998,Z1597,Z1597⟩,⟨Z2489,(R (R Z7373 u44 44) u108 108),Z2489,Z2489⟩,Z3784⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4223,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R Z5367 u114 114),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1908,Z6766,Z1908,Z1908⟩,⟨(R u57 Z2945 57),(R (R (R Z7737 u28 28) u44 44) u108 108),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z318 71),Z4777,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u120 Z1212 120),Z5610,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2083,Z6940,Z2083,Z2083⟩,Z3317⟩,⟨⟨(R Z489 u78 78),(R (R Z4958 u14 14) u78 78),(R Z489 u78 78),(R Z489 u78 78)⟩,⟨Z1421,Z5773,Z1421,Z1421⟩,⟨(R u126 Z2382 126),(R (R Z7167 u44 44) u108 108),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3572⟩,⟨⟨(R u71 Z740 71),(R (R Z5053 u14 14) u78 78),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1655,Z6126,Z1655,Z1655⟩,⟨(R u121 Z2550 121),(R Z7445 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4434,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u93 Z1051 93),(R Z5397 u114 114),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z1954,Z6801,Z1954,Z1954⟩,⟨(R u126 (R u121 Z2998 121) 126),(R (R (R Z7765 u28 28) u44 44) u108 108),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4836 u124 124),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u57 Z1245 57),(R (R Z5657 u100 100) u114 114),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R Z7031 u44 44) u108 108),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,Z3372⟩,⟨⟨Z535,(R (R Z4990 u14 14) u78 78),Z535,Z535⟩,⟨(R u93 Z1484 93),(R (R Z5805 u114 114) u124 124),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2423,Z7241,Z2423,Z2423⟩,Z3654⟩,⟨⟨Z794,Z5237,Z794,Z794⟩,⟨(R u65 Z1704 65),Z6326,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u54 Z2722 54),Z7506,(R u54 Z2722 54),(R u54 Z2722 54)⟩,Z3915⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4570 u115 115),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1108,Z5460,Z1108,Z1108⟩,⟨(R u7 Z1987 7),(R (R (R Z6844 u28 28) u44 44) u108 108),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R Z7845 u44 44) u108 108),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z369 71),Z4888,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1322,(R (R Z5694 u100 100) u114 114),Z1322,Z1322⟩,⟨(R Z2214 u44 44),(R (R Z7078 u44 44) u108 108),(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3427⟩,⟨⟨Z577,(R (R Z5011 u14 14) u78 78),Z577,Z577⟩,⟨Z1562,(R (R Z5845 u115 115) u124 124),Z1562,Z1562⟩,⟨Z2446,Z7300,Z2446,Z2446⟩,Z3716⟩,⟨⟨(R u65 Z843 65),(R Z5266 u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1762 u100 100) u114 114),Z6502,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R u62 (R u54 Z2790 54) 62),Z7605,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩,(R Z4026 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4097 u14 14) u78 78) u114 114),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z915 u114 114),Z5314,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R (R Z1839 u44 44) u52 52),(R (R Z6690 u44 44) u108 108),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R u120 (R u116 Z2910 116) 120),(R Z7692 u28 28),(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩⟩,⟨⟨Z270,(R (R (R Z4739 u14 14) u78 78) u100 100),Z270,Z270⟩,⟨(R u71 Z1169 71),(R (R Z5501 u115 115) u124 124),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2041,Z6903,Z2041,Z2041⟩,Z3257⟩,⟨⟨Z456,(R (R Z4939 u14 14) u78 78),Z456,Z456⟩,⟨Z1374,(R Z5742 u114 114),Z1374,Z1374⟩,⟨Z2325,(R (R Z7124 u44 44) u108 108),Z2325,Z2325⟩,Z3505⟩,⟨⟨(R u7 Z710 7),(R (R (R Z5036 u14 14) u78 78) u114 114),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1614,(R (R Z6014 u44 44) u108 108),Z1614,Z1614⟩,⟨(R Z2501 u108 108),(R (R Z7388 u44 44) u108 108),(R Z2501 u108 108),(R Z2501 u108 108)⟩,Z3817⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4278,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u116 (R u84 Z1009 84) 116),Z5375,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1920,(R (R Z6775 u44 44) u108 108),Z1920,Z1920⟩,⟨(R u121 Z2949 121),(R (R (R Z7744 u28 28) u44 44) u108 108),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z322 71),Z4786,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u84 Z1220 84),(R Z5615 u124 124),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u57 Z2095 57),(R Z6972 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3321⟩,⟨⟨Z493,(R (R Z4962 u14 14) u78 78),Z493,Z493⟩,⟨Z1426,(R Z5778 u114 114),Z1426,Z1426⟩,⟨(R Z2396 u78 78),Z7182,(R Z2396 u78 78),(R Z2396 u78 78)⟩,Z3613⟩,⟨⟨(R u71 Z748 71),(R Z5202 u114 114),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1659,Z6142,Z1659,Z1659⟩,⟨(R u54 Z2579 54),(R (R (R Z7449 u28 28) u44 44) u108 108),(R u54 Z2579 54),(R u54 Z2579 54)⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4515,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1064 93),(R (R Z5403 u114 114) u115 115),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨Z1961,Z6813,Z1961,Z1961⟩,⟨(R u57 Z3021 57),(R (R Z7793 u44 44) u108 108),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4853 u114 114),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1271 121),(R (R Z5666 u100 100) u114 114),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z7045,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,Z3378⟩,⟨⟨Z544,(R (R (R Z4995 u14 14) u78 78) u100 100),Z544,Z544⟩,⟨(R (R u93 Z1496 93) u125 125),(R Z5817 u114 114),(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨Z2431,Z7258,Z2431,Z2431⟩,Z3665⟩,⟨⟨Z804,Z5246,Z804,Z804⟩,⟨Z1720,Z6350,Z1720,Z1720⟩,⟨Z2758,Z7539,Z2758,Z2758⟩,(R Z3967 u124 124)⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z4614 u124 124),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R Z1126 u118 118),(R Z5471 u124 124),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u7 Z1995 7),Z6853,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u126 Z3200 126)⟩,⟨⟨(R u1 Z389 1),(R Z4899 u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1336,Z5710,Z1336,Z1336⟩,⟨Z2235,Z7087,Z2235,Z2235⟩,Z3441⟩,⟨⟨Z593,(R (R (R Z5016 u14 14) u78 78) u115 115),Z593,Z593⟩,⟨(R u93 Z1582 93),(R (R Z5858 u114 114) u124 124),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2451,Z7327,Z2451,Z2451⟩,Z3735⟩,⟨⟨(R u65 Z851 65),(R Z5272 u115 115),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1770,Z6530,Z1770,Z1770⟩,⟨Z2836,Z7613,Z2836,Z2836⟩,Z4047⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4103 u14 14) u78 78) u115 115),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z935,Z5344,Z935,Z935⟩,⟨Z1894,Z6719,Z1894,Z1894⟩,⟨(R u120 Z2914 120),(R (R Z7708 u44 44) u108 108),(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨Z292,(R (R (R Z4746 u14 14) u78 78) u115 115),Z292,Z292⟩,⟨(R u71 Z1175 71),(R (R Z5596 u100 100) u124 124),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2058,Z6919,Z2058,Z2058⟩,(R Z3261 u125 125)⟩,⟨⟨Z470,(R (R Z4945 u14 14) u78 78),Z470,Z470⟩,⟨Z1384,Z5757,Z1384,Z1384⟩,⟨Z2336,(R (R Z7141 u44 44) u108 108),Z2336,Z2336⟩,Z3545⟩,⟨⟨(R u7 Z719 7),(R (R Z5041 u14 14) u78 78),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1633,Z6066,Z1633,Z1633⟩,⟨(R Z2505 u108 108),Z7404,(R Z2505 u108 108),(R Z2505 u108 108)⟩,Z3824⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4288,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z1013 84),Z5382,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1924,Z6786,Z1924,Z1924⟩,⟨(R u121 Z2955 121),(R (R (R Z7750 u28 28) u44 44) u108 108),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4793 u114 114),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u120 Z1224 120),(R Z5632 u114 114),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u121 Z2119 121),(R Z6993 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3333⟩,⟨⟨Z514,(R (R Z4980 u14 14) u78 78),Z514,Z514⟩,⟨(R u84 Z1434 84),(R Z5790 u114 114),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2404,Z7195,Z2404,Z2404⟩,Z3620⟩,⟨⟨Z758,Z5213,Z758,Z758⟩,⟨(R u65 Z1689 65),Z6158,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2629,(R (R Z7464 u44 44) u108 108),Z2629,Z2629⟩,Z3868⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4531 u114 114),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1077,(R Z5411 u115 115),Z1077,Z1077⟩,⟨(R Z1971 u118 118),(R (R Z6825 u44 44) u108 108),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u57 Z3031 57),(R (R Z7812 u44 44) u108 108),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z361 71),Z4868,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5672 u100 100),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R Z2186 u108 108),Z7052,(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3386⟩,⟨⟨Z548,(R (R (R Z5001 u14 14) u78 78) u100 100),Z548,Z548⟩,⟨(R u126 (R u93 Z1530 93) 126),(R (R Z5826 u114 114) u124 124),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨Z2435,Z7275,Z2435,Z2435⟩,Z3691⟩,⟨⟨(R Z808 u78 78),(R (R Z5252 u100 100) u114 114),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨Z1729,(R (R Z6386 u44 44) u108 108),Z1729,Z1729⟩,⟨(R (R Z2767 u118 118) u125 125),(R (R Z7548 u44 44) u108 108),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,(R (R Z3976 u14 14) u78 78)⟩⟩,⟨⟨⟨Z194,(R Z4654 u115 115),Z194,Z194⟩,⟨(R u7 Z1132 7),Z5477,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2010 71),(R (R Z6874 u44 44) u108 108),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u126 Z3206 126)⟩,⟨⟨(R u1 Z402 1),(R (R (R Z4925 u14 14) u78 78) u100 100),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1340,Z5716,Z1340,Z1340⟩,⟨(R Z2239 u108 108),(R Z7097 u28 28),(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3449⟩,⟨⟨(R Z597 u108 108),(R (R Z5021 u14 14) u78 78),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1586,(R Z5871 u124 124),Z1586,Z1586⟩,⟨Z2463,Z7337,Z2463,Z2463⟩,Z3758⟩,⟨⟨Z859,Z5284,Z859,Z859⟩,⟨Z1788,Z6578,Z1788,Z1788⟩,⟨Z2843,(R (R Z7623 u44 44) u108 108),Z2843,Z2843⟩,(R (R Z4060 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4077 u14 14) u78 78),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z887 u20 20),(R Z5293 u115 115),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R (R Z1815 u100 100) u115 115),Z6626,(R (R Z1815 u100 100) u115 115),(R (R Z1815 u100 100) u115 115)⟩,⟨(R u120 Z2855 120),(R (R (R Z7648 u28 28) u44 44) u108 108),(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4679 u114 114),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1146 7),(R Z5488 u114 114),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2019 71),Z6886,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R u65 Z424 65),(R (R Z4930 u14 14) u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1363 u28 28),(R Z5723 u124 124),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2313,Z7106,Z2313,Z2313⟩,Z3489⟩,⟨⟨(R Z625 u29 29),(R (R Z5028 u14 14) u78 78),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u93 Z1592 93),Z5978,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2482,(R Z7353 u28 28),Z2482,Z2482⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z4115 u14 14) u78 78) u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z969 u115 115),(R Z5362 u100 100),(R Z969 u115 115),(R Z969 u115 115)⟩,⟨Z1902,Z6757,Z1902,Z1902⟩,⟨(R u120 (R Z2928 u118 118) 120),(R (R Z7723 u44 44) u108 108),(R u120 (R Z2928 u118 118) 120),(R u120 (R Z2928 u118 118) 120)⟩⟩,⟨⟨(R Z298 u78 78),(R Z4772 u100 100),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R Z1206 u56 56),Z5604,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u120 Z2072 120),Z6931,(R u120 Z2072 120),(R u120 Z2072 120)⟩,(R u126 (R u120 Z3304 120) 126)⟩,⟨⟨Z486,(R (R Z4951 u14 14) u78 78),Z486,Z486⟩,⟨Z1391,(R Z5768 u114 114),Z1391,Z1391⟩,⟨(R Z2347 u125 125),(R (R Z7159 u44 44) u108 108),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3564⟩,⟨⟨(R u71 Z733 71),(R (R (R Z5047 u14 14) u78 78) u115 115),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1651,Z6110,Z1651,Z1651⟩,⟨(R u57 Z2521 57),(R Z7434 u28 28),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3837⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4348 u114 114),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1044 u29 29),(R Z5391 u114 114),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1937,Z6795,Z1937,Z1937⟩,⟨(R u121 Z2963 121),(R (R (R Z7759 u28 28) u44 44) u108 108),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z333 71),Z4809,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1235,(R Z5654 u100 100),Z1235,Z1235⟩,⟨(R u121 Z2128 121),Z7009,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3352⟩,⟨⟨Z525,(R (R (R Z4986 u14 14) u78 78) u115 115),Z525,Z525⟩,⟨(R u93 Z1478 93),Z5798,(R u93 Z1478 93),(R u93 Z1478 93)⟩,⟨Z2413,(R (R Z7223 u44 44) u108 108),Z2413,Z2413⟩,Z3649⟩,⟨⟨(R Z780 u14 14),(R Z5220 u124 124),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R u65 Z1700 65),Z6298,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2635 u52 52),(R (R Z7483 u44 44) u108 108),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3883⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4564,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1103,(R Z5450 u100 100),Z1103,Z1103⟩,⟨(R u7 Z1981 7),(R Z6840 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z3057 121),(R (R Z7837 u44 44) u108 108),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u71 Z366 71),Z4879,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5686 u100 100),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R Z2210 u44 44),(R Z7072 u28 28),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3422⟩,⟨⟨Z573,(R (R (R Z5007 u14 14) u78 78) u115 115),Z573,Z573⟩,⟨(R u126 Z1544 126),(R (R Z5841 u114 114) u124 124),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2441,Z7294,Z2441,Z2441⟩,Z3712⟩,⟨⟨(R u1 Z817 1),Z5261,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1759 u100 100) u114 114),Z6422,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨(R u62 (R u54 Z2780 54) 62),(R Z7589 u28 28),(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩,Z4010⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4086 u14 14) u78 78),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z901 84),(R (R Z5301 u114 114) u124 124),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1822,(R (R Z6658 u44 44) u108 108),Z1822,Z1822⟩,⟨Z2866,(R (R Z7669 u44 44) u108 108),Z2866,Z2866⟩⟩,⟨⟨Z247,(R Z4714 u124 124),Z247,Z247⟩,⟨(R u71 Z1163 71),(R Z5495 u114 114),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2024,Z6895,Z2024,Z2024⟩,Z3246⟩,⟨⟨Z436,(R (R (R Z4935 u14 14) u78 78) u124 124),Z436,Z436⟩,⟨Z1370,Z5734,Z1370,Z1370⟩,⟨(R (R Z2320 u46 46) u61 61),Z7120,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3498⟩,⟨⟨(R Z647 u78 78),(R (R Z5032 u14 14) u78 78),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1598,Z6002,Z1598,Z1598⟩,⟨Z2490,(R (R Z7379 u44 44) u108 108),Z2490,Z2490⟩,Z3789⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4231 u114 114),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R Z5371 u124 124),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1909,Z6767,Z1909,Z1909⟩,⟨(R u57 Z2946 57),(R Z7741 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4782 u124 124),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u120 (R u84 Z1215 84) 120),(R Z5611 u114 114),(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨(R u57 Z2086 57),(R (R Z6942 u44 44) u108 108),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3318⟩,⟨⟨Z490,(R (R Z4959 u14 14) u78 78),Z490,Z490⟩,⟨(R u84 Z1422 84),(R (R Z5774 u114 114) u115 115),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u126 Z2386 126),Z7175,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3579⟩,⟨⟨(R u71 Z742 71),Z5197,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1656,(R Z6130 u28 28),Z1656,Z1656⟩,⟨(R u121 Z2551 121),(R Z7446 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4462 u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1054 93),(R Z5398 u115 115),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z1955,(R (R Z6802 u44 44) u108 108),Z1955,Z1955⟩,⟨Z3018,(R (R Z7772 u44 44) u108 108),Z3018,Z3018⟩⟩,⟨⟨(R u7 Z337 7),(R Z4838 u100 100),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1265 121),(R Z5659 u100 100),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z7040,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,Z3373⟩,⟨⟨Z540,(R (R (R Z4991 u14 14) u78 78) u100 100),Z540,Z540⟩,⟨(R u93 Z1487 93),(R Z5806 u114 114),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2426,(R (R Z7244 u44 44) u108 108),Z2426,Z2426⟩,Z3656⟩,⟨⟨Z801,Z5239,Z801,Z801⟩,⟨Z1706,Z6330,Z1706,Z1706⟩,⟨Z2735,Z7515,Z2735,Z2735⟩,Z3931⟩⟩,⟨⟨⟨Z163,Z4594,Z163,Z163⟩,⟨Z1113,(R Z5462 u124 124),Z1113,Z1113⟩,⟨(R u7 Z1990 7),(R Z6845 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R Z7850 u44 44) u108 108),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4889 u114 114) u115 115),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1326,(R (R (R Z5696 u100 100) u114 114) u124 124),Z1326,Z1326⟩,⟨Z2232,Z7081,Z2232,Z2232⟩,Z3428⟩,⟨⟨Z578,(R (R Z5013 u14 14) u78 78),Z578,Z578⟩,⟨(R Z1579 u29 29),(R Z5848 u124 124),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨Z2448,Z7301,Z2448,Z2448⟩,Z3719⟩,⟨⟨(R u65 Z845 65),Z5267,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1764 u100 100) u114 114),Z6506,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨(R u62 (R u54 Z2792 54) 62),Z7607,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩,(R Z4030 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4098 u14 14) u78 78) u114 114),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z917,Z5320,Z917,Z917⟩,⟨Z1871,(R (R Z6698 u44 44) u108 108),Z1871,Z1871⟩,⟨(R u120 (R u116 Z2911 116) 120),(R (R (R Z7693 u28 28) u44 44) u108 108),(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨Z285,(R (R Z4742 u14 14) u78 78),Z285,Z285⟩,⟨(R u71 Z1171 71),(R Z5502 u115 115),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2048,Z6905,Z2048,Z2048⟩,(R Z3258 u125 125)⟩,⟨⟨Z460,(R (R (R Z4940 u14 14) u78 78) u100 100),Z460,Z460⟩,⟨Z1376,(R Z5748 u124 124),Z1376,Z1376⟩,⟨Z2330,Z7127,Z2330,Z2330⟩,Z3506⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5037 u14 14) u78 78) u115 115),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6026,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2502 u108 108),Z7391,(R Z2502 u108 108),(R Z2502 u108 108)⟩,Z3818⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4285,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z1010 84),(R Z5376 u114 114),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1921,Z6778,Z1921,Z1921⟩,⟨(R u121 Z2951 121),(R Z7745 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z324 71),Z4788,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u120 (R u84 Z1221 84) 120),Z5616,(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨(R u121 Z2112 121),(R Z6982 u28 28),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3322⟩,⟨⟨Z496,(R (R (R Z4964 u14 14) u78 78) u124 124),Z496,Z496⟩,⟨(R u84 Z1428 84),(R Z5779 u115 115),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2401,(R (R Z7184 u44 44) u108 108),Z2401,Z2401⟩,Z3616⟩,⟨⟨(R u71 Z749 71),(R Z5206 u124 124),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u1 Z1663 1),Z6146,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z7450 u28 28),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4519,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1067 93),(R Z5404 u114 114),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨Z1963,(R (R Z6814 u44 44) u108 108),Z1963,Z1963⟩,⟨(R u57 Z3022 57),(R (R Z7799 u44 44) u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4857 u124 124),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z5668 u100 100),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2180,Z7046,Z2180,Z2180⟩,Z3382⟩,⟨⟨Z545,(R (R (R (R Z4996 u14 14) u78 78) u100 100) u114 114),Z545,Z545⟩,⟨(R (R u93 Z1497 93) u125 125),Z5819,(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨Z2432,Z7265,Z2432,Z2432⟩,Z3668⟩,⟨⟨(R Z805 u78 78),(R Z5247 u100 100),(R Z805 u78 78),(R Z805 u78 78)⟩,⟨Z1723,Z6358,Z1723,Z1723⟩,⟨Z2761,Z7541,Z2761,Z2761⟩,(R (R Z3973 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z4627 u114 114),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R Z1127 u118 118),Z5474,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u7 Z1996 7),(R (R Z6859 u44 44) u108 108),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u126 Z3202 126)⟩,⟨⟨(R u1 Z392 1),(R (R Z4921 u14 14) u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1337,(R Z5711 u114 114),Z1337,Z1337⟩,⟨(R Z2236 u108 108),Z7088,(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3443⟩,⟨⟨(R Z594 u108 108),(R (R Z5017 u14 14) u78 78),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R u93 Z1583 93),(R Z5859 u114 114),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2452,Z7329,Z2452,Z2452⟩,Z3737⟩,⟨⟨(R u65 Z853 65),(R Z5275 u124 124),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1771,(R (R (R Z6554 u28 28) u44 44) u108 108),Z1771,Z1771⟩,⟨Z2837,(R (R Z7614 u44 44) u108 108),Z2837,Z2837⟩,(R (R Z4055 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4106 u14 14) u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z938 u20 20),Z5345,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1896,Z6720,Z1896,Z1896⟩,⟨(R u120 (R u116 Z2921 116) 120),Z7712,(R u120 (R u116 Z2921 116) 120),(R u120 (R u116 Z2921 116) 120)⟩⟩,⟨⟨(R Z294 u78 78),(R (R Z4747 u14 14) u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1177,Z5598,Z1177,Z1177⟩,⟨(R u120 Z2059 120),Z6920,(R u120 Z2059 120),(R u120 Z2059 120)⟩,(R Z3263 u125 125)⟩,⟨⟨Z476,(R (R (R Z4946 u14 14) u78 78) u114 114),Z476,Z476⟩,⟨Z1385,(R Z5759 u124 124),Z1385,Z1385⟩,⟨(R Z2342 u125 125),Z7146,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3546⟩,⟨⟨(R u7 Z720 7),(R (R (R (R Z5042 u14 14) u78 78) u114 114) u115 115),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1638,Z6074,Z1638,Z1638⟩,⟨(R Z2506 u108 108),(R (R Z7407 u44 44) u108 108),(R Z2506 u108 108),(R Z2506 u108 108)⟩,Z3825⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4289 u114 114),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u116 (R u84 Z1014 84) 116),Z5383,(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z1925,Z6787,Z1925,Z1925⟩,⟨(R u121 Z2956 121),(R Z7751 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4797 u124 124),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u84 Z1225 84),(R (R Z5638 u114 114) u115 115),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u121 Z2121 121),(R Z6995 u28 28),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3337⟩,⟨⟨Z515,(R (R Z4982 u14 14) u78 78),Z515,Z515⟩,⟨(R u84 Z1437 84),Z5792,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2407,(R (R Z7198 u44 44) u108 108),Z2407,Z2407⟩,Z3632⟩,⟨⟨Z768,Z5214,Z768,Z768⟩,⟨(R u65 Z1692 65),Z6166,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2630,Z7468,Z2630,Z2630⟩,Z3875⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4551,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1079,Z5433,Z1079,Z1079⟩,⟨(R Z1973 u118 118),Z6831,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u57 Z3032 57),(R (R Z7814 u44 44) u108 108),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z362 71),Z4869,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5673 u100 100),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2187,Z7055,Z2187,Z2187⟩,Z3388⟩,⟨⟨Z551,(R (R Z5002 u14 14) u78 78),Z551,Z551⟩,⟨(R u126 (R u93 Z1533 93) 126),(R Z5827 u114 114),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨Z2437,(R (R Z7279 u44 44) u108 108),Z2437,Z2437⟩,Z3696⟩,⟨⟨Z809,(R Z5254 u100 100),Z809,Z809⟩,⟨Z1732,Z6398,Z1732,Z1732⟩,⟨(R (R Z2769 u118 118) u125 125),(R (R Z7557 u44 44) u108 108),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,Z3982⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4658,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1135 7),(R Z5479 u124 124),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2012 71),(R (R Z6878 u44 44) u108 108),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u126 Z3209 126)⟩,⟨⟨(R u65 Z415 65),(R (R Z4926 u14 14) u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1341,Z5717,Z1341,Z1341⟩,⟨(R Z2240 u108 108),Z7099,(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3469⟩,⟨⟨(R Z598 u108 108),(R (R Z5022 u14 14) u78 78),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1588,Z5958,Z1588,Z1588⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z7343 u28 28),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3759⟩,⟨⟨Z864,Z5285,Z864,Z864⟩,⟨Z1791,(R (R Z6586 u44 44) u108 108),Z1791,Z1791⟩,⟨(R Z2848 u56 56),(R (R Z7627 u44 44) u108 108),(R Z2848 u56 56),(R Z2848 u56 56)⟩,(R (R Z4062 u14 14) u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25469 ok25469)
