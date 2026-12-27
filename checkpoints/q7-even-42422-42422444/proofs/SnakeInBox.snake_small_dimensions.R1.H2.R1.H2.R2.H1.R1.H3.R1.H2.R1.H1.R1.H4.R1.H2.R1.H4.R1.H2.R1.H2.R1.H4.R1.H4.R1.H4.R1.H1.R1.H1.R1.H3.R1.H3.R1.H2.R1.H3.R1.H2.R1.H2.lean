import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1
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
private def s23095 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 94563100622859) (lf 90117) (lf 90117)) (node (lf 125905692565667) (lf 7379562422871689527354) (lf 125905692565667) (lf 125905692565667)) (node (lf 1646665) (lf 101165136936982) (lf 1646665) (lf 1646665)) (lf 1071985919098699946)) (node (node (lf 9887797105876965343236) (lf 981894678989979720) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 97318390243469) (lf 8412679177889687191624) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040714439) (lf 114361558171728) (lf 16040714439) (lf 16040714439)) (lf 206716307161192)) (node (node (lf 1253525) (lf 1117024658043895920) (lf 1253525) (lf 1253525)) (node (lf 846776247694688404) (lf 8486529212276024311894) (lf 846776247694688404) (lf 846776247694688404)) (lf 66526963769369) (lf 3309861)) (node (node (lf 4228128799) (lf 8412616112101741101100) (lf 4228128799) (lf 4228128799)) (node (lf 1564847) (lf 747672311913824264) (lf 1564847) (lf 1564847)) (lf 15772442819) (lf 3375461))) (node (node (node (lf 1335431) (lf 98965106819124) (lf 1335431) (lf 1335431)) (node (lf 1433767) (lf 1035930175722324026) (lf 1433767) (lf 1433767)) (node (lf 57730333810761) (lf 7453376403172240179226) (lf 57730333810761) (lf 57730333810761)) (lf 132507192090855)) (node (node (lf 1302663) (lf 131948912148487) (lf 1302663) (lf 1302663)) (node (lf 11879702699) (lf 8486529204579442917448) (lf 11879702699) (lf 11879702699)) (node (lf 132505178546321) (lf 1071965570348023878) (lf 132505178546321) (lf 132505178546321)) (lf 140753462083774)) (node (node (lf 14429708439) (lf 8855274908481676066840) (lf 14429708439) (lf 14429708439)) (node (lf 12953526453) (lf 8855491117547673960538) (lf 12953526453) (lf 12953526453)) (lf 794701) (lf 3375413)) (node (node (lf 14966841503) (lf 8634058105779951190060) (lf 14966841503) (lf 14966841503)) (node (lf 4765294659) (lf 7674728314962298044424) (lf 4765294659) (lf 4765294659)) (lf 129757741858980) (lf 3285391))) (node (node (node (lf 11074084997) (lf 864793387331960843) (lf 11074084997) (lf 11074084997)) (node (lf 101166882259080) (lf 8855446063959214129210) (lf 101166882259080) (lf 101166882259080)) (node (lf 129207314800843) (lf 101166076461092) (lf 129207314800843) (lf 129207314800843)) (lf 62129856716849)) (node (node (lf 5436219409) (lf 1035947770123173978) (lf 5436219409) (lf 5436219409)) (node (lf 132503030849709) (lf 1008926169741606988) (lf 132503030849709) (lf 132503030849709)) (lf 14698602707) (lf 3318163)) (node (node (lf 88520954929289) (lf 8265105198911463276568) (lf 88520954929289) (lf 88520954929289)) (node (lf 1414162721943142426) (lf 9150639028225121796196) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 14967038159) (lf 3473729)) (node (node (lf 15101075617) (lf 7896107282434980642868) (lf 15101075617) (lf 15101075617)) (node (lf 1613893) (lf 999873891047030792) (lf 1613893) (lf 1613893)) (lf 127008761233574) (lf 3506553))) (node (node (node (lf 1368199) (lf 963875879145439243) (lf 1368199) (lf 1368199)) (node (lf 1053944579064430763) (lf 8486484164185122619456) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 12248998395249496195084) (lf 909820590197129258) (lf 12248998395249496195084) (lf 12248998395249496195084)) (lf 1153054011597390000)) (node (node (lf 12013707411) (lf 1117015860944044043) (lf 12013707411) (lf 12013707411)) (node (lf 3959840787) (lf 1080990361923141708) (lf 3959840787) (lf 3959840787)) (lf 103367511432038939215151126) (lf 3293455)) (node (node (lf 10805797013) (lf 8855464059666025971736) (lf 10805797013) (lf 10805797013)) (node (lf 12685058221) (lf 828744803935240200) (lf 12685058221) (lf 12685058221)) (lf 140752589553824) (lf 3391821)) (node (node (lf 15235080355) (lf 8265105214304626065460) (lf 15235080355) (lf 15235080355)) (node (lf 56630687883331) (lf 101165002588180) (lf 56630687883331) (lf 56630687883331)) (lf 61030076604459) (lf 83571944030232)))) (node (node (node (node (lf 155659) (lf 1026915279751708683) (lf 155659) (lf 155659)) (node (lf 15369347237) (lf 900822185156345914) (lf 15369347237) (lf 15369347237)) (node (lf 40136939708425) (lf 999881586957287446) (lf 40136939708425) (lf 40136939708425)) (lf 16175177957)) (node (node (lf 94567664820356) (lf 1026930672914726923) (lf 94567664820356) (lf 94567664820356)) (node (lf 8707709976289488486564) (lf 9150548940839411433544) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 53331750395977) (lf 130854232637544) (lf 53331750395977) (lf 53331750395977)) (lf 17181909176)) (node (node (lf 1482901) (lf 8264916047727113371672) (lf 1482901) (lf 1482901)) (node (lf 12819308711) (lf 8412724223781565628506) (lf 12819308711) (lf 12819308711)) (lf 52232909840411) (lf 3227943)) (node (node (lf 4228112407) (lf 981879282807177260) (lf 4228112407) (lf 4228112407)) (node (lf 175926223028256) (lf 765686710423339016) (lf 175926223028256) (lf 175926223028256)) (lf 57731139264549) (lf 3539301))) (node (node (node (lf 1597603) (lf 981883680853491719) (lf 1597603) (lf 1597603)) (node (lf 15503515811) (lf 8043744288718243676218) (lf 15503515811) (lf 15503515811)) (node (lf 99135754527527676485877828) (lf 101165807894560) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 16175194343)) (node (node (lf 1695903) (lf 136347495530507) (lf 1695903) (lf 1695903)) (node (lf 11745452199) (lf 8634112164368642523208) (lf 11745452199) (lf 11745452199)) (node (lf 1080978823360086160) (lf 114356189331536) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 2105569)) (node (node (lf 13745439023113) (lf 8412616101106624823320) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953526425) (lf 8634103170363527299168) (lf 12953526425) (lf 12953526425)) (lf 53332690001999) (lf 3506485)) (node (node (lf 53330676293657) (lf 8486511174787770613804) (lf 53330676293657) (lf 53330676293657)) (node (lf 5570617411) (lf 7674737322161552801800) (lf 5570617411) (lf 5570617411)) (lf 1892455) (lf 3457393))) (node (node (node (lf 13221601413) (lf 963872580610506763) (lf 13221601413) (lf 13221601413)) (node (lf 90067113590792198824411146) (lf 7896107289032050409536) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 128657491869899) (lf 101166210547750) (lf 128657491869899) (lf 128657491869899)) (lf 1657386792259289136)) (node (node (lf 14026940557) (lf 1080983766396960858) (lf 14026940557) (lf 14026940557)) (node (lf 11879686289) (lf 1080983764853276748) (lf 11879686289) (lf 11879686289)) (lf 14698569875) (lf 3383707)) (node (node (lf 720660063086346376) (lf 8855401009271242670104) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 855787295844221098) (lf 7305541231908302716936) (lf 855787295844221098) (lf 855787295844221098)) (lf 6510288977) (lf 3227973)) (node (node (lf 8265006124671624741008) (lf 8486403092794760036404) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 11953832472922519257092) (lf 738667310608580620) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 66527500755045) (lf 3416479))) (node (node (node (lf 9740205138888510980100) (lf 1026926277217255488) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 26941055131685) (lf 8855446067257749012544) (lf 26941055131685) (lf 26941055131685)) (node (lf 6375989323) (lf 891809490222497840) (lf 6375989323) (lf 6375989323)) (lf 811059)) (node (node (lf 14161207443) (lf 1053967664244621323) (lf 14161207443) (lf 14161207443)) (node (lf 1466531) (lf 1117024657037197388) (lf 1466531) (lf 1466531)) (lf 122060220809366) (lf 3227925)) (node (node (lf 12684845205) (lf 8043591158634331406380) (lf 12684845205) (lf 12684845205)) (node (lf 35738356244527) (lf 675614717875765256) (lf 35738356244527) (lf 35738356244527)) (lf 6778806339) (lf 3342673)) (node (node (lf 1351717) (lf 8486484157588052852788) (lf 1351717) (lf 1351717)) (node (lf 98531217821735768159698950) (lf 999880487445659668) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 1630361895557480490) (lf 1008889888475185176)))) (node (node (node (node (lf 548883) (lf 1080958476085461003) (lf 548883) (lf 548883)) (node (lf 125906229436549) (lf 8412616119798322495546) (lf 125906229436549) (lf 125906229436549)) (node (lf 57730333745223) (lf 6272640667264605274138) (lf 57730333745223) (lf 57730333745223)) (lf 1957999)) (node (node (lf 385035) (lf 1117002667811340360) (lf 385035) (lf 385035)) (node (lf 8707709976289488437388) (lf 8634058121173113978952) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 62127843385361) (lf 936856480538820676) (lf 62127843385361) (lf 62127843385361)) (lf 17181802684)) (node (node (lf 47830836387863) (lf 8043591147639215128600) (lf 47830836387863) (lf 47830836387863)) (node (lf 12819259543) (lf 9150593986731289870426) (lf 12819259543) (lf 12819259543)) (lf 122610245001371) (lf 3195179)) (node (node (lf 10805829783) (lf 1053936877918847020) (lf 10805829783) (lf 10805829783)) (node (lf 106115557105825) (lf 855785093397463048) (lf 106115557105825) (lf 106115557105825)) (lf 1603338648727339044) (lf 3342697))) (node (node (node (lf 2483101701) (lf 1026919677798285323) (lf 2483101701) (lf 2483101701)) (node (lf 11879637129) (lf 8412697184591615311930) (lf 11879637129) (lf 11879637129)) (node (lf 114362699792580) (lf 936836689329520672) (lf 114362699792580) (lf 114362699792580)) (lf 16040943823)) (node (node (lf 2214731789) (lf 1026938371845161046) (lf 2214731789) (lf 2214731789)) (node (lf 16040452263) (lf 9150639012831959007304) (lf 16040452263) (lf 16040452263)) (lf 1728595) (lf 17248952545)) (node (node (lf 48929945346057) (lf 9150485864056349065240) (lf 48929945346057) (lf 48929945346057)) (node (lf 12416622745) (lf 8855473106447699329120) (lf 12416622745) (lf 12416622745)) (lf 15101321435) (lf 3440955)) (node (node (lf 12953329823) (lf 8043618184630142189620) (lf 12953329823) (lf 12953329823)) (node (lf 14161584323) (lf 8781541966586139164680) (lf 14161584323) (lf 14161584323)) (lf 57731273252903) (lf 3391859))) (node (node (node (lf 7231862348606289805445) (lf 1026922976333217803) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 102815948431523) (lf 981890277923455040) (lf 102815948431523) (lf 102815948431523)) (node (lf 5436448843) (lf 999890383050309670) (lf 5436448843) (lf 5436448843)) (lf 132507191877809)) (node (node (lf 11879587985) (lf 1026943867054456843) (lf 11879587985) (lf 11879587985)) (node (lf 16174817457) (lf 1053965465221333068) (lf 16174817457) (lf 16174817457)) (lf 14094467220) (lf 3293449)) (node (node (lf 1269787) (lf 8634058094784834912280) (lf 1269787) (lf 1269787)) (node (lf 855786745484361882) (lf 5903624711100845686792) (lf 855786745484361882) (lf 855786745484361882)) (lf 12986944728738332016672) (lf 3260743)) (node (node (lf 2886000675) (lf 981883680853688372) (lf 2886000675) (lf 2886000675)) (node (lf 15369576645) (lf 792710506137124876) (lf 15369576645) (lf 15369576645)) (lf 66527500755017) (lf 117656804573195))) (node (node (node (lf 13490135177) (lf 1053947873035026443) (lf 13490135177) (lf 13490135177)) (node (lf 1351106279510458404) (lf 1008916274136842312) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14027448523) (lf 107764488405060) (lf 14027448523) (lf 14027448523)) (lf 1859763)) (node (node (lf 29138736029715) (lf 1117018060974129252) (lf 29138736029715) (lf 29138736029715)) (node (lf 1482805) (lf 8634058128869695373398) (lf 1482805) (lf 1482805)) (lf 53332287348809) (lf 3277079)) (node (node (lf 87971266199692) (lf 8043618180232095678508) (lf 87971266199692) (lf 87971266199692)) (node (lf 12953575583) (lf 828750301493461000) (lf 12953575583) (lf 12953575583)) (lf 7181459491) (lf 3473755)) (node (node (lf 29140078338053) (lf 8412724202890844700724) (lf 29140078338053) (lf 29140078338053)) (node (lf 127008023060679) (lf 828750302432985110) (lf 127008023060679) (lf 127008023060679)) (lf 131407411962059) (lf 1053925884748972056)))) (node (node (node (node (lf 1204357) (lf 864790088797028363) (lf 1204357) (lf 1204357)) (node (lf 10847144907794593103878) (lf 963872580610654266) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 44535120437257) (lf 7453250302382673575962) (lf 44535120437257) (lf 44535120437257)) (lf 61030076833871)) (node (node (lf 1187975) (lf 126450682920967) (lf 1187975) (lf 1187975)) (node (lf 7449468971) (lf 8486511190180933402696) (lf 7449468971) (lf 7449468971)) (node (lf 123709085573321) (lf 936857580050448454) (lf 123709085573321) (lf 123709085573321)) (lf 16040845503)) (node (node (lf 10268893331) (lf 7896044216647034552344) (lf 10268893331) (lf 10268893331)) (node (lf 104465954128022) (lf 9150612001129799385178) (lf 104465954128022) (lf 104465954128022)) (lf 122060489179290) (lf 3440941)) (node (node (lf 12819095707) (lf 8486466138791496826924) (lf 12819095707) (lf 12819095707)) (node (lf 9445602264933595545760) (lf 999900281473581064) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 130307497681093) (lf 3457387))) (node (node (node (lf 4630683653) (lf 1080962874132037643) (lf 4630683653) (lf 4630683653)) (node (lf 101166882275492) (lf 9150566947541339553850) (lf 101166882275492) (lf 101166882275492)) (node (lf 114362699776136) (lf 765702103586127908) (lf 114362699776136) (lf 114362699776136)) (lf 8855513644349823500462)) (node (node (lf 3288473609) (lf 1080981567373705302) (lf 3288473609) (lf 3288473609)) (node (lf 62126769446957) (lf 1026938369496236108) (lf 62126769446957) (lf 62126769446957)) (lf 1761491) (lf 3187075)) (node (node (lf 10330573011789929414664) (lf 1026904284635693080) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 34638576050203) (lf 9150666047623862812768) (lf 34638576050203) (lf 34638576050203)) (lf 15101321375) (lf 3350935)) (node (node (lf 12953329817) (lf 8043645206227906461748) (lf 12953329817) (lf 12953329817)) (node (lf 15235342531) (lf 936823496263729160) (lf 15235342531) (lf 15235342531)) (lf 108203214755541699262988326) (lf 3408249))) (node (node (node (lf 319495) (lf 900825487650652224) (lf 319495) (lf 319495)) (node (lf 129205167055019) (lf 1116998268757835840) (lf 129205167055019) (lf 129205167055019)) (node (lf 5167996941) (lf 101166478983210) (lf 5167996941) (lf 5167996941)) (lf 1153054011731837104)) (node (node (lf 5570207763) (lf 1053965465221333003) (lf 5570207763) (lf 5570207763)) (node (lf 1466419) (lf 1053967664244621388) (lf 1466419) (lf 1466419)) (lf 52232775720983) (lf 3162383)) (node (node (lf 12550627475) (lf 8486511163792654336024) (lf 12550627475) (lf 12550627475)) (node (lf 1548475) (lf 666607517547266056) (lf 1548475) (lf 1548475)) (lf 141302345375905) (lf 3457353)) (node (node (lf 12013838499) (lf 1053941275965358132) (lf 12013838499) (lf 12013838499)) (node (lf 1026930679425286276) (lf 76972793987084) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 66528037642313) (lf 837753102634795032))) (node (node (node (lf 352267) (lf 109960223096904) (lf 352267) (lf 352267)) (node (lf 97318390292645) (lf 1080973869248512072) (lf 97318390292645) (lf 97318390292645)) (node (lf 13893198023) (lf 108864000032838) (lf 13893198023) (lf 13893198023)) (lf 8121147479)) (node (node (lf 12147925139) (lf 1080990361923141643) (lf 12147925139) (lf 12147925139)) (node (lf 169328347742228) (lf 8486511197877514797142) (lf 169328347742228) (lf 169328347742228)) (lf 48934106505241) (lf 3195163)) (node (node (lf 103364831641740) (lf 900814488574951468) (lf 103364831641740) (lf 103364831641740)) (node (lf 12819325087) (lf 7305649318299359805448) (lf 12819325087) (lf 12819325087)) (lf 15369789603) (lf 3342687)) (node (node (lf 10773348923200854310916) (lf 9150593965840568942644) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8486430125394151096454) (lf 7453250300183650320406) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1071986469458690250) (lf 837764092583575563))))) (node (node (node (node (node (lf 155653) (lf 963864884028997643) (lf 155653) (lf 155653)) (node (lf 125906229436579) (lf 8043645209526441345082) (lf 125906229436579) (lf 125906229436579)) (node (lf 44535120453701) (lf 891795195497594902) (lf 44535120453701) (lf 44535120453701)) (lf 16175177963)) (node (node (lf 9731940485) (lf 1008916276754251848) (lf 9731940485) (lf 9731940485)) (node (lf 130304007577741) (lf 8486466154184659615816) (lf 130304007577741) (lf 130304007577741)) (node (lf 16040845519) (lf 122058139484248) (lf 16040845519) (lf 16040845519)) (lf 206716307161176)) (node (node (lf 10268876933) (lf 7379472332187444281368) (lf 10268876933) (lf 10268876933)) (node (lf 12819308723) (lf 8855464093750886432854) (lf 12819308723) (lf 12819308723)) (lf 66526426767385) (lf 3326245)) (node (node (lf 6375612447) (lf 8633977040986658373676) (lf 6375612447) (lf 6375612447)) (node (lf 1564831) (lf 7305676339897124077576) (lf 1564831) (lf 1564831)) (lf 15772442787) (lf 3391845))) (node (node (node (lf 1597575) (lf 98961147199499) (lf 1597575) (lf 1597575)) (node (lf 15503581351) (lf 1053944574500241466) (lf 15503581351) (lf 15503581351)) (node (lf 48933703852041) (lf 747685504979615776) (lf 48933703852041) (lf 48933703852041)) (lf 16175194347)) (node (node (lf 1433735) (lf 131950455947340) (lf 1433735) (lf 1433735)) (node (lf 11879702695) (lf 8634103157169387765832) (lf 11879702695) (lf 11879702695)) (node (lf 132506252353681) (lf 999907975907491910) (lf 132506252353681) (lf 132506252353681)) (lf 15973728446)) (node (node (lf 7895918115861830975622) (lf 900803493458673688) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1515701) (lf 9150639022727563657306) (lf 1515701) (lf 1515701)) (lf 191321466421324) (lf 3391797)) (node (node (lf 1318945) (lf 8855419034664868462636) (lf 1318945) (lf 1318945)) (node (lf 5033730115) (lf 882780299661443080) (lf 5033730115) (lf 5033730115)) (lf 125909249589412) (lf 3375473))) (node (node (node (lf 13221568645) (lf 102259682131975) (lf 13221568645) (lf 13221568645)) (node (lf 1400875) (lf 9150593969139103825978) (lf 1400875) (lf 1400875)) (node (lf 129207314768067) (lf 891802892078989348) (lf 129207314768067) (lf 129207314768067)) (lf 62129454063665)) (node (node (lf 9731940489) (lf 1035947767908483083) (lf 9731940489) (lf 9731940489)) (node (lf 16174686383) (lf 1026940568519524428) (lf 16174686383) (lf 16174686383)) (lf 14430134467) (lf 3449251)) (node (node (lf 101715631349909) (lf 8412679151501408124952) (lf 101715631349909) (lf 101715631349909)) (node (lf 105016045559979) (lf 9150666049822886068324) (lf 105016045559979) (lf 105016045559979)) (lf 14967038111) (lf 3522881)) (node (node (lf 106113677861009) (lf 8043681235024925491252) (lf 106113677861009) (lf 106113677861009)) (node (lf 55530236715075) (lf 1071931485487693832) (lf 55530236715075) (lf 55530236715075)) (lf 130857387475110) (lf 3539321))) (node (node (node (lf 1630343) (lf 981890280943468608) (lf 1630343) (lf 1630343)) (node (lf 1053944578930204834) (lf 8634058116775067467840) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 5436465223) (lf 101166881636400) (lf 5436465223) (lf 5436465223)) (lf 974947)) (node (node (lf 14161191059) (lf 1035953267681312868) (lf 14161191059) (lf 14161191059)) (node (lf 1482931) (lf 1117019159478976588) (lf 1482931) (lf 1482931)) (lf 103367511432038939215052822) (lf 3326223)) (node (node (lf 10805797005) (lf 8855473066865280729112) (lf 10805797005) (lf 10805797005)) (node (lf 1548469) (lf 7305586267904576503816) (lf 1548469) (lf 1548469)) (lf 1859683) (lf 3490125)) (node (node (lf 12013887651) (lf 8486466143189543338036) (lf 12013887651) (lf 12013887651)) (node (lf 56630687948871) (lf 891794095985967124) (lf 56630687948871) (lf 56630687948871)) (lf 1630363545429098570) (lf 963853892201398296)))) (node (node (node (node (lf 286731) (lf 1035922481355735084) (lf 286731) (lf 286731)) (node (lf 12148056197) (lf 7896107285733515526202) (lf 12148056197) (lf 12148056197)) (node (lf 48933703852103) (lf 82470352125974) (lf 48933703852103) (lf 48933703852103)) (lf 16175177901)) (node (node (lf 139275) (lf 1035937874518523976) (lf 139275) (lf 139275)) (node (lf 8707655931444491223180) (lf 8265123239698251857992) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 62127843418185) (lf 7674737355146901635140) (lf 62127843418185) (lf 62127843418185)) (lf 2105581)) (node (node (lf 12147925125) (lf 8412490000317058220056) (lf 12147925125) (lf 12147925125)) (node (lf 12819308695) (lf 8486511200076538052698) (lf 12819308695) (lf 12819308695)) (lf 12765570287405265141786) (lf 3260711)) (node (node (lf 6375596055) (lf 1008900880974053420) (lf 6375596055) (lf 6375596055)) (node (lf 175926222913568) (lf 7305703361494888349704) (lf 175926222913568) (lf 175926222913568)) (lf 55531981545509) (lf 3359079))) (node (node (node (lf 873787397950718084) (lf 981883680853491723) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 11879637157) (lf 8265105217603160948794) (lf 11879637157) (lf 11879637157)) (node (lf 99135754527527676485861384) (lf 101165808025632) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 16175194319)) (node (node (lf 1695919) (lf 981902372551442439) (lf 1695919) (lf 1695919)) (node (lf 12819226795) (lf 8855473093253559795784) (lf 12819226795) (lf 12819226795)) (node (lf 1080987069898670224) (lf 122052770775128) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 2105537)) (node (node (lf 48929945346069) (lf 8486403077401597247512) (lf 48929945346069) (lf 48929945346069)) (node (lf 1515673) (lf 8855464099248444571744) (lf 1515673) (lf 1515673)) (lf 53332690001951) (lf 3522869)) (node (node (lf 53330676293649) (lf 9150593961442522431532) (lf 53330676293649) (lf 53330676293649)) (node (lf 6644359235) (lf 891787498916200456) (lf 6644359235) (lf 6644359235)) (lf 57731273482311) (lf 3482023))) (node (node (node (lf 11074183301) (lf 1008908577555300359) (lf 11074183301) (lf 11074183301)) (node (lf 96218878664867) (lf 8043681241621995257920) (lf 96218878664867) (lf 96218878664867)) (node (lf 128657491845314) (lf 101166210678822) (lf 128657491845314) (lf 128657491845314)) (lf 132507192107217)) (node (node (lf 10805715081) (lf 1117012563415990362) (lf 10805715081) (lf 10805715081)) (node (lf 16174686381) (lf 1117012562409111628) (lf 16174686381) (lf 16174686381)) (lf 14161584277) (lf 3178761)) (node (node (lf 828746454143238280) (lf 9150548914451132366872) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 855787295844221082) (lf 630578720528236552) (lf 855787295844221082) (lf 855787295844221082)) (lf 6510288929) (lf 3342661)) (node (node (lf 2617548835) (lf 8855337974269622157364) (lf 2617548835) (lf 2617548835)) (node (lf 13490495683) (lf 738667311682322444) (lf 13490495683) (lf 13490495683)) (lf 57731273498697) (lf 3383707))) (node (node (node (lf 13490004101) (lf 1026926274868150283) (lf 13490004101) (lf 13490004101)) (node (lf 26941055131661) (lf 9150593972437638709312) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449731147) (lf 96764003287088) (lf 7449731147) (lf 7449731147)) (lf 679987)) (node (node (lf 12013756563) (lf 1080989262411497479) (lf 12013756563) (lf 12013756563)) (node (lf 1466515) (lf 8265123247394833252438) (lf 1466515) (lf 1466515)) (lf 118211594469526) (lf 3162391)) (node (node (lf 10805747853) (lf 8264952087519248678956) (lf 10805747853) (lf 10805747853)) (node (lf 35738356244511) (lf 7305604282303086018568) (lf 35738356244511) (lf 35738356244511)) (lf 7181492323) (lf 3359063)) (node (node (lf 29140078338083) (lf 8634058110177997701172) (lf 29140078338083) (lf 29140078338083)) (node (lf 127007083520195) (lf 81370840498196) (lf 127007083520195) (lf 127007083520195)) (lf 13355938164155175485482) (lf 1026904286984699928)))) (node (node (node (node (lf 548899) (lf 1116987274648551468) (lf 548899) (lf 548899)) (node (lf 8412526040113556504708) (lf 8486403096093294919738) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 48933166964745) (lf 7453232287984164061210) (lf 48933166964745) (lf 48933166964745)) (lf 62129856929895)) (node (node (lf 647179) (lf 117656804573260) (lf 647179) (lf 647179)) (node (lf 3288719399) (lf 8855419050058031251528) (lf 3288719399) (lf 3288719399)) (node (lf 101553310987325458780586000) (lf 107759119564868) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 17248936159)) (node (node (lf 10256524826167014998022) (lf 8264952076524132401176) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12013854871) (lf 8486529214475047567450) (lf 12013854871) (lf 12013854871)) (lf 120410684874907) (lf 3244331)) (node (node (lf 12819112095) (lf 1116987273641558060) (lf 12819112095) (lf 12819112095)) (node (lf 141300197695649) (lf 891813890416492552) (lf 141300197695649) (lf 141300197695649)) (lf 13134550210374361710628) (lf 3359083))) (node (node (node (lf 1409392645) (lf 1035926879402246196) (lf 1409392645) (lf 1409392645)) (node (lf 12416589989) (lf 8486484160886587736122) (lf 12416589989) (lf 12416589989)) (node (lf 936859236700815496) (lf 999887084515426336) (lf 936859236700815496) (lf 936859236700815496)) (lf 16040943791)) (node (node (lf 3288473613) (lf 1035945571099918422) (lf 3288473613) (lf 3288473613)) (node (lf 16040583343) (lf 9150666034429723279432) (lf 16040583343) (lf 16040583343)) (lf 6107619411) (lf 17248952513)) (node (node (lf 18143619751945) (lf 963853888912982040) (lf 18143619751945) (lf 18143619751945)) (node (lf 16711622837) (lf 9150621011627589025888) (lf 16711622837) (lf 16711622837)) (lf 15101321431) (lf 3473723)) (node (node (lf 15100813471) (lf 8264979113515059462196) (lf 15100813471) (lf 15100813471)) (node (lf 15235326147) (lf 909801897425715208) (lf 15235326147) (lf 15235326147)) (lf 61029808136231) (lf 3539315))) (node (node (node (lf 1105927) (lf 1035930175722176523) (lf 1105927) (lf 1105927)) (node (lf 129204227498147) (lf 1008911876090331200) (lf 129204227498147) (lf 129204227498147)) (node (lf 44535388921869) (lf 91266445148198) (lf 44535388921869) (lf 44535388921869)) (lf 132507057660081)) (node (node (lf 14027071633) (lf 1035951068658057312) (lf 14027071633) (lf 14027071633)) (node (lf 16174686353) (lf 1080987063388209228) (lf 16174686353) (lf 16174686353)) (lf 1605780) (lf 3178765)) (node (node (lf 10404368998033136959498) (lf 8855419023669752184856) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 12953559227) (lf 828743704423596040) (lf 12953559227) (lf 12953559227)) (lf 141302345490641) (lf 3293511)) (node (node (lf 3422871587) (lf 1008905279020564532) (lf 3422871587) (lf 3422871587)) (node (lf 13490495621) (lf 792710507210866700) (lf 13490495621) (lf 13490495621)) (lf 66528037642341) (lf 126452897726475))) (node (node (node (lf 7379382255801213173892) (lf 1080969472745799744) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1351106279510458380) (lf 1026930672914759752) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 14027448519) (lf 936857586492899398) (lf 14027448519) (lf 14027448519)) (lf 1728691)) (node (node (lf 29138736029701) (lf 1053968765702455398) (lf 29138736029701) (lf 29138736029701)) (node (lf 169328347856932) (lf 8855419057754612645974) (lf 169328347856932) (lf 169328347856932)) (lf 66526963769431) (lf 3293463)) (node (node (lf 103364831690900) (lf 8264979109117012951084) (lf 103364831690900) (lf 103364831690900)) (node (lf 1581247) (lf 7305631303900850290696) (lf 1581247) (lf 1581247)) (lf 15504023779) (lf 3539291)) (node (node (lf 55528894341157) (lf 8486511179185817124916) (lf 55528894341157) (lf 55528894341157)) (node (lf 127008023044291) (lf 720658409657204758) (lf 127008023044291) (lf 127008023044291)) (lf 131407411962027) (lf 1080947482513244184)))) (node (node (node (node (lf 1335429) (lf 900818890580885556) (lf 1335429) (lf 1335429)) (node (lf 1324114368157466630) (lf 981886979388571706) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 57730333745221) (lf 7674611231267590848538) (lf 57730333745221) (lf 57730333745221)) (lf 61030076833839)) (node (node (lf 1302673) (lf 126452897726540) (lf 1302673) (lf 1302673)) (node (lf 4228243495) (lf 8634085142770878251080) (lf 4228243495) (lf 4228243495)) (node (lf 132505178595529) (lf 936857581124190278) (lf 132505178595529) (lf 132505178595529)) (lf 17181819102)) (node (node (lf 10671562903) (lf 8043618169236979400728) (lf 10671562903) (lf 10671562903)) (node (lf 101167016493206) (lf 8634112174264247173210) (lf 101167016493206) (lf 101167016493206)) (lf 120410617757850) (lf 3457325)) (node (node (lf 14966579355) (lf 8265123224305089069100) (lf 14966579355) (lf 14966579355)) (node (lf 9445602264933595480224) (lf 101164197412872) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 125909316706469) (lf 3506539))) (node (node (node (lf 4630814725) (lf 1116991672695062580) (lf 4630814725) (lf 4630814725)) (node (lf 96768164659336) (lf 8412724206189379584058) (lf 96768164659336) (lf 96768164659336)) (node (lf 1663051) (lf 792723700276658212) (lf 1663051) (lf 1663051)) (lf 1974385)) (node (node (lf 5435957257) (lf 1117010364392734806) (lf 5435957257) (lf 5435957257)) (node (lf 62126769446929) (lf 1035945568885194828) (lf 62126769446929) (lf 62126769446929)) (lf 1794259) (lf 3195139)) (node (node (lf 10330573015638421454856) (lf 1053925882802569240) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 1414164371814629418) (lf 8855473108646722584676) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 14967070935) (lf 3375425)) (node (node (lf 15100813465) (lf 8265006135112823734324) (lf 15100813465) (lf 15100813465)) (node (lf 14161633475) (lf 999873890375893000) (lf 14161633475) (lf 14161633475)) (lf 131407143526599) (lf 3424633))) (node (node (node (lf 581639) (lf 105562176585792) (lf 581639) (lf 581639)) (node (lf 129205167022243) (lf 8043744292016778559552) (lf 129205167022243) (lf 129205167022243)) (node (lf 5436448837) (lf 101166479114282) (lf 5436448837) (lf 5436448837)) (lf 1085498367919390896)) (node (node (lf 1812127763) (lf 1080987064931844192) (lf 1812127763) (lf 1812127763)) (node (lf 3959857203) (lf 1080989262411497548) (lf 3959857203) (lf 3959857203)) (lf 48934106488855) (lf 3211535)) (node (node (lf 14698111123) (lf 8634085116382599184408) (lf 14698111123) (lf 14698111123)) (node (lf 12953559221) (lf 8191020976244990836744) (lf 12953559221) (lf 12953559221)) (lf 140752589668560) (lf 3490121)) (node (node (lf 15235063971) (lf 1080962874132234292) (lf 15235063971) (lf 15235063971)) (node (lf 1630279) (lf 828744804740546580) (lf 1630279) (lf 1630279)) (lf 13282160193960349040712) (lf 864774700399067160))) (node (node (node (lf 614411) (lf 963880277192015879) (lf 614411) (lf 614411)) (node (lf 103915728511147) (lf 1117002666804346952) (lf 103915728511147) (lf 103915728511147)) (node (lf 14966972619) (lf 111063023157322) (lf 14966972619) (lf 14966972619)) (lf 7986798679)) (node (node (lf 1220755) (lf 1117019160485757030) (lf 1220755) (lf 1220755)) (node (lf 103916265447573) (lf 8634085150467459645526) (lf 103916265447573) (lf 103916265447573)) (lf 66526426882073) (lf 3244321)) (node (node (lf 1302559) (lf 7896107278036934131756) (lf 1302559) (lf 1302559)) (node (lf 1564859) (lf 738665111585325064) (lf 1564859) (lf 1564859)) (lf 15772475619) (lf 3440993)) (node (node (lf 11611185315) (lf 8855464075059188760628) (lf 11611185315) (lf 11611185315)) (node (lf 8486466154191170060422) (lf 792716003695263766) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 1071986469458690218) (lf 864785690750451723))))) (node (node (node (node (node (lf 286725) (lf 981879282806915083) (lf 286725) (lf 286725)) (node (lf 12148121765) (lf 8265006138411358617658) (lf 12148121765) (lf 12148121765)) (node (lf 48933166964805) (lf 8191246163922941165590) (lf 48933166964805) (lf 48933166964805)) (lf 15906726117)) (node (node (lf 11611021453) (lf 1026930672914726919) (lf 11611021453) (lf 11611021453)) (node (lf 130303739076749) (lf 8634040106774604464200) (lf 130303739076749) (lf 130303739076749)) (node (lf 8781650092566125297862) (lf 12348883032) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 206716307046488)) (node (node (lf 12147957909) (lf 774702703892070424) (lf 12147957909) (lf 12147957909)) (node (lf 12416606375) (lf 8855473100950141190230) (lf 12416606375) (lf 12416606375)) (lf 1794139) (lf 3162407)) (node (node (lf 2080595991) (lf 9150485875051465343020) (lf 2080595991) (lf 2080595991)) (node (lf 35738356162593) (lf 7674611221371986198536) (lf 35738356162593) (lf 35738356162593)) (lf 8634112179769926238370) (lf 3424613))) (node (node (node (lf 1335443) (lf 963869285364187188) (lf 1335443) (lf 1335443)) (node (lf 1892519) (lf 1080966172667117626) (lf 1892519) (lf 1892519)) (node (lf 57729796874249) (lf 7674611234566125731872) (lf 57729796874249) (lf 57729796874249)) (lf 132507192090831)) (node (node (lf 1695879) (lf 136347495530503) (lf 1695879) (lf 1695879)) (node (lf 12819243183) (lf 8855464086054305038408) (lf 12819243183) (lf 12819243183)) (node (lf 1080987069898670280) (lf 1071965570348154950) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 2105593)) (node (node (lf 1253401) (lf 7896107267041817853976) (lf 1253401) (lf 1253401)) (node (lf 12416622745) (lf 9150666044325327929434) (lf 12416622745) (lf 12416622745)) (lf 1826911) (lf 3424565)) (node (node (lf 53330676293663) (lf 9150566939844758159404) (lf 53330676293663) (lf 53330676293663)) (node (lf 5570601027) (lf 882780300735184904) (lf 5570601027) (lf 5570601027)) (lf 1062975421309026468) (lf 3408241))) (node (node (node (lf 10000375941) (lf 102263641702458) (lf 10000375941) (lf 10000375941)) (node (lf 58827831877675) (lf 8855464078357723643962) (lf 58827831877675) (lf 58827831877675)) (node (lf 119860593516738) (lf 90166933520420) (lf 119860593516738) (lf 119860593516738)) (lf 1657386792662138960)) (node (node (lf 10805715085) (lf 1053962168632688730) (lf 10805715085) (lf 10805715085)) (node (lf 132504104607919) (lf 1035947767908483148) (lf 132504104607919) (lf 132504104607919)) (lf 14430134419) (lf 3482023)) (node (node (lf 101715094446217) (lf 8486466127796380549144) (lf 101715094446217) (lf 101715094446217)) (node (lf 103916399583387) (lf 9150666050922397696102) (lf 103916399583387) (lf 103916399583387)) (lf 8265145767599913156766) (lf 3547567)) (node (node (lf 123705863905425) (lf 8265042163909842763828) (lf 123705863905425) (lf 123705863905425)) (node (lf 55530505150531) (lf 7453178237092054122508) (lf 55530505150531) (lf 55530505150531)) (lf 1071983720075411622) (lf 3187075))) (node (node (node (lf 1122313) (lf 1008911878707740736) (lf 1122313) (lf 1122313)) (node (lf 1053944579064422562) (lf 9150566950839874437184) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 7449747535) (lf 101166881767472) (lf 7449747535) (lf 7449747535)) (lf 974899)) (node (node (lf 10403111059) (lf 1035953265466703883) (lf 10403111059) (lf 10403111059)) (node (lf 12550840499) (lf 1080992560946430028) (lf 12550840499) (lf 12550840499)) (lf 122609976533143) (lf 3178773)) (node (node (lf 12684894363) (lf 7379508371979579588652) (lf 12684894363) (lf 12684894363)) (node (lf 1548461) (lf 675614716802023432) (lf 1548461) (lf 1548461)) (lf 6913040483) (lf 3178833)) (node (node (lf 15235113123) (lf 8265123228703135580212) (lf 15235113123) (lf 15235113123)) (node (lf 98531217785703672605851654) (lf 891794097059708948) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1630363545429098538) (lf 981868287690473479)))) (node (node (node (node (lf 548875) (lf 1035922479140667403) (lf 548875) (lf 548875)) (node (lf 15369281669) (lf 8043681238323460374586) (lf 15369281669) (lf 15369281669)) (node (lf 57729796874311) (lf 999881587628425238) (lf 57729796874311) (lf 57729796874311)) (lf 15906676909)) (node (node (lf 253969) (lf 1053952273028038728) (lf 253969) (lf 253969)) (node (lf 8707709976289488486540) (lf 8412697192288196706376) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 62128917192781) (lf 891820484265033796) (lf 62128917192781) (lf 62128917192781)) (lf 2105533)) (node (node (lf 1237015) (lf 7379508360984463310872) (lf 1237015) (lf 1237015)) (node (lf 12416508055) (lf 8634085152666482901082) (lf 12416508055) (lf 12416508055)) (lf 122610245066955) (lf 3309863)) (node (node (lf 6375858207) (lf 1026915279751970860) (lf 6375858207) (lf 6375858207)) (node (lf 106115691389089) (lf 792708307113869320) (lf 106115691389089) (lf 106115691389089)) (lf 57731139018789) (lf 3457383))) (node (node (node (lf 872488965) (lf 1008905281637974068) (lf 872488965) (lf 872488965)) (node (lf 12416508069) (lf 8855401027962940342330) (lf 12416508069) (lf 12416508069)) (node (lf 114912455614661) (lf 891800693055733792) (lf 114912455614661) (lf 114912455614661)) (lf 16175194287)) (node (node (lf 927837191354318982) (lf 981902375571374166) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 16040452267) (lf 9150620998433449492552) (lf 16040452267) (lf 16040452267)) (node (lf 8855446076609906933904) (lf 130849266532440) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 17249018097)) (node (node (lf 18143619768329) (lf 8633977029991542095896) (lf 18143619768329) (lf 18143619768329)) (node (lf 2039993) (lf 9150612004428334268512) (lf 2039993) (lf 2039993)) (lf 12913153249393488019486) (lf 3359035)) (node (node (lf 10625756950164884619280) (lf 7379535397975390371892) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 13356277955) (lf 8191246156226359771144) (lf 13356277955) (lf 13356277955)) (lf 61029942616135) (lf 3539313))) (node (node (node (lf 13221666949) (lf 1008908580172857402) (lf 13221666949) (lf 13221666949)) (node (lf 102816082665643) (lf 8412616123096857378880) (lf 102816082665643) (lf 102816082665643)) (node (lf 1053962173398212802) (lf 891803991590617126) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 132507192107185)) (node (node (lf 11879456905) (lf 1117012562409111563) (lf 11879456905) (lf 11879456905)) (node (lf 132503030833297) (lf 1026943867054456908) (lf 132503030833297) (lf 132503030833297)) (lf 1720516) (lf 3211529)) (node (node (lf 828750302635278472) (lf 8265123213309972791320) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 855787295844155546) (lf 630578721601978376) (lf 855787295844155546) (lf 855787295844155546)) (lf 6510223393) (lf 3162439)) (node (node (lf 2885984291) (lf 9150485879449511854132) (lf 2885984291) (lf 2885984291)) (node (lf 125907571876035) (lf 765688908372852748) (lf 125907571876035) (lf 125907571876035)) (lf 66528037642343) (lf 83571943604235))) (node (node (node (lf 10268844169) (lf 1035933476472012864) (lf 10268844169) (lf 10268844169)) (node (lf 24741897609229) (lf 963880277192048712) (lf 24741897609229) (lf 24741897609229)) (node (lf 6375989319) (lf 104465953521726) (lf 6375989319) (lf 6375989319)) (lf 1666396739890462770)) (node (node (lf 14161240211) (lf 1080989263955099748) (lf 14161240211) (lf 14161240211)) (node (lf 12550824099) (lf 8412697199984778100822) (lf 12550824099) (lf 12550824099)) (lf 122060220711062) (lf 3211543)) (node (node (lf 12684894357) (lf 7379535393577343860780) (lf 12684894357) (lf 12684894357)) (node (lf 1432179320012783646) (lf 693629115311538184) (lf 1432179320012783646) (lf 1432179320012783646)) (lf 6913024067) (lf 3424599)) (node (node (lf 55528357404707) (lf 8855419039062914973748) (lf 55528357404707) (lf 55528357404707)) (node (lf 118211393167559) (lf 7305604289999667413014) (lf 118211393167559) (lf 118211393167559)) (lf 131407546245323) (lf 1026904284635267083)))) (node (node (node (node (lf 77978150488493595035746308) (lf 837768490630152203) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1368103) (lf 8855337977568157040698) (lf 1368103) (lf 1368103)) (node (lf 57729259986953) (lf 7231889373497756303386) (lf 57729259986953) (lf 57729259986953)) (lf 62129856897103)) (node (node (lf 385055) (lf 125353386082380) (lf 385055) (lf 385055)) (node (lf 7449485359) (lf 9150566955237920948296) (lf 7449485359) (lf 7449485359)) (node (lf 101553901283135817486237712) (lf 909835982286176326) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 17248936127)) (node (node (lf 84023517438318590189256710) (lf 7379535382582227583000) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12819161239) (lf 8634103167064992415834) (lf 12819161239) (lf 12819161239)) (lf 122060489244874) (lf 3375405)) (node (node (lf 14966595743) (lf 8043744281021662281772) (lf 14966595743) (lf 14966595743)) (node (lf 7121298999747529801888) (lf 936849886690279432) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 1603336999258325028) (lf 3391851))) (node (node (node (lf 2483134469) (lf 1035926877187244043) (lf 2483134469) (lf 2483134469)) (node (lf 11879620745) (lf 8634058113476532584506) (lf 11879620745) (lf 11879620745)) (node (lf 110514207752328) (lf 87967910264864) (lf 110514207752328) (lf 110514207752328)) (lf 16040911055)) (node (node (lf 5435957261) (lf 1035945568885194763) (lf 5435957261) (lf 5435957261)) (node (lf 1450033) (lf 981902372551442508) (lf 1450033) (lf 1450033)) (lf 5839151171) (lf 17248821441)) (node (node (lf 48929945329673) (lf 981868287690899480) (lf 48929945329673) (lf 48929945329673)) (node (lf 16711622809) (lf 8855491120846208843872) (lf 16711622809) (lf 16711622809)) (lf 123710025162911) (lf 3522875)) (node (node (lf 123705863954585) (lf 7379562419573154644020) (lf 123705863954585) (lf 123705863954585)) (node (lf 13624729795) (lf 909801898499457032) (lf 13624729795) (lf 13624729795)) (lf 108203214782563847118798918) (lf 3252619))) (node (node (node (lf 73735) (lf 1053944574500093963) (lf 73735) (lf 73735)) (node (lf 129205167038635) (lf 1026926274868248640) (lf 129205167038635) (lf 129205167038635)) (node (lf 5167996997) (lf 792726998811541546) (lf 5167996997) (lf 5167996997)) (lf 141303419117745)) (node (node (lf 14027202705) (lf 1035951066443415563) (lf 14027202705) (lf 14027202705)) (node (lf 132504104607889) (lf 1117015860944044108) (lf 132504104607889) (lf 132504104607889)) (lf 1761367) (lf 3244301)) (node (node (lf 12550660251) (lf 9150566928849641881624) (lf 12550660251) (lf 12550660251)) (node (lf 12685107381) (lf 7305577260705321746440) (lf 12685107381) (lf 12685107381)) (lf 123710025113761) (lf 3342663)) (node (node (lf 11208532131) (lf 1026919677798481972) (lf 11208532131) (lf 11208532131)) (node (lf 125907571875973) (lf 101164465717260) (lf 125907571875973) (lf 125907571875973)) (lf 62129454227529) (lf 774702707851493400))) (node (node (node (lf 106507) (lf 1080969471201902603) (lf 106507) (lf 106507)) (node (lf 1351104630041640972) (lf 1035937872303718472) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 14966989007) (lf 108863999901766) (lf 14966989007) (lf 14966989007)) (lf 15168323762)) (node (node (lf 1243006692703223812) (lf 1053968763756265483) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 169328347856916) (lf 9150566962934502342742) (lf 169328347856916) (lf 169328347856916)) (lf 53332287348761) (lf 3326231)) (node (node (lf 103364831690892) (lf 7379562415175108132908) (lf 103364831690892) (lf 103364831690892)) (node (lf 12953575599) (lf 720650713075810312) (lf 12953575599) (lf 12953575599)) (lf 15772459235) (lf 3342685)) (node (node (lf 55528894275589) (lf 8634085131775761973300) (lf 55528894275589) (lf 55528894275589)) (node (lf 127008023109831) (lf 720658410730946582) (lf 127008023109831) (lf 127008023109831)) (lf 131407411765419) (lf 1116976279532273688)))) (node (node (node (node (lf 1597573) (lf 900818886352863243) (lf 1597573) (lf 1597573)) (node (lf 1368227) (lf 1008908577555447866) (lf 1368227) (lf 1368227)) (node (lf 48933166948361) (lf 765696606027989018) (lf 48933166948361) (lf 48933166948361)) (lf 110620845065368920025317422)) (node (node (lf 1433745) (lf 126450682920971) (lf 1433745) (lf 1433745)) (node (lf 7449468967) (lf 8855446071655795523656) (lf 7449468967) (lf 7449468967)) (node (lf 132506252353737) (lf 999907975236354118) (lf 132506252353737) (lf 132506252353737)) (lf 17181819070)) (node (node (lf 14429659287) (lf 8264979098121896673304) (lf 14429659287) (lf 14429659287)) (node (lf 104465954029718) (lf 8855473103149164445786) (lf 104465954029718) (lf 104465954029718)) (lf 794715) (lf 3522861)) (node (node (lf 12819095703) (lf 8412697176895033917484) (lf 12819095703) (lf 12819095703)) (node (lf 9445602264933327044768) (lf 7305766411889671651336) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 130307497435301) (lf 3539307))) (node (node (node (lf 9463472261) (lf 1116991671687872523) (lf 9463472261) (lf 9463472261)) (node (lf 101166211170440) (lf 8486511182484352008250) (lf 101166211170440) (lf 101166211170440)) (node (lf 58829979623499) (lf 792723701350400036) (lf 58829979623499) (lf 58829979623499)) (lf 62129856913489)) (node (node (lf 3288604689) (lf 1026940570868416602) (lf 3288604689) (lf 3288604689)) (node (lf 11216124826914795126800) (lf 1080981565829988428) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 1728707) (lf 3227907)) (node (node (lf 10330573015638421438472) (lf 1116976278525280280) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 1414164371814629402) (lf 9150621013826612281444) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 14967070927) (lf 3408193)) (node (node (lf 12953329809) (lf 8412580087702768582708) (lf 12953329809) (lf 12953329809)) (node (lf 15235375299) (lf 74773770731528) (lf 15235375299) (lf 15235375299)) (lf 130857387704518) (lf 3449251))) (node (node (node (lf 1122439) (lf 105558217064459) (lf 1122439) (lf 1122439)) (node (lf 837765199746654370) (lf 8265123235300205346880) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 5436448781) (lf 882798992432857130) (lf 5436448781) (lf 5436448781)) (lf 9445818464107209818288)) (node (node (lf 10134659219) (lf 1117015860944044039) (lf 10134659219) (lf 10134659219)) (node (lf 3557187603) (lf 1117018059967332428) (lf 3557187603) (lf 3557187603)) (lf 52232641372183) (lf 3244303)) (node (node (lf 14698373275) (lf 8855446045267516456984) (lf 14698373275) (lf 14698373275)) (node (lf 12953559213) (lf 666607518621007880) (lf 12953559213) (lf 12953559213)) (lf 140752589668512) (lf 3244363)) (node (node (lf 11476983971) (lf 1116991671688069172) (lf 11476983971) (lf 11476983971)) (node (lf 47834058006599) (lf 675621313871790100) (lf 47834058006599) (lf 47834058006599)) (lf 13282196226605860044872) (lf 864774695634010123))) (node (node (node (lf 1155085) (lf 963880280480464968) (lf 1155085) (lf 1155085)) (node (lf 97318390292621) (lf 8043744296414825070664) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040714443) (lf 111063023288394) (lf 16040714443) (lf 16040714443)) (lf 2039929)) (node (node (lf 10268876933) (lf 1080992562489983082) (lf 10268876933) (lf 10268876933)) (node (lf 846777897163571364) (lf 8855446079352376918102) (lf 846777897163571364) (lf 846777897163571364)) (lf 66526963769417) (lf 3178789)) (node (node (lf 2214846491) (lf 8043681230626878980140) (lf 2214846491) (lf 2214846491)) (node (lf 12819325103) (lf 7305658325498614562824) (lf 12819325103) (lf 12819325103)) (lf 15504007363) (lf 3490145)) (node (node (lf 12148056227) (lf 8855473082258443518004) (lf 12148056227) (lf 12148056227)) (node (lf 8486466157489772093574) (lf 101165136805910) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 1071986469458493610) (lf 900814492534374444))))) (node (node (node (node (node (lf 548869) (lf 1008900880973791243) (lf 548869) (lf 548869)) (node (lf 11611185285) (lf 8855301948771138011194) (lf 11611185285) (lf 11611185285)) (node (lf 57729259987013) (lf 891795196571336726) (lf 57729259987013) (lf 57729259987013)) (lf 15906726061)) (node (node (lf 11610988677) (lf 1026930675263766600) (lf 11610988677) (lf 11610988677)) (node (lf 6936768500368374268044) (lf 8855401035659521736776) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1712209) (lf 130854232637528) (lf 1712209) (lf 1712209)) (lf 2097401)) (node (node (lf 1220741) (lf 8043555118842196099096) (lf 1220741) (lf 1220741)) (node (lf 12416606359) (lf 8855491115348650704982) (lf 12416606359) (lf 12416606359)) (lf 6107521051) (lf 3211559)) (node (node (lf 4228112411) (lf 963864884029259820) (lf 4228112411) (lf 4228112411)) (node (lf 175926223028272) (lf 765686709349597192) (lf 175926223028272) (lf 175926223028272)) (lf 1876069) (lf 3457381))) (node (node (node (lf 1597587) (lf 963869282075574283) (lf 1597587) (lf 1597587)) (node (lf 11745419427) (lf 1116994970222952506) (lf 11745419427) (lf 11745419427)) (node (lf 57730333745161) (lf 765699904562872352) (lf 57730333745161) (lf 57730333745161)) (lf 132507192090799)) (node (node (lf 1433759) (lf 136348502523980) (lf 1433759) (lf 1433759)) (node (lf 16040468655) (lf 9150611991234194735176) (lf 16040468655) (lf 16040468655)) (node (lf 1008921229322158224) (lf 111057654448202) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 2105585)) (node (node (lf 18143619768341) (lf 8265042148516679974936) (lf 18143619768341) (lf 18143619768341)) (node (lf 1581241) (lf 8486529217773582450784) (lf 1581241) (lf 1581241)) (lf 53332690034775) (lf 3473717)) (node (node (lf 35736342700049) (lf 8412724198492798189612) (lf 35736342700049) (lf 35736342700049)) (node (lf 5033746499) (lf 7453376393276635529224) (lf 5033746499) (lf 5033746499)) (lf 129757741613220) (lf 3441009))) (node (node (node (lf 11074117765) (lf 102259682131979) (lf 11074117765) (lf 11074117765)) (node (lf 58827831894059) (lf 8855473085556978401338) (lf 58827831894059) (lf 58827831894059)) (node (lf 128656686538946) (lf 7453250308979743342630) (lf 128656686538946) (lf 128656686538946)) (lf 1657386792662138928)) (node (node (lf 11879456909) (lf 1053962166686400523) (lf 11879456909) (lf 11879456909)) (node (lf 12953460909) (lf 1053962166686400588) (lf 12953460909) (lf 12953460909)) (lf 14698569923) (lf 3514795)) (node (node (lf 6789122479188201341064) (lf 8634040080386325397528) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 105015911211163) (lf 9150666053121420951658) (lf 105015911211163) (lf 105015911211163)) (lf 1843297) (lf 3178821)) (node (node (lf 123708011454617) (lf 8412616116499787612212) (lf 123708011454617) (lf 123708011454617)) (node (lf 55530505183301) (lf 693631315408535564) (lf 55530505183301) (lf 55530505183301)) (lf 62129454243941) (lf 3219847))) (node (node (node (lf 9739988966106397196292) (lf 1008911876090232843) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1417261) (lf 8412724209487914467392) (lf 1417261) (lf 1417261)) (node (lf 5302214727) (lf 891809489148756016) (lf 5302214727) (lf 5302214727)) (lf 811091)) (node (node (lf 12013723795) (lf 1053967666190827620) (lf 12013723795) (lf 12013723795)) (node (lf 1532083) (lf 1117021358502264908) (lf 1532083) (lf 1532083)) (lf 122060220809414) (lf 3195157)) (node (node (lf 10403094669) (lf 810742496027377708) (lf 10403094669) (lf 10403094669)) (node (lf 1564735) (lf 8191029983444245594120) (lf 1564735) (lf 1564735)) (lf 7181475939) (lf 3244369)) (node (node (lf 8338730055520019054755) (lf 8412697181293080428596) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 98531217821735768226848774) (lf 936830092259754004) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 1630363545428901930) (lf 981868290710913048)))) (node (node (node (node (lf 286739) (lf 1053936877918584843) (lf 286739) (lf 286739)) (node (lf 125905692565637) (lf 8265042167208377647162) (lf 125905692565637) (lf 125905692565637)) (node (lf 44535120453641) (lf 7453223280784909303834) (lf 44535120453641) (lf 44535120453641)) (lf 1080994218402152620)) (node (node (lf 253963) (lf 1080973870792310856) (lf 253963) (lf 253963)) (node (lf 8707709974640019669132) (lf 8486484168583169130568) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 62128917192777) (lf 891820485338775620) (lf 62128917192777) (lf 62128917192777)) (lf 1941693)) (node (node (lf 47830433718291) (lf 810731500911099928) (lf 47830433718291) (lf 47830433718291)) (node (lf 12819259559) (lf 8855446081551400173658) (lf 12819259559) (lf 12819259559)) (lf 122610245066907) (lf 3326247)) (node (node (lf 10805829787) (lf 1035922479140929580) (lf 10805829787) (lf 10805829787)) (node (lf 106115557171377) (lf 792708308187611144) (lf 106115557171377) (lf 106115557171377)) (lf 1603338648727339076) (lf 3178857))) (node (node (node (lf 1409359877) (lf 1008905279020367883) (lf 1409359877) (lf 1409359877)) (node (lf 11208532105) (lf 8265123232001670463546) (lf 11208532105) (lf 11208532105)) (node (lf 114912455598217) (lf 891800694129475616) (lf 114912455598217) (lf 114912455598217)) (lf 16040943847)) (node (node (lf 1187857) (lf 1008923973335646294) (lf 1187857) (lf 1187857)) (node (lf 12819226791) (lf 8855491107652069310536) (lf 12819226791) (lf 12819226791)) (lf 1080987069898621072) (lf 17249018081)) (node (node (lf 48930482233367) (lf 8855337958876459368472) (lf 48930482233367) (lf 48930482233367)) (node (lf 12953526453) (lf 8634112177562782056544) (lf 12953526453) (lf 12953526453)) (lf 123710025195735) (lf 3391803)) (node (node (lf 10805829785) (lf 837768491838160948) (lf 10805829785) (lf 10805829785)) (node (lf 13624713411) (lf 891787499989942280) (lf 13624713411) (lf 13624713411)) (lf 61029942616103) (lf 3359091))) (node (node (node (lf 13221798021) (lf 1008908577555300363) (lf 13221798021) (lf 13221798021)) (node (lf 129204361732267) (lf 9150485886046581620800) (lf 129204361732267) (lf 129204361732267)) (node (lf 44535388921925) (lf 891803992664358950) (lf 44535388921925) (lf 44535388921925)) (lf 141303419363505)) (node (node (lf 14026940553) (lf 1026943869403299936) (lf 14026940553) (lf 14026940553)) (node (lf 12953460881) (lf 1035951066443415628) (lf 12953460881) (lf 12953460881)) (lf 1720468) (lf 3227913)) (node (node (lf 828750302635262088) (lf 8412697165899917639704) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 846779546229620890) (lf 5534689829625983565832) (lf 846779546229620890) (lf 846779546229620890)) (lf 53332287299617) (lf 3227975)) (node (node (lf 6644080675) (lf 963869282075770932) (lf 6644080675) (lf 6644080675)) (node (lf 15369543875) (lf 765688909446594572) (lf 15369543875) (lf 15369543875)) (lf 62129454243913) (lf 98965106622475))) (node (node (node (lf 13490069641) (lf 1035933474257109003) (lf 13490069641) (lf 13490069641)) (node (lf 26941055082509) (lf 981894675969966152) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449731143) (lf 107764488273988) (lf 7449731143) (lf 7449731143)) (lf 1859795)) (node (node (lf 1220629) (lf 1080989262411497483) (lf 1220629) (lf 1220629)) (node (lf 12550824083) (lf 8486484176279750525014) (lf 12550824083) (lf 12550824083)) (lf 999917328870719638) (lf 3227927)) (node (node (lf 12684894349) (lf 837764093791649836) (lf 12684894349) (lf 12684894349)) (node (lf 12953575611) (lf 693629116385280008) (lf 12953575611) (lf 12953575611)) (lf 7181459523) (lf 3391835)) (node (node (lf 55528894275619) (lf 9150566944242804670516) (lf 55528894275619) (lf 55528894275619)) (node (lf 127007486189767) (lf 7453178242589612261398) (lf 127007486189767) (lf 127007486189767)) (lf 131407546245291) (lf 1035911486239457304)))) (node (node (node (node (lf 1106053) (lf 864790093561856052) (lf 1106053) (lf 1106053)) (node (lf 1324083581831888902) (lf 9150485882748046737466) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 48933703852101) (lf 7305676349792728727578) (lf 48933703852101) (lf 48933703852101)) (lf 62129856897071)) (node (node (lf 81605370723245044590002182) (lf 125351037075467) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3154468903) (lf 8412724213885960978504) (lf 3154468903) (lf 3154468903)) (node (lf 101553901350691461298454544) (lf 909835983359918150) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 17248805055)) (node (node (lf 10256777031044682629126) (lf 837753098675372056) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 104465954128038) (lf 8855464095949909688410) (lf 104465954128038) (lf 104465954128038)) (lf 122060489244826) (lf 3391789)) (node (node (lf 10671579287) (lf 8265105209906579554348) (lf 10671579287) (lf 10671579287)) (node (lf 9445602264933595545776) (lf 101164197281800) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 1603338648727093284) (lf 3441003))) (node (node (node (lf 2483200005) (lf 1053941275965161483) (lf 2483200005) (lf 2483200005)) (node (lf 828759099600830600) (lf 8855419042361449857082) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 114362699792520) (lf 765702102512386084) (lf 114362699792520) (lf 114362699792520)) (lf 16040911023)) (node (node (lf 2214731785) (lf 1053959969609433174) (lf 2214731785) (lf 2214731785)) (node (lf 62126769446959) (lf 1008923970718318668) (lf 62126769446959) (lf 62126769446959)) (lf 5839151123) (lf 3162371)) (node (node (lf 48930482233353) (lf 1008889885857775640) (lf 48930482233353) (lf 48930482233353)) (node (lf 1531963) (lf 9150639026026098540640) (lf 1531963) (lf 1531963)) (lf 15101321423) (lf 3309887)) (node (node (lf 10805780625) (lf 864790089602433076) (lf 10805780625) (lf 10805780625)) (node (lf 14161600707) (lf 936823495189987336) (lf 14161600707) (lf 14161600707)) (lf 108203214782563847118798886) (lf 3375481))) (node (node (node (lf 188423) (lf 1116994971229945914) (lf 188423) (lf 188423)) (node (lf 129204361715875) (lf 1080969471202000960) (lf 129204361715875) (lf 129204361715875)) (node (lf 42336231399437) (lf 792726999885283370) (lf 42336231399437) (lf 42336231399437)) (lf 1153054011731837136)) (node (node (lf 1543675923) (lf 1053965467167572064) (lf 1543675923) (lf 1543675923)) (node (lf 8855301943827497320592) (lf 1035953265466703948) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 52232775721031) (lf 3326221)) (node (node (lf 14698143899) (lf 8412724187497681911832) (lf 14698143899) (lf 14698143899)) (node (lf 12685107373) (lf 7674512142180183867400) (lf 12685107373) (lf 12685107373)) (lf 141302345490593) (lf 3424585)) (node (node (lf 11476967587) (lf 1035926877187440692) (lf 11476967587) (lf 11476967587)) (node (lf 15369543813) (lf 101164465848332) (lf 15369543813) (lf 15369543813)) (lf 66527500738633) (lf 810731504870522904))) (node (node (node (lf 221195) (lf 1116998269764829248) (lf 221195) (lf 221195)) (node (lf 1351106279510409228) (lf 1053952271081635912) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 16040730831) (lf 999907981276201030) (lf 16040730831) (lf 16040730831)) (lf 8121147495)) (node (node (lf 10268876947) (lf 1080990363466727526) (lf 10268876947) (lf 10268876947)) (node (lf 1387137825643986964) (lf 8412724221582542372950) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 66526426882121) (lf 3490073)) (node (node (lf 103364428988556) (lf 8043645201829859950636) (lf 103364428988556) (lf 103364428988556)) (node (lf 12953575583) (lf 720650714149552136) (lf 12953575583) (lf 12953575583)) (lf 15369789635) (lf 3318163)) (node (node (lf 10773132750418740527108) (lf 8855446060660679245876) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 7896134315035445444742) (lf 747680007421476886) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 129207851638955) (lf 810742494416699403)))) (node (node (node (node (lf 1204359) (lf 98961147199495) (lf 1204359) (lf 1204359)) (node (lf 15503515811) (lf 1026922976333365306) (lf 15503515811) (lf 15503515811)) (node (lf 57729259970569) (lf 101165405372442) (lf 57729259970569) (lf 57729259970569)) (lf 13503521126143398363182)) (node (node (lf 1695889) (lf 128649974611979) (lf 1695889) (lf 1695889)) (node (lf 7449600047) (lf 9150593976835685220424) (lf 7449600047) (lf 7449600047)) (node (lf 123709085524113) (lf 108858631192646) (lf 123709085524113) (lf 123709085524113)) (lf 17181687998)) (node (node (lf 14429642899) (lf 8412553050711841521688) (lf 14429642899) (lf 14429642899)) (node (lf 104465551376534) (lf 9150621008329054142554) (lf 104465551376534) (lf 104465551376534)) (lf 745549) (lf 3244337)) (node (node (lf 14966579351) (lf 8486484153190006341676) (lf 14966579351) (lf 14966579351)) (node (lf 1597507) (lf 7305793433487435923464) (lf 1597507) (lf 1597507)) (lf 129757741859012) (lf 3244399))) (node (node (node (lf 10000343173) (lf 864793392096739386) (lf 10000343173) (lf 10000343173)) (node (lf 101166882275464) (lf 8634085135074296856634) (lf 101166882275464) (lf 101166882275464)) (node (lf 99739700883462732043010058) (lf 101166076330020) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 62129856913457)) (node (node (lf 5436088337) (lf 1026940568519524363) (lf 5436088337) (lf 5436088337)) (node (lf 11879702701) (lf 1117010363385823308) (lf 11879702701) (lf 11879702701)) (lf 1728659) (lf 3293443)) (node (node (lf 88520954929301) (lf 8043744270026546003992) (lf 88520954929301) (lf 88520954929301)) (node (lf 1414164371814563866) (lf 8855491123045232099428) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 14967070879) (lf 3440961)) (node (node (lf 15100813457) (lf 900818886621462580) (lf 15100813457) (lf 15100813457)) (node (lf 8338874188302428700867) (lf 1071931485487562760) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 130857387704486) (lf 3473785))) (node (node (node (lf 1237127) (lf 963875882433953856) (lf 1237127) (lf 1237127)) (node (lf 1053937981860438178) (lf 8412697187890150195264) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 5167947789) (lf 891806190613872682) (lf 5167947789) (lf 5167947789)) (lf 1153054011731607728)) (node (node (lf 10403094675) (lf 1117015861950873696) (lf 10403094675) (lf 10403094675)) (node (lf 3959840803) (lf 1053968763756265548) (lf 3959840803) (lf 3959840803)) (lf 103367511432038939215151174) (lf 3260687)) (node (node (lf 981886983952621714) (lf 9150593950447406153752) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1581245) (lf 6493929528659879837704) (lf 1581245) (lf 1581245)) (lf 1153045214564843680) (lf 3375437)) (node (node (lf 12013854883) (lf 8043744285419708792884) (lf 12013854883) (lf 12013854883)) (node (lf 56630687899719) (lf 720657310145576980) (lf 56630687899719) (lf 56630687899719)) (lf 1925227) (lf 900803497418096664))) (node (node (node (lf 9887652990688889487364) (lf 963880277192015883) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 95119232770189) (lf 8265105225299742343240) (lf 95119232770189) (lf 95119232770189)) (node (lf 14966972615) (lf 114361558040656) (lf 14966972615) (lf 14966972615)) (lf 1693419988264484952)) (node (node (lf 12147957909) (lf 1080992560946429963) (lf 12147957909) (lf 12147957909)) (node (lf 846777897163571348) (lf 9150593984532266614870) (lf 846777897163571348) (lf 846777897163571348)) (lf 53332287234073) (lf 3195173)) (node (node (lf 2214846487) (lf 8265042159511796252716) (lf 2214846487) (lf 2214846487)) (node (lf 12819325087) (lf 747672310840082440) (lf 12819325087) (lf 12819325087)) (lf 15504007331) (lf 3514795)) (node (node (lf 15369281699) (lf 9150666023434607001652) (lf 15369281699) (lf 15369281699)) (node (lf 8486466157489704943750) (lf 999900282413105174) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 1062978719843958954) (lf 900814488306286603))))))
set_option maxRecDepth 524288 in
private def p23095 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18e230ec4c10a29062631e85ad0c39044e0c481129aeb130429785149a2718146894d73809202226abc5831aad16ee2dd8674877314cc2ad43b787720edc33a4d7186c60bf26b7c4b9099935b635386909ad718ac34d47a983961ea468c82169ad30b8c17e4d6788fe0ffa6b2c0450111358e35485330d3d3586318869a9abf15d42cf46558c06188c2fe46538caa194c3484d5d8aca16526adc0c7008e0a040444d31854a06846a74d258c4a02b268dc3110ce9334e1598cd29a2715d42ff47cb9a6206b23e4c2db06751f1e01483d883fb045437586e481f303e40fe802a8f8b0eb41ff47bd83b2084a1d2c3a50b1d1ed61d083e488e711cc1ff47b38c0e0a22145c49d0cc10a1e145868f050d1ebe06280888d9f1b3c03347ab8c0e0a321d8c3b3076219d2142c047050a0222344c6a50d111e6635485330d351e4e2cd84cc8f2334941f2478580b2344a35cc05b0d711c360bf870c8843108c210406980aa01a2033c05500cd085e02c821682a701dc0a943e580b60f9203fc07500fd0fa602d83e887cf016c1f3421b80b2086a08bc057022d045602b81148227015c089443f80f610fa040c07501011db63de876c8eaf1ef43ab477f8f7a1e123b0c7c90ec11c5e3e487168d7b1ed435e46e98f6a1ba23a2c7c51a351ade3e286b68e871d143a147358e8a1cd2395c7450e551c763a2871c8efb1dfc3be47638efe1d8a3adc77f0eb51e363d587988f171eac3c647598f561d623c3c7ab0f0d1afe3e586be8ef31f2c3c947398f961e2a291c7390a451dde39c87908eeb1ce43bc47698e721da23a5c7390e951c063bb87008d771f1c35d46ff8f8e1bfa336c7b30cd91afe3d7866c8a471dd429140158d7e005235ec6bd00291aee35d80148d6f1adc00a43f980c60fe2039c05d00e5048e02f812287f7018c1fd43fd80c60ff21fbc06307ed33561da8cd49ab31aa43484d578b0200aa6aac2751aa71c9c38dc7ab0e3534a605c8d289a93061c02c8d4887ff018c1ff47378c461a8635386a0873b1ddc39b4395873a1a341ca4ccb8086332a10cc0590431354601e80c30111353e06a84750159353616180ac8e171c2c3654d238f5a1d143a1838a9a3f0cac18b42cd859a02b204bc0971a3e0452151c061054602b2371c6e3012d1b6604b86d90f8a1b2c0344d1b8db2025a689cd1304311ec63e487b10cd91ea602a803100cd1c3609680b70de70a4c00746d180aa1ea2007c0550da21ddc3868217001e001468d46d180aa1b443798d228db7005404b86db0d751d263da87488eab1ce43aa4765812e124c3b286d89a97351c1c54d4981b6044a124c07904911cbe3e4872e838f071c2b04d478f761cfa3b7c7c90edd1eee3de87ba8dc31b8404b4d45824e0bd26a1c2db05e9350617a8d3f81de133a396c327072d1b261c386c90e5934f611583169a77340c1794d3983820e6a69bc2db05e534d62e48cc09a6711dc0564d2f85b634ba384c7b50e1134c637d86cf8f6a1b3a694c0591a5134be17981e1067934b63e5872c9a57340c3404d29805e019a682cd050d01345e3368d170f0134761e084cc8e231f1c3884705819202220e8c05903a11b4e04b80810db21f1436946c188e2112235cc7050e1a1ae436086cb0ea6347236ec6dd012d347668e80689a4f025c1f286dd0e9f1ed43a74d258e1a1ddc3a941d183a20862691c0670006044a690c47101591b7e36f80968ddf1ed43774d1f8dde1ed436e46df8dbe33640894d1d800e0f92375c7c50dd51ea603380970f521b2a68ccd190e091e863e287048df31f1c37c474d83ae0992385c7c50e991b6e3e386da8de31bc43d0870a9a37044c03386eb1a331f1436546e78f8e1b9a68bc7cb0f5d3456360870c8f2b1f243ca4d138e1a025c36086e09a230aac1304d0f81ca057a3d4c7c50db11b1636287a89a1b0f442664cef8d4e18a434e41e199de1cb20efc1df03c219d2685c11d063533b6676872c9a130b6c683c6831a0b0bd4681c7b90e471f2439146c38f761b0c39f83869a030ad41c34cff8cf60f7c26f4cfd81de0bd2356c6ad0d0d1cee0ec802a8d931b2439d4cfb897233da67cc1a9071133de08484ce99eb06dc080817299e712e4678c101099d0cc61aa833099df1f2c390433186620b9408282fe8def269c290898c8d8f1b1c37b4ced8f961eda3b5c1c10ac11c963e5876a85ab1ef439242c585aa0b140564ceb83ca0ab412f4ce9855609720d3c2bb034e0e2a3bdc2a904bd1abe35786868e8f0f2400a87470f8a1ada257c7bb0f7a1dea252c4a5013e12ba673c2ab04bd333e1da8cce99cb11e41da844c99c33384671cce30b8e174c5714ce395d217245704ce195ba2b6c2e68ad699bf337c5db840d1755337e2108bb908222ea266ec357069d336e355835d0d211086210840b175d33663d086f099af029401541d983b2076c33a4cd580c611e41fb4cd3890602b21c8c39119a3034416b47658f8a1d92667c479088915662ac8690999b154c3484211875e0842216c47300c610b41d683f899970174067842f00e50846238844484070844101802a99930d943484cc786be1a42662c2ad04c1330e0ee825c99831a042c88cbf8f721e0e3e48782997b126424f80ac997719e427d8682997312f425f802a996f1a0c33282f2996b0ae43244cb3857209c2658c48b091e2b52657c3df0851) (ReplayFast.packedGroup 6 0x129c6544e698e460be2733ce67084e104c63c4e6798ea10546424e5f880239320a1c06300ba397c0a18b93084631d20a1c143084a108c72f8063193d3996335866509bd398e0968bdc8a9f159c71586848287397c6e0806300ba398c27e84ff0a9e13c445d87f516e6050c47a4e639cbe01740318baa9cc31a645ce4e5f881e1034205805d1779397601180170c120f6272dc72305e539662b2858e9c033804342470b83e6165a002c013000a1c2a72bc6090b3d39566cd8dae97ef018402f805d16fe2fdc0968c229ca7394c72a88af09fe21f272ac4f509f2220a729c7e90fbe13c43f14e5180c6017c6e44b6780c6017c02e8bbb16ce136c5d646f1972e04bc5b0411784321bc408b4e4f814202641af81c89c9b029404c84a69c971fa429087e09c9307a415a823a9c8f220c3ef81a910b10dbe03180610c52170a1a9c36f06a60e6a722c06100be0dec173831e9c871fbc3ef83df0fc53906030805f05c60c6a71fc06300c238f62b985c09c77018402f8373063917de2fa85f70b791ae635c82189c7319bc33981e69c6f0d5c1a54e3583961d7614e8218807b00f40618072803b007401180290e9332e4268443f887e0f243a4875c9c6712041fc4d6b8d4e35aa718c3af0889143e287815e9c5f0d643484e07877a19d209fc13f0245196e32d868b0cbd2c1e1eb804b0b492bce2ad8dc7197928b605681b301921cce1b2817502f2037c0af45f1885a1cca2ddc47d0be20ef4223442d8a661e646b186a91c0e156c18884b909ce13342dd842c8e671aa433b8679160a38bc57985310d3e1a6c1b3837b0c2218bc5168b070976199433185170a2a054421d833d0e66178a717c6790a3e2af2716c7790e4138ae3dc87830b1d38a62b3856b15ad389e314869a9c4b19dc33f4e23897219d2239c43508e610e2710c4d3097a0f6270fc5670b1d387619282fe9be70dcc6f94e1b898214546d284ee9c330f1c2eb858e9c2f174c70b87870b22198c33486811a060bda70bc7270f7e0bdc33286809a731a3c3458d389c2b1a3c6b2c1751aca05ca709c5730b3d368e2b38da30bc50f56309856b0bc50f361e683d5005538463bf87a69c1f159c2c88d9b9b361e22706c3d10869382e1b3869c9c13122c3224e07897214cc2744e058c121a42701c1f31a6d38063dc87231a8537fe2588d1c9bfb1e1c3934dfb85aa34da6fcc7b90e4634da6fbc5670b2137d625d851a9be71aac34f4df18d8a19126f7c24506821794399c78d0e6537b624384369bd714cc2ae4de987a235ba6f3c7c30d01078e0f181e50ce937961b2870481b7036c04b446980f611a43a2427d818e09f40444de381a2064c0564de181a206540564279854209e46efc1d704b937761c48ddb8e7a1cfc39187bb196d2aae2eb85d3155537662e685d10b922a92656ccad18a616cc64f4dd78ba6165c6eaccbf0d01374e354855a9b8f017c6e34dd1898221ba6e7c5670b2935fe6bf85e49b9b191c6e5c6c50f7d372625c84ea9b8f018c2764dc589021a6a6e1c3ad0999370635286869b7f15542534dbd855602b2075c0eb02bd36ee35d86cc812f015c04b4db9809e00aa6dbc6a90d3516b623785ad07c90ff623f83fc9b4b11e46d242ff85c60d8c17f4db5868e33a26d9c36704860d22141c283018e02226d8c2d50e7d36be2b2859085fb081417e4dad8982145a6d5c4cd0cde167a6d4c4bb0999369e30186909b4b0ed41fc4da38b1e36863bf87969b3f1824330475f9b061d7c2304d9b8e560bca6cbc4bb09a1364625d84ce9b1705740bb4d81897213426bdc3d109a53376358869091f31ac424e856091eb12e426748e584aa337246ac5750bf1230e0e083988ebf1de43af489d823a13a2437c15d0a2d12be2578682906b01c421c480d8d661a4239ac73505e91dce1e0858e8ee3041c26847538af215dc01547358cca1a0a2f6c4bb0a290cbe19786a91b022352197c32f1b2e360446a889d118614c43a9432f9b02235444e88c30a620cbc311869a865f0cbc2f687710e3623e46cd8690865f17b43b987350ee21e3438d807500f21a3c6bd88f91b2223d4302860711ca203413a827303e60ad415c883510de0cbc6c583969b2317b43b8878d1af63642166c07b00f2179a160c2c1059936761ab86908ea717b43b8878d0ea61a6a6cac1b30abd22d6316862b015a06cc251855e90a718b405647d39a8e0e222f6c5ed1b02235445a869b0c5618b43e9855d036706fc0d980ac8603042418045ed9b02235445a807700f2227446184bb0a2e05744298d951b02235445a8d9711f2227446184bb0a2a1ccc38d8d9b0d2217b434d4d9b80ea01e41af836510de20346ccc2b904e5227628f889c916b01dc03d85250a6214cc46188b50966142a6cbc8f51b2322746c088d500ee01e428f88c30a6212ec28a851702ba214c6c88d95867e0d9c34f4d919b022354399878d1b0636444724d938e3a09d26c8c55b0aba133423880d307a212a26c7c3670711363612a85fa9b1701dc03c8367067e0dbc4294d8984aa0d226c3c2db068136160eb825e9b0701ec03c8d149b03148444e4d7f8f761e5a163c2c7072d35f623a84a301591d4e03d80790c22188c3a94d7b80f601e4304860311ca23d468ac5670bd11d4e2f388f480b301643a9874f1a2a1b7400582188e170f9438580689af315ec2fc4d7788ee)) (q (ReplayFast.packedGroup 6 0x1d145b981270e8a0174031805f16c62eac0a484d909ee2eb43fa85530d0d1d1602e806300be2d8c2aa8bad09b22eaa382c66f09a11bce02e8063175613c427b8dc111bd194e135826d171608cc5bc45198d16029404c87050951119e3df86848843018c02f841f8cde13ba1c7c0a1003e0d640af43458eb610a213dc5190a1222b2008c6790d05000e0018142801f337c5d7400380be0d1400784150826302c200801104f60d1472f800f08121054209841f0a4a371c6498beb18d62d341c780030ab204b461a441f80c2314a007c34500c601840078c4d084e313a007c34500c6017c007841b9806109c603400f84f60d14031800f012f319c2138c68801f00441a28e5f0a4a1004031800f026204b45f18c2d071e019c2ac400f85260d1405c80110316003a033cb4d03a1000e2368053031613743e880b905261d1404b86cb0006019a1a2ce5f0022018c02e841b175614941a2838f08022ef4203841f1745106e0088525068a0e3c200841b083f2d346ac441b80c60174233841108362e7a1c7c68d02da15721a2c06300ba0e3a13dc06300ba09ec1a2838f96aa2d642088b5c868b09ec1a2841508262faa1a2c06316a109ee008827b02861a342928401014a02640b6855d094d0a5e0318e6681b7018c06d82970826103c63f429798ea108c639427b84f6050a0f5c06300ba0a5c0f5427b8802029404c8653095107460e88c8d084e323a0e8c41d083e327a0a1c06300ba050c21081d1068a2ea20e8c41108262ee20a1c14304f60d120a1c06300ba337c5de401182861d445ad801103a2103c20a8413071e32a4200840908261054354806319262d34348816d1cce017c1198c45186a302c01886ef816e04b40bf87cb00cd0e3e3a88b5b00220744209838f02da1054030805f186a314c605870d18d51b366fe8596871f1aa414b8413082a10242008691169a324a14bc41304f710542078ca883a300440318bdd16b6004437786a90802018c030805f0aaa20cc63a8c03189a30b405b812d02fe327c20f8c8d169a1a440e886f318cd0746031838f0466310c018806300c23134051809900ce1b2c36687a10dfe074416b8651194216bc71a41d18396099c13d81f918be172c14b81d0906700442138b5b0dde15542008063106630ba5a6c0a501323974254483380be018c603817f025a02dc0308c4f014a02643868c690952018c02f8c0700c2313c3288ca5053a003a3a7c901057221da377c063193a109c651434580c62f72008c06300ba004466f8baf00c601740f5ccdf177a018c02e8cdf08162ee206dc06300ba2e4c5cb840b172900465ad8bc100c6017c02e855500222e4c5b08b9716e205342998cd880232d6c3a88bc10aaa154c0a18401014a0264031806100be017425481eb0022104420d8b6316fa2dcc5cf8705025e39745a480db0ca2170c5d885af02021fba06dc05d00c633342aa8b730aa6196406d816916d5036e058805d00c6017c5b1817f00c22df40d686fb0dde352473040118802154c0088099014a12a402e870516990046030805d170207ac031805d08ce2ebc2008099014a12a472e8ccd00ea155402f805d00a62da45bb84db025e05fc05880db0ca22f0c14e846f0b66004206dc05d0aaa2ddc058805f16d204bc2008e5d0aa619645c7836501b62e2413581010fa9036e051802104ba097c1a285f501b5119e031805d175e10145d24011812e1d3c00883e883d7018c02e8bab03d60bee5d18407177907ae02e85530132100405284a90e0a2d2c011801707b22ef42a98bb505f60d94030805d16fe018c5d585b10aa62ed42aa8b75016201d402f8b6502fe2e1c23386510b862efc119880b10660a742378b7b03d61e125c3c06100ba2dfc0318bab0b62028c0108be904d62e1c1ac825c97d338fc4054bb580ba018c5d584010d222ef472e840717451c1600b8de50e0a2dbe305869088cf018c02e8be881b7018402f805d08222da45c08b77176a2dbc26d829302fe01ec23380da97d32e3c5c5841117192f0602e8063175a2eec2088bc097cb0574173834a96b72f945ad8be7881e10547354b5b8286370446f805d17ce234c2e88b5b17792f9e6e088df0802029404c806300ba394445784f7177a0dbc2568cde96b7050c6e08b5b11bd2f9620080a50132018c02e84a717ce2f945ee8ba897cf10040528099094e018c02e8bdd17552f96031805d08412f765ee8423084a327a5eecc99084e326a5adc4f716af394445747518ea201740318b5516a32f942138be28ea31d442008b511c9a104c2078be696a310043a88413081e23d45f48be700c6018402f805d0aaa2f745ef8149025a390c267866f0ce617145a7c699063d1d4647a805d16b610043a88b4f1ca62d625a7c05d00be2d3c5ab8b5119b22d62727c6bf0f6d336609784db0fc52d5e2aa8b5908162d5a3a8c05d16b6017c5a781430ea22d445ac840b09b62d5c2aa88ae8ea3017402f81a30291050e20080a5013201742a381431c9e39b42538b568e9f1d443a78cd90dba002408a4e6d8a8e393c6e081431cda100402e8e4d176d39c62b985a09cdf19bc275475b8eb61f02736c4fd09fe04043fa4e6b8802029404c84131cd5393e0a1840100c639b472784271c9a3262727c401014a026403184a719352036727880d039139b62098401082a029404c81431cd7) (q (ReplayFast.packedGroup 6 0x21422f0c5170ce60d3a296c07700f2361a28cc483055a02b2287c1f304e9142628488090c0a203a284c60d0c0e23a226bc0ef05f112b60ae81ac893f360c0f98d930f39106e17383168447127c40e841b1072088c03d80751046122c256881905721fdc3068607106220dc1e3875e895b208c28f882b095a20bc34581c10a62157224fc49f105e12b62908822893f106c25684d7097613341e8849f0c1d12b626b841b107218343038831106e360c2b384ad0f2e1dfc25d84d99a3a163a24fc223083620e430387f70572206426b82b50f9e1a2c25d8d91099a01341e580fb038234e401585610aba06842c1849f093238546698dbd0a22180226bc82b0a3e208a234c51d1055106e20d8603106e18244188d830f361d8c3ce871d1046182c3fb8223056a1a2c03d807500f2148428f8275105e20ac2c68461090e197c234881d0bae1ab441e44698976180c345807700f601d447c855b099a36440b08483079605ac2238bc48837180c41b86091062360c3cb877f0ace208c2c783c10a3e36a4415422380ea01e411188390c16180c30487f7106e20c46c1879d0e3a09ca111c7cf0d1601ec03a807908d220dc26b841b065e13642f38d830bd2184441885630d3618342df85bd0d3a088c0be847f034202b462b80c7179d13663ca87a50f3a1c743cb877f09ae11a441b807500f209cc3fb860d1062208c2b3858f08b6192220dc4d708d220dc03d861308360f5226bc469106e01d403c84ad106218343fb882304e61a2c03d80790e2a1de42f386110d36147c290882b0a6220ba256c68b0ba61a1c41e446980ea01e430387f704e6208c30288310d1601dc03a80790e321c5438e877f1a5a1eb4234883d0ba61924243848d105e116c2c786690a3e0d04415881502ba36442b0816b178d11a63458686884f0dcc34e441b8f2a1e94323435586aa0d22208c34b06a20d5c675438f8ce2170217dc5750c0a168214dc6491b961a1214bc6730635001600286b88527130429d84e6850b14ec6d642818d521a7a13dcc7d1912178462d42178baa173c2ec8b3c8423031c14082d683fb171c2ea85d3155907ae5538dd915410746076850e8373072c14d8216835b12ec28b418b8cea0ec40c2c57f005505f60ee877a82df0d940b2c6b116dd054e12a8288829306e41af86ab0731051e37f870681b719dc2b28e2b0d01035e2b285c9016f393c340400f8b661d72001c05f0006003c05b8413082a302a05bc05f00ba2d942088b6880cf1c1c10b40538d4e1a6a001c00f03d6014c00784150812104c649800f01b6000c029812900ba03bc02f80670292035c0a98401016e2d3466680ef0e8a051a06bc52509ba371c3f140678006036c2aa8547001e014c09480d702a6062c23684dd00ce1bd43ba852c82a7003c20a84131955036e0078be700a7003c00180ef00a6136c0b288f5115e13f406d840102a6394a0b2c00f00a6000c09584db01de23d4077805f00ba1f8c0dd814882a70cd445d414781de05c2089c0ef1b01014e001800f01de017c02e8113028e052402983dd1ca21f8a029c11300ba000c077805f028e05245ba80db00a6003a0a1c6a90ac1014e3e6817f00ba035c200805302861b7c05f80b1176e2d2c05b82fa8287018402e8b7f05260a745c68bbf028619445de87f3065a17643fa4147801e07ac20080a50132003c08984a700ba15546e38bbb09ba06ec3f14113800603bc08984d2822b03bc2694113801e100400180ef024a01740938b7503d601740b78b4d1766044c2aa85591b8e2eec26e816504f62db2089cb4d014a028404c811281b7000c02e80db022a04a40958b96822b003c02f805d16c2104c5fe4113901a12b206dc0db052e003c00180ef0802029404c805f00ba129c47a81130aaa2e5c0a58b9909ae1f8a089c05d00be0a5c5b0800f000603bc0a38b7119b22e5a05bcb4d014a026400b84a70952379466e40978e0207e2033c18b09ba0452017cd470d09003e00780631cce003c001806300ce025c05b802f0006003c0898129017203bc20080a50132018c030805317ba05bc0be8427189e325c1498d290d9636fc0a98ca282fb04a405c80a50132018c0308053189a32541498d290d9636fc0a98c9c82df36441084153831611a2089c06300be106a05bc00f00c6074203fc2b90715019e03f840100c6019c5ee407f80c603bc2008023002e07441ec84cf0cde08cc2d0402f801e018c0178c2f00c6109c616402f82861004052809900c6017c017817f02fa060c5f68c0500fe0e3c29884a680ff00bc0bf805f00c6060c602800301de100472f8ccd0a3205e2017c401014a0264253800f000604cc05b802f00fe1b3c37d407f8a8e003c0018133016e06b2007c06300ba000c5c9800f17560174031805f16c604ac0778d9100fe2d240898b6b02c605ba089c0ef1b220174031805f16c604ac06b8185022a1bb437386f900fe2d2407780a501ea054c01c8037173e2de47188ba70a122eb4089816f829223d43f1411381320a1405280a102de1a442ab88f50a8901fe02e806300be2d8c06b807f16d606140fe86f280ff00cc02e806300be2d8c06b80a1003e057c07a86e50dd21bac36a8113022a2e74046834700fe194c5c1400f80ba018c26c800e8e8b36441c746f3806603d22a9c3c11b2d1366379805d00c6017c5b1800301de) (ReplayFast.packedGroup 6 0x2e26343862919de14dc32d837d17113b1e1e080da9d8b17543244ec38a6221ba38ac6130e290ee635483b886ff0d641bf815506953b060d98560916b1aa445a869a9a970df46a583489d7f255c27d8af69d7713cc75d4ebd878210d275dc50112853ae61ac815d19853ade29089d49d6b148456e4c4d85ce31325bec1f316fa373a759c51d1d35327664e85909d5b19bc25e8cde994b19d40c2c57d0309313e2338590989b313c7228e23097233cc1ac8aaf1d5a079408384cd07623132627c35906f632946274d9b9b36373a758c2b9196a15341c54e978efe0b5417c82f301de19a474b84d09d5f0f042694ead91ea313a1f5c2250afa0fac2e04eab8d4e18a434386591a62195a754c3f10b85119e3c3846696932d2474a4cbf997e1a12753c2430c221792752c2d30942196a751c62b0a893a8633f8cbf997e37da6a3c3891a8e32ea74fc51f156d3a76227858e9d3714844c44e999c22387a74bc3c10b2935560f98d549d2b159c2f24e9383e6383a691cd230c913a4615c8cb51cfb39f41c34e8f9c2219226d8ccf91b620bd2746c47b0a893a2e2908ad89d1314845394e8782ba12ec5f1851a9beb05746fa4e8587620f62741c3b707fd3a0625380d302e139fe29284e0891f123c14d4e7d8d8a1d0273dc0d3039202a42554e79898619d273bc7af1ceb01240bb4e738572191a3d1c7390f4539b623d84469cc315cc7304e6b8c56126c32b47138656342a0e6c1cd0d7a1c4c1244e678ae6168a730c3f10b79397e30485a69cb70fc42e04e5583520e2a3d7c1730f5e05da729c5730ce9393610685a69ba314ec6e84d7f9afe1a026aacd5505e51f7e00187de9c870bbc1a44e2b89fa2432713c48d091e26fa712c503138933d60808cf51ae605da70ec4f31381385607d84d09c0f15ac30985e49bfb14844ec4df18a42276a6f5c10909a5378e28e89c298bf36fc62f4dd9832605ca6eac9c50bb227da6dfc5210a3a27426dec2ef0695249628084f309fa2492626c35905de00ac0ac8c4c989f0d646618159189d36b66d684fb0a0629fa6d6c92709ee2502627c3591986313c0aa81229b3b027c2a242ef85da0bbc0154d938af2079a652cca506911d3e3a788129b1f148428e89349b0305cc0bb80c5039135b615c83869a9b08342d14d4b855a1a72627c2e706f6313c18f4d49929a147c49b4d3b8c1235b269cc52115d134d62908ae69a530ebc2234d038a422b22680c2250ae616fa66cc4b10cd6336267ec7bf091617646f84ceb8b4608340ff8c0699cf08a466fc5c10b7e12041fb4cd999fa1342669c1011af533364cd898b8a3e262a661c2e706f60d2a65bc243155f0b9c1bd83488e171c2c7088cb488970ebc2254aa3955e174c2ec8aa2955f2cfc2eb8aae96bb2d7417c4ca582fa347a650ccc10f7219a472d4c9d8cca366a64bcc971937148428e8ac6992f2c3428f8ad0992b04042694c938c163672647c4f309fa2a12635c5210a3a2b0a634cc690a3e147456a4c69962214845654c678afe19d262fc9d30a3e2792627c17d0691300e3378c02989b0d3c673834a988b2944529851f14b9294628e852114a1310e5668c2f8a3e2c22603ccb9099930161738e22980708a42e24bed89ee2bda5f5ccbf0cfd2fa61d78be7809a0f625f1c4bb099a0ebc1ec804d099d2f762bc81ff0b411dd634181e90ee92eb62b58bac978f0cac20d4bc3844a0c7a5e0c6650f95087e10f857f03cd2efe07784d0977703bc6c84bb98c161a9c6ce4bb589762ece027804b09a12036304880c8d871b0c3404bb185ce0d425d7cdd51c3d106e112841a975b0f7c2e884f70d061efc3c585b4974f068c6c74ba58aca19dc69a4b9d86ce34025ccc7890f0e1cac3df8cb6971f37f417c4b8b8982139a5c4c2d301592e1e1698d4c9707089468f4b738cee2dca5c0c3bb1c0d2dfe24e865696fb37f417b4b7b8b9238925bcc44708e211f432e4b738b921a025b7c37b0d3d2db624e88ba96d70ed423c8446886310c402184368deb0ebc37a444d8006220a076c3bb01da335c2264b638eea1a0a5aecd030d092d6e2e985d713952d565a88a970a06255a5a8c4fd0a0224a25a6c5d30baa2ac25a5c32706392d263cb877f1c3d2cf627e84f715f52ab6001889090b3000c42c488d80062232555c02502bd2a860a8817491ab352c34148bb8d62156a457c2cb052120f63bc87a2906f06bc0564833844a170a417c3bd089920ae1bd86a290470b0432e481d8ab6206e2438644816f15ac33b80b683c307843e447d188fa0ab43e8480d877a0ebc2cf47d184ca00a422647cf8cde139a3e6c5d90cfd1f2e69d86848f3b174c323479b8f761a123bdc7950f4a1912017c02f07151dd673487b88ec7131433a475f9b620e2a3aec3f105251d6e2e98cc08ea3029c0e447459b0e078469b471587be16d2380c72b05e91bee10785a48df3174459346f584121692379c00310351bb610485a68dd708242d042a983ba0aa4132420b8b8e395207cc20b01f1036e2e480da8dd3130444e418988de0622208c6710821054e30381528dcf172455546df854a378a36ac6a91bd50a2e358828a827f064409f46cf8b8e36ba213c6ab084d0d5617283548d73181446a41d18336074207fc0ff1c391a1e3538e268be717cc675465f8d4a1a72329c2a919851126224844709760ebc26846518a5a)))) (q (q (ReplayFast.packedGroup 6 0x16423bdc77b0bc51fa60278b748c3b14ec30e47db83d20a423ecc05f1b7a039401545af8b6616bc63c425984b2093462646d980aa1b620f2c26104ba07942fc46eb8c0e15d437547d78aea17ea3d1c6230cb11c36467873c8a4f188c2fd44ad8f4616d2196c883024e02940508099065a15146e0838d0392149c72284ac8a4f017c02e84f516ca39143f4882d09ea1ea442244ad8fae1fd438687d8871b0c9c71d432d871a392c09384f501420264256832d1be6205c0e481a90fb512b66f9812709ea149c050809903921f6c0d4883f095a218a3edc06300be1f6a196c12709ea236c050809900c6017c02e832d1be607245b287a910ee06a43edcbf309ba30b23d4c6791a111c362798679177634221c6c127014202646e0838d0fea1f5c27980111be639143dc87c303921f6c3ec87230e86234c69b806100be2d9c6288c0918661c343d4839386d20e1a1c6c1270142026402f84f510ca2d9c604812d186607241c9838d0d3d220e441812690cb018c02f886491b7018c02f8c7509ba2ff246bc52110b5234e3e187430f821df40d5855101820e2a3c8c46f03961e42467c72f11252116290884491270b6c19e48838a42224a432cc7717fe136c641484d824e20b629088a69043148444d47e98a422082093c12716ad11366e58680824f018409388d300c6370446f80031106170c22688cf0cf201741b7862f11b6235c3bac5d31d7a2eba226c06300ba000c7068882825315d430283d10b3d049e5ac8dc111be19e4030805f00ba113419583270646000c3f48865105a220c27d8cbb0f861d0c42681290b92233c7098671063e0d9c1c38389056a049c3ba823a825311346e088df06561fa465d87c30e861ee4391832710ca0c8c41684fb013202840e48b590cf2018402f805d1eba04a41b382f505b20c7a426c44d1b82237c19587e919761ee43918327064620b404c80a103922d6402e88db0b9a04a46a1884c825304a40938b769ebb018402e86c307120ad4093823b1c8307a45ae444d9b82237c33c806100be017411f831d056a0d9c71d8865089a236c2e686c2889b3d74030805d047a08fc00b8021059611347208212889b384c2264f5d80c2017c338831a9eb70b6c35f4f598e460b6c66c86be96b33d641958f591b82237c02f805d0fd213ec7ad8b590212017c02e8dc111be1fa427d8f591eb62d9433c882d1a0e0b6c426ce4510993d6e0508099064e07227accdc111be017c0a587e909f62ff20a5c05f00ba04040a54dbb9b7601a27abc6a70d393d5674a81e904860a22709c3d11cad36261ab8d888e0b183438285a49b1b181c6c64c558c120f4470947d18c0631522fac5f50fa13d4e30686ec82a70d5c0a9413f81ba04fa3c8c5b30f22003a3afc75f1a853d0e3548f429ea315f41fb403f807e01ca7a7c67909f619fa17ec36105f93d3631b869c9e973aac6774f498b3e2f741e64f4786c21a422afc5390abd3d160c982b30ab6034c6994de18c121682429c62b10a50dde1538de086eb0ddc1ba80ac9e8714c42af4d4d85d60ba471f857307d60f346a68ef697c32f845cb812917f93d062fd86530b893cfe08f8e6e9e0b047c2758f0509d13cf63468660845b0c64116831e9e773bdc3b14f39952a147454f411982320c6a79bc2c30c4e196a79ac22519bd3cce2bb83cf0b3d3cc63048f2f87ae3932796c21d03cd3cae33784cc9e530d7c0e08178823b04742754f27897612fc0af4751813a1d42792c18f02bd3c8e0c981709e4300ac0ac8dbc9e3f04040dd855d02e207442674271848a09c278ec4b9031538b671685e49e370d6466e4f198202364278bc3cf00393c5678a8a2f0a3e287278ac51d0a42286a789c96f0a4225ca62ac6210bf530ee69b82690f9130de32985be97a31a340bc4aab955609725e6c1a106952f265e48c5517a209b461d4bc9979209a41378bcc97932f241358c368deb056c37a44c1898219d2788c2a1054e17ea787c24506753c360cb81229cc7075c1314bdf8332057a5bac3af00552d665b28bdf1cc62d625b2cb7516ca04cc5f94b75824e04a45ba4f0b855609921ddc3bb08893c2618d83171e0f06740914f0588fe0fe2781c4c902b63bfc780ce6d0a353bfe28a8517088e056c66b4efd82ae145a23bc66108ee19626d6cef70ce924964928dac9df70c6c5c9c0e90ce91096206842517253bde1748ef69df30b6c05b447788ee129a77bc2eb00553bd623a84a69dd33ba46c04ef3898a0bac33a4ef1997200ac07d84ce835f05e40bb81af02bd3bbe08e831c9ddb19cc18b4caf891632ba071c12109dd038607080e30ce93bae04f80a9039120de1758316836f06dc41b4ee9832a05ca773c1b3015a021439946f58992145a2f0c3650aea181c12a85fb0dea05742f0869906991bd612a85750c0e17fc2fd847d0dea1112772c99512fa13e4483475b8ba6159c0f9875b0cca383a771c7831c3d3b8633984cc8d9b1b341794edf92f2147c4be4a7794ee147c5484edd9386147c4df4edb8ace38624fec5c90ba627f20a1c38b0346050a76cc51f13b51ff600187fc9daf147c4f54ed582f23b4e0648d7292ab255428f893c95cf2c8c28f8ae69da306ec2b04ecf8ab6158429b81b29d9b0eb41fd49ff93fe17544e64ecb8ace178a5a2c5cb16893b2628f88809713127421b437d8d0e33bc5c4837d1af9) (q (ReplayFast.packedGroup 6 0x3aa095cbe102562f6c09a8b60825704c40958b52975719cc18c48c38d6a0d7c4614419881210645d54c3992fe14744be4b938c1612a20eac06103a92dc63788b708f6b354c17946e78c1a169236ec6110fad118e1e784cc86030d8c18042bd8c0a096c1e68d5e852b181c12a85fe84df18341048e70817b02f414a426b86be0e6a10dc21b18ae09b461e421b84de09ac61c41fd83323c8a0f5c1eb0dce07f455941d583aa36e205dc267057901a620780ba8063086c0188068852b0a5436e440388c6100c3da47698aea1692249c6070521016606a84928027016400983e886a338dc0be835089270a9c699401d875a0072240c76909250ffe0f18264822f12041ff40098012002c08b40e781ce2e4a034cd1900d13de602e80cd015936e61d88db89923067c09140bb817601a25f8c11b06312ede1b2808502f12e8e1698661019e0902204c4091746103c6484409880610245db4b7198522dc40988bf09ed7048427445ad8d4e3daa1d0c3a10b593dde29b8d6a836b06d42ae403f819e00fa7bac225047d3dce1ec84d29edb19cc2674f69844a170477dc671062d16f62bd85bc9dc30d7c69d47019c3e2ebc3c486650e013aa62eb867917d72fac70f46fb8c1a0f5c37d48db8baa236a6bfc53b0d35074e0e581d305e5086e0e5821a9a2f19a41794ceb833a25625bec1c10ab9250668b858e926f214c3cc49278a8235aa484c327062d233e0e2856090570b6c12283408f8f15ac30985cd1afd153e30988cf07a9097e2bd862f0bf50676770819d06463da43468ceb12ae159c12f895d1b82257c2e989130eb60894484854f123a2df43c38efb0b1e0f043e387b90f6e1c8c6a180ef1eb2134433c84b912811f1e34286810f8e19e44938ea91281153e4898ceb12ae37044af825f12ba174c7b48c3303d21d6c48482250d1a153c093837b05ce330c557831f049a328449b86810cca3db44158efb1edf1c9c5f982f49edb065c2a080ad059202141484937955e090c67589570ace097c4ae8dc112be174c3dc87830f2a24dc2c74f6999d6255c12f895d1b82257c0ce854f0646244c3ad8cc912112df63938b7c86bb0d743404efb8d8a097c4ae854f19d6255c308862f0f3a256c15a8816833b0674344895e833b0674770c95b10cb089420dc62f10c9067620d819c86bb1ee43db8baf05fb0f047ac419d99d6255c12f895d05fa08941ae85d31c3e0f0479583170636067477d8e2302450d762e98e1f07823b82163c6ab06ba0dcc16342fd85fa244c48e8ceb12ae097c4ae85d30f121e1c3958b7d8f7e350c34080ef0cf223d44a042fd96fa242417182fc96fb2df41e08f6d099924de2f48455126d3d2e346869e88370dec20d4b7d99d6255c12f895d0ba6387c3c087791a5a159c2ef8f4b123a09142f48b7d1ed236a4269894d0212141c6c3891296fb19cc16c84cf01de04245be89129ed3049c7b48f6d9ede24da7b4c3b10cea133c2bf804d1de13d2e1338c4c9c170e1c67bc6111c152e660f98c328f8f3db4266454f926e3dbc266854f07a60f2c0938f691de1153e6758dc112be13341e0893719ee244c2a78925099e01341ec83ad05263dca2a7c25f12ba33ac4ab85d30f8e07cc48486070a9e256a3e3cceb12ae097c4ae85d31732165a2dec62f0b79116600d87c684bf1ab44af8f750af6256c2bf857d19de1a1c0d0862919d6255c0938f4b0c1624dc7368909044a0e041bd85c304be247423f8245015a3a9416989270cb6175c0648bcf08b231827bacf750d5a257a7bac68719d6255c7bb8603126e256c7bc89270bae3dd27bcccef0d0e068431481270b7a16fc1f782af1d4a02b27bbc1271e953dd649383c71c3e1e1c3df8685124a14ec7b9c51f12993dc631784269edf147c25d894c99d715cc0938f6f07a233aa7b7c127181225744938f6f0bb23dc27b7cf6f1ee337044af4f6f926e049c604895d124e122c2528573124e049c6548f6d0cea13341eb83cf1ded0bde5df82f69e77082430685a089073cec015437789060dda7b6c40109722492747ce8f0b2d3dae2a1869e979b066c5e64f69805200940c5cef703151c562e787149ecf1a3c0ba4f658052008400d83591c85047625c811c9ec7115c1368990913b12e444e4f6191ea3d7e02684cc8fa315ec3e84d69864635a27aec6211af137960b88de502e5307603c807718391b8e0c080bf0dc53d5631c84830d3d3c46156826497f70f1c2c74b8d8ab6034c2ae444d889a1922378c6f1026e04b45fe4b5f96be04dc0968bfa96bf2d7c0978b8c9e1b15d43028f111a9d3af61af81748ddf078c12e402d805a1bba725c4bf024538ee0f18ce8800b16c40024e11813602a42544d2988e234a26aac0191aa9372e027802b079e2ffa6dec59b17fd355601383d8832336040c88172994303947864c9d8196072223cc479076a0ffa63bc05907ca004e00680130f091f5e30287d698a314c428b4c339866198c64e4c3399421a02604c6091e952ffe027821297e703bc47a4b678afa0fcc2e04b658c120f442d34b59893a10e21dec66f0a2e146c1de8e6c96af11ec22248df8212364246dc48b078e1914469ce110b1d233e2278644910715cc1e885a290cb15ec2df4345868a19fa416c35b105921162218514907f1cac69b445f85b609146cd845f1aa920b61908d68902f159c3c3878d1eaa) (ReplayFast.packedGroup 6 0x2ff40a08c28880f025430f4189811a02543cf87670c7a10340c48495092e0f941f385df08a614ac1cf8c7b1cda320a1a3c347013602745ef8aab01be2eda1d0c4070741101620b84090826102c2028ba0882f1064211841d082e2ea2211cc8b08462e7a20cc41919192e9e08380fb03090a4e29d829316d617b2294c5290db12d863058cc8872f0c9c3558396969718a421347c58a7a35aa21cc4390f8a10da5a2c1510a352d0e3aa840295e708a40f349f58ab637f44fa4ac18202053a4f2c221044a18e22adc9e50ab527ae6e686808ab71aa42ad49d9844a2d2a2adc55b13b2147c4f58a5d9b5234a42f6410f8222043c36d4a5b8cee1a02516cbe30bd928a61c0869c93cb27642988ed68833106464c49798cee036c1e08b730f723d643db494d83e6082a300c62f1af218043038652927f0d640ae87ae918b15ec2bf8264915f03440e448ad84b6079a44ec97f0a4225e21cbc3970d3d20b625c88f5099a01341ec83b3075a13ac1838e228ed318143b446e98a761ba22c8c1f30f061c8c68b8590902f3bec2df46cd89e60042327c17902e20d6479342c5858a1acc135464d8c9e1934348466d8aca19ec33644dd85b61b321ccc5370c6a1a6a1cbc6ab07320e5c1bb869c88db0edc1fb43e988da13741f4404582ea01140b9475b8096011c0bb47318d62369a36ac6231ead191e2ff83f588fa38c210bc52114dd07ae0f5821707ea175c2e88b3a87eb085c1fa8b428bef122c69143f58b0e085c5a241a1834233ba1e6c60704aa0d5c1474361891a19121adc60b040e22ba19ec4b9097a3cd2192c6031eba1f4466785f6838b3d245ee8753079a39320c5c6271a49044e25c88f5023a133408180f707e6062a085c1c50cee0414585867915d6042c11283391516044c281819d06563bba089c1050cf22bac33b8b0b021607146778b611a022c242e9869d0d1a19943318685189e1ee40f487830e4635a42c789e50782044c17a41c5820a07144cd86771616042c6808b090cf22bac19c8a8b0bae08943318b9913ca0b8c1918325129a140c62781e91ae10716082867915d60dec517836113ca0cf439e872303890cf6082810b084e29741b3838903460d9c082810b06f628bc332835b067a054433b8b0b07060e0433c8aeb024e0d940ba8085015a0fd4419435b820a0d844f2837b145e19e4575873105aa07165f98d42820b19e4085879906b6277c354869d0cee2bbc34d8539044a0c8c323893f115a14dc1c080ad00da0714082814e8c8f0b8c18d81250246037417f435b82161e6433c867715de340457682250d521a741bd869b0a7222b429b8381015a0d6c53e806f1d4a2d842e98b99186626540f48543859208ea1adc8ad0bae2e64773899486ab0d940b9433987e220ca192c2e3064a342a190cc6d18b60ce460f410b8c2219e45e78af3179618a45b086d515d62c340858a8b06aa0c84345868d0d561a4c52e88170f7e1a14281889d03390d56331837314ba0d5415c899b04de150a1aac37314ba0d9c73e864686432f3c5798bcb0c522d8436a810b15162c34308866306b60c8432387a50f2a17941218355145e09144cd8f470c1a150e58488db15810c861b0899b06420ae452e436186c208146b4435b97962f3c579862916c21b540858a8b0c2227941ad864509162b021adc67915d619943628f6e82172f2c3148b61179e2bcc36a8b0d0cf22bac09386350c6e184433288c50d321a4c2a180ad021629743ad83211ede2792190c35b05c620b41908d3d072d1d6e331878d0d8a178c32284511581042e58686630eb6042c3c3878d0d8a178c32286470572266c3068ac11d3a2c22085c67915d619947b789e505c60fc409384b911ea35bc08584eb01ba3c723adcb0d0d2219943ad86c50c8e0ad415c899b1e8e0894137806f13ca2c2411d81e91c1d1d6e332872706c60d944f2899b05e61d6c0f48e711611231633c8bcf15e62f2c3148b610daa2bac1f884b909cd205e3628647056a0ae44cd881704de2c2236ac42d0c6e18d436a86a90cf222b453e88c50d3228a2462c6a9050214e433c88ad197a3b0236ac6a90c6a18dc33c86d5118a2bc42998d6314530e0c5c680ac8dab10b436a867914b6230e1b9832711851b5635486350c6e184433c86630daa28b41408d630a7222b451482e7015a2e9c3428503127e07142b084870c8a1e943ca85e504860d261ac8348974f1ee43df87950d8a1794323824305720d241ab8994945b19e4216837b14511b5631a86370c2219e4331833717a6121c32287a50f5a1e543a185e5048a30f45168ba70da928b64568995070628b261ec2811ac614e44568a2d13292f4e35486350c6e184433c8dd30a6614e445680ad17a6140c2b081c5127d2f4e33c86630d0a1ee43df87950d8a178c322845115692f2e33c867717952bce33c867715e62d843148bca95e719e433b85d30bb22bcc5e98a8b15d62c245edc3f1044a38f25e9c5d317b62f4c5f0c53907060a025edce3f11792f4e31a86370bb2174c33c8bd30a661a645768a7d0ae6353411286751a3e392c18f4bd397a632f42168a7c97a71aa46ca4af396162bbc54785330d52358c159838315e52f3e33c86770c5e2f2e585842d15dd2d862f88b0e84d3150c071421b84362f4c5e58269179d24f64af852112792d4e0cd8e8c826b066c0af40eb85ce))) (q (ReplayFast.packedGroup 6 0x173434087bf0d8a029404c806300ba10dc2438cb50b621bb425586450c220e643cc84fb116116c62e6879f00c201743f587d50dd608243f8823b02db0ad437940a18fa6000c05087e1110e3cac72b40a18fa61e7c05087df07a21faa050c79f047e028404c806302da1f9c09381c90a0206a42d88bf682db000c72e8879103a1ac466e851f110236440b6855d0006147c2988880903b1e7c00180a10132018c03081271c8e07242808c230b6330b42d88c348fcf018c02e8b888fc7000c031805d111e383447647d396e61ee43c185650b92000c3f1858f07821f843e947e39d8e000c43c87e180c6017421a47d39b523b223e3c0a5013212aa3cfc32b003d1e461b282888de719dc30989ea8de3182c3538cc88ddb018c02e8e0c8d1318341e886ec86670f046d442978ba6171c47d414d8c9e33c20a5c51f118104ae2e98e3f1161007e00f814b025636a43f3851f0fc104ae344801f02961fd40a68e510fc619e41e083d10fd6036c3f7836f0f561fcc3f885d3175d007e14b8333047e394402f805d025603bc378806100be007c412831d19760d9c3e9401f824a018400f86f305ea0b6478446f380c2017c391873d07120d9c18e42978d120494050809900c2017c02e8b71025607240b0829718a2229c26dc51f11950cce02f805d021204aa0a6c23f0d1205340d1805f00c20c741b38aad0006018c0a587df066603bc08486f3058e13ec6e4887c8667017c030831d06ce000c47a8d4710f9053602f805d029a2dc43ef423f90b20ccc11f868910ed08fe3cf88730f2221b42e6833301460264031806100ba136c11f81e9056a0b5c10488690d9e1e0c3d28ded0c911e46199806300c2017c1c7831a89b70ccc030805d047910863058f468733018c0308cac86671e4442c8333073221ca19ac6130c890cce19988d7024e14c4431851f10b50cce6e38335066621da19acdc710be0cd4210806300be32ac65184db181910862e687c710d90cd6292842110ee371c199c33506661abc19647ab80c601842bd862f0b8910863d5886d0f8e1494031806100ba170c71e85c10c2221a42b1842110be19e46608e4913d51f1e03180610ba638f443447ab8a4a1eac30888d71b6e049a3d5c6770b9a1a043df86c50a4a1eac33b85cd0d021efc36286a910391eae093836110b51e8e2b285c70b1d1e7e3c88859073312741cc479191ae049a1ccc05d07311e1612d834e8eef013473a434d8c0e0954472834d0ce21a4434a8d8c8ecf2a7c2ea8b388eab14f40d6473b932e13dc4bf47358a42282238fc613089f113c32240e181c2132c00745ad870616b2388c37b0da91c36013801f05fe03e46b447099652091451d470795462d045a68b468dff01d403d8bc48a1b143423d83ba890713ac737867309051b2e28f8ada8517182c14544839cf2120a02dc05b08de349a33fc10309a1197630f85448c7b1aa47a644c98992131c015461f8d521a72300c6a905023d142ae45dd8d1e1a2c1bd8aaf1d4e1a722d9c7830f2a387c22a83d48a6b181c305868b155e0dec126852b9eaa1a72293c6770f8d144e14a847d1b191446251865c89eb181c2c182530bf513561ab82550f5512a633787cf16d6145224bc6531a220c5a227c44f0bc512566fc867e84f731f45eb8c5b18e2310413d8f6286ef1a741bb869e88e313544928a9f09ea24c2002cc87187e31fc63a800518910d4e3558352885f1a9c3d1442384aa1f5a17fc32305fd1076492894b151213fc57f44198ce216fa20bc1e91a6d104e2e5856517f5103612985831e59102e29882808813094c0f3440787023d32201c58303cd09261d6824907f10fa625c88f5023a370c08143e78c5e35e21f2cef70056160c71143a98e1a0e221d3cd130fae11f422243a18a6a3daa1ccc063086e21621a2c1fb040e00aa163c3890e7a1cfc39187bb0e690a8e06d8a3a85432d6c4ff427d8c4635fa136c67307fd09262a08dc4846f19c433981e305523c442df42358ce216fc187869c846317641a2410381ee040c01541db8af6180205dc025017502d605a8cee83971ad45be41058a8e04120cbc327058d06260ed8dbc8307180c293417b8d520e620a2c6051abd05063018f5c81db12e47b040d7832e343a06ac3591e41030633b80d68177006478140b586de3aaa04ac6a71cd501a61748c66807f144c07640358a222d4a007c04b0e75001e0a2803e800b072c00787a10d961c2438f870f0eee1d5438386ff0e2216cc14e846f03d208542018c6f006a2f54024800508020f941f3800707560ea40348b9701763544642827d04ce18f42ee8c5903ee092433c801105b6393a01ac0950396003c38787550e1216cc14e846f016a1e140c48c84800b072c007870f0eaa16cc2018c6f0e121c7c38386ff053a07a410a80d518f602342c380bb018e00d4002800704ce07e205dcc63046e030432080bb1aa103561d38034812b16cc308821507b6170c197408d80920ebc1ec40058b6638d438787550e120a74237840318de35cc5ea8c85016a00142068c76806b1e442068c84800b0e84637879f02f60254046818918fe0354203863b006a0f941d38c7b08e20a8c2548c49085e00145cb403581aa05ec1d08c6f000610542ea8b97199608c411a8c49187e072c01a8e350e0e1bfc0fc826d18b20a846908d4f18f6320c1d383e90306) (q (ReplayFast.packedGroup 6 0x132c40d846d0ac2300c24380c907763d9c0f285ff053a07a471c830904f50a763e9817f1732293c7488ab282ff27345d289c880b714e429b8381015a02bc0d9853110461a640af842d0d52025c0918e3b183a22041878303083220946158c4b180232241fe839f02fe0a742d7805b18f1220674284cc810722040e786a9012e221c041433d8cde0cf2443c539085a0884267866f0ce6049c18f40838d5214e429b8097085a06cc05684cf0cde19cc25f84bd0c9e049c041831f043a00aa442c2391ef208f2440c1cf0a7214dc1c084cf036602b432780c90fe11f4e4c28c3312c9180626781b31e4e05ca1d5c1f31309073e35486010d3502a605380a8833306646ec40158d52025c5088aa7154a2934494887d002a271a04bcf1f19e204040dd84d30ac2157402481d11bc9005616d842d150219e444488850d5232ec27d87b90f6e1f0c68387230e5e1c943a180ef01e203cc69b87d306ce1a7c2928531151a12cc3d884df09c2073c1d58d45002a01fc04b47d391260e243e9838690fb042417f4879952e147454648218fe214e4410437d8d0e14e41be47f38a3e270a070c7f314e1000e00180e08e93000c3a4451980061462241c0030905132600184c88c03000c300467f800619fa1f4c00307d10f9600183e4801f000c007437780060dda1a2c0030689040e001810290ef000c5d3487380062e1a089c00302250af600182bc830b000c0c2486d80063292162c0030589062e001818a90d3000c6dc47e980061fa202cc00300b1218e0018dac8ea7000c3a9485f8006302242dc0031e1921660018dca90af000c60348538006390a426c003126d0dd60018374908b000c42941c58006071206ac00301a906de00181b6907f000c5ba483b80063bc21bec00306f920960018ef69047000c77342ef80060bba36fc0030dbd0b0600182c08367000c0d940f9800603e2410c0031a9d080e0018202815b000c056481d800632f2015c0030055206e0018cb89027182c05a480b8d4e0dec5b7805d1d461a723fec60301691cc61ac816f0e6231323fac37b1ac51fce28f8a8a8fe3000c3548ece8fdf0b940bd846d0b791fae41f87888fcf004453f47e399aa1712029c62300a51f860018281070622d23efc3631b4d1f5631184368153000c0548e111b291f4e0a882b903460d544c042ab84ca3c44155869c8f9b15ec7a0439780060dcc1cb47c79422174c50a47ab848a32ca3cfc0030d4e3ddc6be88228e2b0aac0f287151c7510be32a842f03050dbe00186030c461a9c32b836f0d3634c436a477580061a74698869a8ed7147c546439b8a661d3a141c28307351d3e00186a91b6e05ec14086110566206c6ca41db8b7a106c66781da8e2b0eec2868d608de71484545434d86ae0d32376c3d7160e134236ec7a51ce516c600184c9108a00aa2acc3591b15155648681f31251136e1bd8bc6895719d4238c0031aad10f600185310c0210de2988db6885f16045ab441d88e210721c6c2430db90dbe301842e865b18bc34d414986e6052214bc6070d2108fe2bd862f0bf61a2c34d42059e4a05e20b6c6b116fd052e67e87cc82570374091412781ce048a05cc56b0e29000e1c680028147174c5cc40a181de12c426740998d6a1daa011c1090045018e0848f6d060101866d38c4c80bf184c739405d86b22f92018c5cd0de5008e180867309a100863068cc8803f0814180401783521542001c0a1003e1e7c001806300c2017c02e80990b8618443d58e3f0b8239bc0518017086e1f7c447887d111a221c27d86790ba63a846298bbd13d602e401840178146018c02f8061013202842e08e6f0ac619bc3d58e3f0b861844001805d090e049c00b802110fa22dc458812b086a19141e08e9880431e7c031805d0cf200843ef87f10eea1faa010c48719761ee43df87950d8a19142e988e70bc6297444a843d1179005e3cf8023002e00843f988b911fa32ec3dc87951dfe178c451843d1191049e031805f00c202642e1838f169d028e031805f00c202643d58dc10b860e3c001805d112210d421b8d29169e370445385ed09b50266050801f0f3e1fbc6e088fb014613ec04c40a38146226c354812703461574298814a824f370405186a90006222c02e8063086e23ec21a83c1047e23dc3cf87ef024e15546e388b3197619e43e1874300fe202c1b2816d11c6174c6648beb0c0e23ca0b6c60d0ab1049e6e0806300ba000c445843511ee30d414b83d111c5028e02e80630006222c3e384368143007c001836f11161f9c410812681333944459401f9b82028400f879f000608fc051809900be017444887f511e205b419681a9024e1f9c16b874f16bd05b602e80630006224421b8487086a0f042b285a90f3e0184255823b03d2081441d85b112021f9c0b645b18b520a5c26e8e4510ad12ae15a82cb12020a5c4698648865b23c42b2805d00062244051809900c212ac11d832d05ad12ae478881300ba018c0018891086a0f0411f81e90b2a1e243a1807f12020cb63f3884c8467181c3548cc882db394419640a588a2368a050c06300ba383400f8dc11559007e3cf801f000619dc3e980a10fc6173434087c30e8602943ef888702da08cc10484ab0ff905b62e6806100ba0bec11d816d111912ae11f805f00ba0ae45af807e8733181c6ac40a58cee08fc3e980a10fc6) (ReplayFast.packedGroup 6 0x1f24122892c846b188c32b41258a761a7a00fc01f000e1a9c1c88b6104f60494030c35900c10496092888083fb091474a4125824a1a9c5b081fd09721f4c0f98ba51d2e0dbc3cb88f509721a9c07d8107054218746bf8235087618447658aa885430ff411ac6a70c5208d443641fd92ea25944bf896d035214740fe897c824b04943538b61083a0a8419084210e7a1ee465d8b7b0fce2a0c677836719f22922210c7231c061f4a190c9ad141e282c0f9851d0cf22d8c5dd8a0c854325944bf897b12da14743d48bbb12f909ee00f83ba83fb14ec14281fd0d3d007e43e82a1000e05bc39887e10ab614c400f898504f6273450b8ab1152a34dc12287270e8a1e342838d14803f001c0b7842d08420c8400f84fb1415007e2168007003e0c8635387e10a6229dc12286010f7232ec19046018e5e1e5474a8d150c221a741b387c9067e141c4e1401f885a001c4d68a0b173207cc3f086790b922d8c50980ef016a005c347801e884325944bd898312da1f8433c8cbb0ace0b6c29887b70d7e12cc4be42a1800e0a8429887e087231a9c08483630fbe108462683908ab71a9c31186030faa1b5434d842f8e2a10ba29ac8cf015913a640d84ce87632a9c5a88a968753091468a42c9857e0b2405643978d1a1a7219ec62f0d4507460e8833d0d3d08165ef815f0a720a020bbc20502ed0e466c884cf09a612fc25e83d909d20124102433d8bda2f7a003c00706630d7c1cb429d82be3af200fc5370a721802003c01f000e038674380e0803f1abc0038359003e0a741728391053a001c1ac801f05ca0eec19888810ba6221a198c0070662007a172c1010d5206ec0bc85611da6134a14ec01f000e0b941ac829d07210b960038359003e0a740808cf305ca33c42698673097e12f41e0845907b221a402483cd10f20c642e98c97175e19e4190ca7d0a3e29b2172c15d1bea1d541a68448853b040435481bb1ab215742b08bb70a6e2e4a00fc0070332001c00f829d189a0b9420e84b911ea133407d810705ce0ec41f242e5877622042e988870d0a1ee43c182e502120c040f48eaf0b2d0a7611c829d05420c642e98320853b08e476e842d04720a841ac8d590c1e0b943f7830103d20a7418cca7b0a3e2a5214ecba514ea147c547401f800e007c0ccc39104722a4c28f8a78803f001c1ac801f067a0eec557825104aa001c1ac8aaf04860dec02e82e70332107447a84b9105a0c6408384cd07621f620cccc690ba630cc342829d192e1ee42c587950bd211540cc8a70867b001c1ac842d1ab20b9c1bd8cc30a6a32845e142b389f629b2150c76b14e508e625d8ec2803f001c11c82a1003e1f4a150c359085a3564303801f139a243415089c1137e156c33c8cbb0ace2ebc3dc87bf0f2a1b1438f89c90e9e14c43f94239938e007e172801e835f09143098e07107a39ca070c0e10a42066628e8a6e800f370400341158e6a283a016c1151a85005e1c0863c800f001c0cc887d035e00b41d481eb002e0cf46784017938e2a5c5268aa5154e07ac2928b511252005c077833d099d005e0d48d430ebe1ca4321877d002d06be43e8199000e223c11c8cf10976074479c800719e6040425e81af09a60acc1b284e98eee0f620d7c007097a12fc25d8101111a0d940d780871ee508e6447887d0332001c27484bb1e7212e420e81d1097622341b28ee901de08e2274c0071102001c0cc84e9083a14ec2d7c0e10a02363a274c00710fa133c08380ef099a0f641d882d910410666003819907760ea61d487670a4229ea1d4c5d3072329e42908a9c83fb05441b383a88333001c0cc84e9020233c46c881fd09a50ace1598b990e7613cc4bd42b39c3a27120fec4bd097e19cc080845907b221a402481af0d1a0d9434d869f19d207f4159864f0722086c76f44e9883a23d425c84e709d203ec08384cd075a20ec007806903be38cc351830b02fd066643e8199020233c46c884d3097e12f4080888f000e0f6402481af06ca222a0ccc87d033108e64448e01141a14745074199911e001c0cc80ef145a08e20cccd91099e134c63484bf078206642d7862f0539223e00383ba911b1a143dc88890b2230e2445c88718d122266f189c4910f1f4c5cc889c910329ec2908a9e90431a143dc872305ea1f4e4e287c78a4226fa2ddc5bb0d4516be06d83fd9532147454743bb9d122a5a1d5ccc51a221a8a1cfc62f19890c865cc8ede853b1a143dc87831c3e2a6c28e8a9084f70eac4e641998d461a6c5ef868d0332360211ccedd1e2a380463440cd847a033411c417f847a08e402180cd819a01ca041cca10321016e54c84f3150500b63e38a16800f10b4041800703d621dc11285c119be0eb400ac4bd0999001e216887d0d52025c041805b039e14e407d8123020e005434e8007013a18f415382b10c6601cc18f823b05b207a40bf8e0f18662ac2003c87d0d52025c0e78083085a016c298853901f6057c09185371046001c18e8c6d1802194c01683211401001e0838007060a087440d8880800f14e421685370a62208c07d86a9012e048c083831f05d2084c410823b000e1fc2016c547036602b4615838518ca3de40638b9b005a2f5a02dc1cf0d32020c02d81eb044a21dc2df405b802a073c29c85370a620e0441180ad03661a641b3808301f6057c08386a910fa10b402d866f0ce6))))) (q (q (q (ReplayFast.packedGroup 6 0xa2e3538b6110fa16b449384b919e635bc43982d707961ef441d821d04760a2c03788448a6b06d400f85d70ba2148456b45298c223d5a270c50109e6251223ac4750cad0fbe6c883ef1b51137e2908a1e89533514271449b80320222022c04501123af20f2c1e50bf9120e6478a9a88ff01240bc441187060e041b143f7897619d21d8c68f1e790dfe40d886286c7126c25080ac86470e0405643158b8616fc23f8f5085af3d7c26742398d622e320dac1b50472120a145c65b199608ea11cc007036a18a419c41b5836a001a108cd3f0f5107ae165828a836b0894314868719de0e0c1c085bf0b8615f423f83f71d4a02b20a4cca1082103461bf8a6680bb12ec06840599d6e27c2003c67d000e016402e81eb029235bc1e585c90ba619f467188f501f612a428f8b1c8293001c02e85c90ba62cc433e852119c5017600385d7003e130c02cc149000e016443e89fc80b3001c2e981490b9201642f88b050cfa06d44b184fb00ba291c11c8363163906d60a4867d03d603c402c405d80221ee43db872300b905360bd80170369052602c80070bae007c050c17b002e0c8a02ecd09014234dc2c48f5a80b3001c2e485d300b201745984059800e175c02c801e82330ca40a440f98ce62094079c3d30ee101963378877099d016602c8331000e174c112886506360194534852114ad019607c80070ba6046403280f28233046457e84fb12b9046628084f3129103ce6f889f680cb001c2e9806515fa2cd452086790022159c16d87a90f7203bc3d8818d09662c3a032c0070ba603cc03285211579019633c80110f721f0c39187430a3a33e41b3806503d22d8c69b80ef031a28da079c92112921ea4077851d031a254a02cc225065603cc1f58071047a0d147ba81190662084416b8cd1013604040a64007800e016433e831503d60ec46b788f519c20f2c07d84a90a3e2c5a254c0ed104a14bc26083e509510ec61d88315800e0c54241c22516ce0f6607683d91add10c608f8482862b001c02c83f11ac614cc3e784ed062a17021cac52f17150b3e19382cf072906d635481b5103a14d21f7c3cb02050a96346856082330a94153881681e70bac08c4007800e0fbc58180f30cfa01640f5843d162e03c44b08cbb0f6e1c9427d84b30be22cec35481cf0a4a137c2d586bf1eb60b645228359155e0dec7178d4b0a560ff62f7869c87df001c1d8c5cd00b210f4589867d06c7147c67040f390fa27ea078c1bb065601c4560400780b205ec0038b030cf223ac47785a9044a03e443289fb167e0d8c58b84b30762258418d84fb1976291468487b905b603bc07980f10f62158c2b785710b821adc00e878f07ee10042ed43b18d52136c04b4363887a0162003c5d900b205ec00b8007064706cc17fc6a90fe2157429c881c84d31aa43f881b51039016602c8b2b07fa173459384c300b22bdc59585cd164e03e44f8822507fa09a44ab8cbb0f721c8c17f8a3b06370b9c1ac8cc306f60c5e650831e85ff350c077818d188509a65668f19185d03e607f836305c60bfc38683231ad2089407c831706362d9c783418d897601a426883d3079600ac431857b0175016602c813b8a422b6a086c6370c6a02b202cc87d06620162068cbb50f79016602c805d8cfa148467040598aaa0dfc2ec83b1000e0fbc112805d00b20d9c1c18381015a3adc037810d03d208ec15a80c701a20e1c39e873f0e461cbc3dd86830a42199417a80ef02e205444498a1e821b37742ad81a303520ae448f890b1a5e0d940428aa080b317641d8805d1d6e176400383eb07de0894086842107e20ce433786710afe18dc134831f015a047c0378185027608ec02c8430827721a4007c00f09a104360c684e10a52019636687c10d8e19e41f582250352235415a823b00ca01ac09d8825021a0c7a294c5211271063611285d903d20634270c5211571063633c86cd16c61ee43db87c10f861c8c39286c70e860bcc69b866b05b2214448f831f0352069c67c80f3021a2354270813b056e063429445558bb2001c1f78225065601c47ba85550dbe2b022adcddb070d15567768cf086ff148452a405d8b9a01741ac82e70bb20894003886507de2abc661837f07d615521d8c67d0762140427989430987130c2104555989a09640ac8345015a150e037854280bb0dec02e851d1625130e43b88f4885f147457643ef87de18d44194421844a396a1feca970bb22caa1ddc3f102390df6261886c86a337fc35f432183d20c02172c4430bf109ae35a81c104d5098e3f18d78833f078c13140e185ce067c0cd8351063d02d635386230c0610bc36a401f9b82007c0038023884e0dcc353835f0c9a1cb200fc01f04f6001a00fc01f0046220200fc0070d4e007c01180971261008e05a802301c109ee353806197720182011c0b5000e008c3538c930341008e13d80070d4e02d4649801f1206008c2aa8ba506fa24aa011c37d1256036c5d283c103d2008a13dc0070d4e02d4649801f034224a20dac539036906861ac82e4816b09ec05a887d000e0c8408a87d3054204046798d9103410e460f98df90d9906861fe86290d0e06842a2847f10650c8605a80070d4e025a150c56512f109ee05a80070d4e025c1dd40b590fa007c0038915016a1bc448140b5921a24a400385551a6e2e94390892b1a5a33bc05a83670c06) (q (ReplayFast.packedGroup 6 0x5dc02387d4910f0d9c7ab441587060c7a1d5ccc504c234441d580a7082921e609380ad10d30e0429948518c5e1f5a32ac3830645161604d8d9c867b160431185850ca9098e2bd8262847f08fc71d833c909b1d6c3d746338c6618c405642ab83c60aaa40ec3c50399109642684248ac320742b0484d8a0213cc48c463f95f613ec4ad45118c7e09c221ac3eb00550b4e1698510880b10d420243bf877e00aa41fc5ff0bf218cc6ef43a7874e0ebc68945a38b4617fa41eccc51a221a72419cd5918d1197612e8ce9014e02ac319865d0d4520861e98d96902f14fc77e46d78c6217e21dcc49d077113260c585fa877f13241df42e588e20b9401545858d4e2d5c34d452387661612040c0810a461b5a2dbc6790cee2c0213ec5650b6d02d6353862304fa02d23f9c6a70c4602d605a869a8fdf11c41fb47e7907e13323f1c4cf11ea3ab23efcd6f08391c1e38385968fb30edc66b8e828fab05dc044809b02bd1f3e0ae84c70886146a3e6cb330a422b8a0a7c06d029d0efe22183be8e0f373c383479399621e4a310c7d10af6188461b47b189f6140455b44c5850e0a4430383fe804f009c26247a99ade0eb41ec47638c0619821bec76306fa00aa3c9cab314f6123454f44ff8c421f32202c405003d107620e892509fd1e3e156825c825b30d45de812d18151056055865c881f105420744ff8f1e13fc278894a8f1f257c27c8afe8efb1294202440f973632042078c7889131224574474f8ea6209471141d1897e0742101c203158a147456746e382021d3a343c6791d3e042a0d6c4bb035a0ebc28d443f9a2a3a541d1846b087d0c5633c8bac85630894343862906290abe15782b10d39120624086e28eeb03bc2a943bd82ba0ef23b8c6a70d3d0a6630681c4839b360c7658d15053207322cec59d1ab11dae27e84f715f10d462b383510b1d1d9e2b389408eab1a341ac80968e9f06ec1b28179010e388467841ad89763c040d6473b926613dc4914735922e147c48d47298ae6388a38fc10701f61d4a081c3d702051c5668e8e1e80bf017c4c3470d810a02b2228c3630cc10f5630983d508a2191237fcab90a422bda30cc56b0c320f8c2da46f99036094471c43fb9e660fea29cc49d0a7103861bc80e08a231ac4288424984923b32004c091001109f6353827c8177009c05d410f80ee1bfa02bc057021d191e32385fa80ab01546dd4009811e0022341c4f71d5102e633d80b883f319e47ac4147828e07e233fcda918bd0f0e1e185690b1d0afe354864c851f0a4414782bf04c9193e64b8e1f0c79132e26586748c9b1f0c3a187bf0d8a0ae47058e72833b13f4281819c8c871aac34840df83823ca406f8ebc8c7b31ac621462d9d763afa144c68b0d1a0a22300c6370b7d071e35a81c68a7314e445d45fd8096134a2a8c83b0796215a1adc365010e0d6a161c49d0fe218b4161865a895f12bc2a8441f883e395a2f7c6091c260f44797866f1c2a1d4a212ca2b09f62472101c51f0a422c2a084cf331075018e0848f1700c6133c25f8202882b10945ca841518e516867458b2889bf137c51d400f830a16fa003c007001e15d430281451e660f5c412867517ba206a007c007001e16840ff820d103634322edc9bb0a4226da2d0c007001e0dfe1e8837e8b331aa4010400f800e003c104860d0bdd003e0038463001d040e1e7883a801f001c2ed800f06e2040c1bf83d7079e20942f7868b0b3219d42d0881b06f6344479645ef800e0dfc24bc3cf07ae125a2edc0070b8718247988f33092f2f7441d4103800e040c231c20d03fe206c231820d03fe06d640d88250b85040e1958007036a0f5c1e78825020618342cc8675103608740f38d1f06f6125a081c007036a0f3c5ee810307ae13a22e1c7930ce916ae65080eb81d60c7a251c0cf06110e4635483910ade3ddc25180ac822f045c6b3869a8b530e0c5f845a38c6211122d0c52b0a66029c09345898ae638f41d68cde8afb1a9c32b87750cb1003e0038de9001d0c261208309047515c61eb83cf104a388c25c8f050ea514ce18f82210a55003e25c80070a660f5c1e788251c461d4c0078f048a6714cc00344a390e6128c6cf44c5898a3c122b7c3810c5a3d5a007c0070ae63bcc25c80690652399c007822516cd0ca61e783288ab714844fb45559576147c6d48aee8a6b0f44299c4cd06fe11ce25e84bf089100561e88071002a11ca0dac5a30cde15dc0da445f8d6a331a1cacd7516d60e52224c20d03fe00aa1bfcf2b0b450dc62b98e6707ae0f3c673837e865315cc1eb837e80230044799859f0cde003a145c4b9074108e62ba8ef282370ca41b8811b063906d62bc867e8023169c2d083d70ea5001e00381b500221ac47bb8239051612741c888730cb62114037843887230e0c29c869e8517004400381b5003e175c2e887e10a622c4c28f8ad68473004400385ad109a14cc11c42118d6204040dd809709a615841ac8c931da900460da80070d4e0dbc0088391003e21f45b08061051611244f88a3b15ee2b3428f8b091e3212ec4ab84fb042111262e48b2f13e626a451e8acf03e6117a1c8c5d70df10046003836f0d4e06d429a887d00c20a2c1c88e8b0d4e2d842908c6b1572275450f898d0f8a12ec27980110f521ee4077872f08922d1441543918b921a9c5b085211576263c510839113ad) (ReplayFast.packedGroup 6 0x84e2b982130c6a18bc536826f064a0b9c23685c102fa020a192c97b042618bc542857314160e7c1228dc1044a3cd454485c10b120ed40038c6108aa3172162c5210d5e29fa12cc1e90291084e1078d011501083e2c3801e831f052400f418b955e0dec1cb401782f62f8400b80ac82ab083c100802a8263182435381310e6e188c23d81450cae1964718853f10b504c640684471cda11f4350404b844a019431485be808f21dc2684041894e084c020804f04ba2d6425382130096011c098855906b20104027825d03ae189c12c81551ade01842688c9517a219cc3ad8eeb064a3a0c0c783630865055630186b3031605c46da8155058a0d8c312865683171acc0d881bd031504c613c84a70426012c00c868d176a1f52097c12f02622dda253c5ef04bb0974358827906b238142d8425d83ae189c31f825d013a02ac2538f368c7f0d6469d85b183ae21f42d84627989a398a13cc1d704ba09e473186270c061962109c1d710fa084a319c1f31ab918c60808755037605e21dbc0070d01045e1db811684c718bc13145858b0a3bd2222cb810889186669582f88bfb001c63445b184262ffc2fe422b84560a322d4c25104ad16961e88daa89ab19bc37d881a86931aa41a444c98c0a117a0c5c36303150f366d480b70ae1046e6f9837302361692095c0d7025605ca0c5c6030316195a1bccd2d0c22221c3e442558ce60ba416b415985ce0b2c30584d51b12239412a808506f213242c0815908e20d1404383cc8b4b27647b484e5054d13be0908195175613ba206c2e9081915fe083877709a1100e69a8b368087041c02141d985d208740ec81e3080515e608388208abf34e459c43bf9b2e041c07d8471077d0b5e16b8550846b1b5430184110469070e2458e8e8237089408d842706e6070c08644898f262ce42448ab28abb0b9c1bd8d88881b07ec20645318e221fca27fc53d01590b3e3e385011c49070e0e182ce8283050466a84fe8a33094c286405b8ed6016a289c0510aa10f4e1288f6480d7021c39d4051810e081c03583d3020e014211ac6a70469143637a85b0893703bc6c8889484b714844e840d584b60352054c19b01510116022849b02bd096e12d885282db180c0b6449788b22ffa227c6a70ec510de354832397c218cc34d869d0a6e0c8a1f7c4bb00d20fba20acced16e508e63588be10c4608e20a9cd89173a054a205c57b10c510262bd8420847315bc11c869a867b0cf40c143338666036a0b6c62302d90fce17383f68757365c51743a78f721efc3ca86c5089d0dc6112823d80e208f2153c327044a276441b8c908087010c6cb429d8d52157a14ac67b0c31095e2bf83f28473182c3cf422790fa1ef20f3c88306e10646317861e82ff0a54289844482ef18fc2798501128d053e46c8521113d05260028103910615cc1128e670b123bcc24240b7897636a4034832881070d64557400586fe05240818191094a02dc1b280210dce0f5c1e781e7104a053c002857110762494012829d043a040419581770496347c2d48085015a1a5c34a82a6800b05fc0818191029202dc1b280210dce0f5c1e7814f03ce0f5c1e78825094a15c441d8ecd004a15e410e80050996020c20a884c829f0d945578251107502de0a4867d016e053c64a87de829f02dc0a4814f020631340f383cf07ae33cc67883ab0ce60a7441d40b782060524626887d000e1a143dc87230e5e1e541138da91e2a080c64b8c5f05b6336405b4227989a0f5c0f38f150406325c62f88951c020914415856b01de1f242f2815106ce18441cb87ae83cf0f3c1eb882501761d4c1fb41b78b0a14620c8c60903221c7c2d241918c12125a0a7c5711249040e3b4857502060f5c1e788250cea102440d4103829218143b48575020605fc43e800704720f5c1e7882507ee19d426583a70cba12fc121865304ae053c49286850f721cbc78a8c5f0f92361c1b38151063e06446488f4a829f12fc1fb832b1a3e16a42868bdf19ea1a3434d86310c6606dc0a7414985f60e4421b81cf0a6e102c354802117c210b40d08149107a0f5c1e7883b104a00942bc81e7099621e40af8227037e37943f844378d5200845f0842d0342052441e84d3099a041c339829d1035102e25d8437081614c42ae8515070211f40d941a18d52068404b455d886e102c7a183811aed0d2e09f8c910ab90c5e1738317069511fe10e86f881fb03f423f41038ed20f3c1eb88250aea1d3c081414985ce0dec34e85330292049a1a4c2e706f61a7429582ad069100161958d1f0d2a001211cc76904721212241cb3d0905102610e84088e9f0874456472d89663d6a286c6990a1a17e238fc66f0e3e1342075c0d701d505fe1bf817e890b0f5c168c3cf0e9d0a9e766844b090905fe17d872d0d560dcc21382a705a205fc7aa473b8032041c0bb449b8936037a022c1c106be01120bfc225064e399c0bf8eef0b110fce1748af286fb0df4015867307e613ba396c35f0d560dcc396429d843a364a06fc1c101be0a72159c73b0a060aca3e3c7c719e638ac48948959d663332449c25b1075190e1af86429123056473b470599e624ba373c6e70e3e1c12447c6230fad22362458e271389222e1b387c88c8f095432347c7911613f43e3488b93c213dc4e244ff8c0613fa444c7d70d7209740558e30909b057c6c047d5909a))) (q (ReplayFast.packedGroup 6 0x2c2118c1390c0e04f44f983e718be12ec2bc84430815082613789f0827b04f4104800713f1082609e813904123d4c35689f70b9e0f444e242098d5a117209ec13d13ee061e3788138827b061c4f882090279061e0c389c5027215944e9841311b61e1c30987bf13ea0d9414b86a514b627e2104c2790271061e6e089f90272061c06d8b730f721efc36289d30782116c2d98c5f0c8a27d46cb85790c22181c27a80fb05c9061e4f883d113e23d4c09cc139027b37044fc4139827227cc4b5818713e2036c5b987b90f2a04f44fa8c4d000a091468a845513a504f609c89f3030e27c45b987b90f060cc44dd896b041208d409e420993e627c45b987bf0d8a036c2e489f7196a116c4e94187827227cc33b896b030e18140a4864303d226ec0c689f70b9a07f634087b90f7e1c5c0e6c6c519660e34739418d8bde09744474187827227cc33b896b13ea001c626856b0d0200143dc87c3048a1e543a185270bca27dc3088ee10c120c9c4dd413d938a104c4e9413990ca012c4fb8007027227c408889f4827304e4302825f0486217c4fb896b029204a432181e9059e37544dd8cb30f361c6209cc85f13ee25ac4fa8007189a0014122814903d20cc44dd8cb30e321c743dd87ad0d021a147398679059e184473089e08223274c0888dc10c2627cc2b385df13a627e40988c5f017612ec2bc8069086904c64e282cf08ce3862089c4b905ad04462b388db138a37044fc81110cf219dc4f084c313e504462b385df0d020e9c2da40b38c46223c35c8243111604c201cc1f30ace0b6c1228d370e8a366c393872100721c6c3c68d2d0a1e09c42f285e90f9202cc22b829f08d6061c36940f7848a350c10783790e4102f60fe8cf71e1d001643e89b300aa1ab452180bd000a28ec07b87b91cd21c8c17a82dd05b219a408880550d5a290c43e89b3000e2e644b982cb03ea07a407b87b90f2a1e0c425835b072e287428f858f145e0f041e284550976365c6b781cd03c603ec51f87d9077d0446025805481ef21f44d98007173225cc02a8b73102628f2002c00500aa1ab4521800710fa26cc62a8b65147a07a433b8618817b015400280bd0bde28ea05ec0ef00aa1ab45218f150aa6185a02ac23114820cc4502800701ee21f44d98113000a040402a8a3b1bd205242128e4080ab21f44d980f7000e3c5425d811301f6041c00280551ade0f0412a84ab0e0228fa02ac0f710fa26cc70b81f503de287400381130202247478a84bb01f6041c00284011096213c51584250cf23d3c68387b90f7e1f043e1866905b20b743c186c50d8e1d0c2c7886d034e0f1422d8a3d0d7a01543228649027204f430a81110179044e43e89b311ea28ac33c86811a0a1ee433487830e460be40f48f150292365c3b98a3a81ef287400280ef0a3e28bc1d5818d07820f441518a3c804f1a9c1fc82490aee395a002c87d1366370452180f70226283c00380051a0205243088a1d03d2009c5208bc10295009e42f8112800b3704521800701ee044c5078a3d04122904304800514560fec1ef8c9e800b044c51e82091482370452180050c123ccc013844884133704521800701ee19dc0898a0f143a0524245814b041211343088973084e0ae450240f78462044c507850309ee247451584b9029223d426680f70b35044e08982319b82290a089ca0f10fa28744d98a3b0bae0f1c5cc80db12e628f4089819d0d0a1ee4378878314822fec76d848b0cc628fc11883db0b79044e1e380db147a044c51588650d0628fa30bc0db009628f22f8c521122d10ce4878433121e147c21e89108b8329ec4df8a09056619e424a45899372147c4db455b93b616242ad45b593ea16c60038bae8b370f3c22445899db210f44f6456d8cde166c26843e187c215b42da45598c0e1b5a218c0250861116622c84e887eb0fd4444454b8a0a38c21cfc5c7073d15260f987eb1b5d0c9e3538f57173a196208dc327023514661388dfb0e31129e0038b98867705741a6421f856a1b2419d402f843e15342a4802e843f0a6c2a58d2283f707ec10f44818c0e0d9414887b3010e146223ec209051d0c8e3548085064511ee23d843d0f9911ee58f851f15c511b627c8cfe88bb27dc2e389f08867148448943978c161e421a1c9dd0a4227e2162c1bd0159084e083881a833306646e08007156506666e08ab310fa272c0cc8a1505b6084c0f48d370f961cac3e186810cf217c40208a9d0a021c12109cdc1003e052455941e183c2350a020c39700820cc4524420f848a38b46a140418082083c540839114fe1484536404180822a141098a83150e0d0c4bd82b900620b145444423996e149a1a1c20f150208241098433041e2a0430680b18d4a3322020c041150e084c5418dc11512173405886770d021efc3628e7312f6083c540827984120522020c623008109ce0f482fa8163083c540860504262a0c43f887b0c221f5c1218041150e185c30a827912f60ae40588a890d4a197c1b383870e7a1a4439783430f92282a058c2b90cee173434086c3089a1ee43df87c30e2e1b143a182731d6201fc058845d090109e610786eb150101061078a810fae15d435380411e76083c540827905f501061078a810fae108c02082fa88670014544439f8b221b721cbc87d13810d8e5c18316858b0b1453642138426007a192c357155d) (q (ReplayFast.packedGroup 6 0x1ee4397828f84a60a3643e81e28493077400382490d0a1f74679804884e337dc6d08d8284bb01dc03c887d10321d14388884084a70d6469d424f865e10540f1424983ba1404003868483c72064296884083bb37040f18dc103b908f611e8866848321f440c423d8a422172115c51f100908a603a8079093d078e21e88cd0a3e22a20eec8e10a4222a20eac1f30e8905fe2c58f58805319bc25f84bb097a00a40bf806b005507265dd813a8377120412780850a7e13fa0dbc7cf02ba224c177834e832b0a8c6cb4193894e001c0b1887d03261a143df87c30d8a1d0c29081951d62156c0258dbf0666275a0cac33110fa176a0c9c87d02c614042198cf3054a058e43e84a700f904ee1c6807c826f0eb45f3412182762caa08ecca717b2114c65440298052181c2c18253025900760908dc1023e12e400e88f501de33ec07d80f31ade0f041e5802b085a1bc414981e3010617f408e8c69192e317c3808c6a825f1a143dc87830c9d007647a8121003a35bc026c04d1d0904866b7801d0972394c124411d80fa0154071cd430e4e1e1c3274073820e215a01ec23b060a090200ecd6f0de210b407682e905d6007401583cb075a047401e8485105a04da00ec01d05ce047c25c807307420e543994073897203b417482eb00560eb4275830706220c4c071811f05ce0f2c08e812f06ca048409b8073013a09b4146868b16ce14aa09bc4a5081e007a090c4b901da0ba4175802b075a13ac09084e70a820b22097c2e905ce047c1b2860d08f9038e08f82e706ca182c25c82cb051a15bc1ff401d81da10b4174819701c618341f481130ea220b400e819701c6182c17483e91dd6047c25c812f05d60ba4338869b0d3e18e468d837c825f0ba40cb80e307d2044c3058e7b0c1a0bac01584b9032a327400f8dc3081d038e664801d897200746b7855709ce0eb4412401d904a1a2c66d82e907d204bc34582e7023e0d9409b801d02d606dc0538121032609b4115831c803b0ba41f4812f0d160b9c08f836509720074071827102c606de0e488af013a06da09bc2e907d21a2c173811f06ca12e4147816b02c60074071412f85d2044c1758d6f090a20b208fc4b9023e0ba417580ed0fce047c17482eb01da0d9425c802b1ade0eb414b84e70c0e19c434985f8825b168c2fd40e39dd2038c6c0411f91ea388c2c1858101f603b40154027825a04bc09b40119bd21a9c49385ad0c12217c43980270cb2075472b8e5f002219c408f81bb0459075642f824883771a6420f41b784da0a320bbc3d3189904de5b4813717e904d609a84ec82ab1b7c1bb40ff837e133c33981b3002e15bc43440fd803e13f41d340f18636020c0ee851281430d5c661837b155e2dbc0cd81b70d39018e43e855a809305dc21e8177000e012428f80630b0e028464a81bb0eaa33c408080ff078203f440d80db08b203c433c8baf0b6a2b7c619822903d20cac11e40f1829a2aea050c0630092147c0bb8007056603c427d81550782036c0508aba82ab134c6f584cd020e273c40d8c33173207a44c3821d0df228641508abb0a86005a078c007127624cc2b386790d022ebc66087b9078207a43c1872309a637ac266835b01de041c219881b120a350c23f834a80c7012428f817700c60acc64a81bb0eaa040407e84590b3a0522031c0490a3e05dc00380f10292018c66983d11af607a4077815505f21cac3e186810cf219dc050855482ab0eac4e740f18092147c0bb8ab909f603c449c404982aa05dc00381050d021ee43c187b7009207541a885b11bee0b6419086810f721e0c6fb803b07821edc1a885670f2a0e5c27d89df156a22ac5cc825c872f1e0c6fb803b0782159c3ca835b08661f9449a825d9eb20b7422a881c83ab2bc427d89508093161c00381050d021ee43c18c950c6204041e0804908b2036c5d7859703aa2c6a0aac177072e33c425e84bf04ba05240aa81a084bb05dc00383970422041434087bf0d8a1ee43ca8b151586097458b83d5029a2c4a1cbc39715da13ec4a743ab89f610ca1cbc4630291097600f84f715d907560f4825c82ef001c15281d51b22237c6d480ef020201f41e0892502ee0f44380862c83ab0a94003867d072e10742418cf1020221f4258866f0ce612f425f84d300fa0f0434385b1074e05240aa81d5189a337c0028ef904050e9e5f6801e872f0a941cb8d4909f62bac28f87b0872f334c64a8c970d0e0f042d88c42871b350c00242a58a02148428e84f3156a3c64499417382e6379415243798ba611ea1b8c365052d0d6e6fb887d03e610ca1a6c665076d0d2e1a585f100090d2e21e8734838717541e381c2864f02741c084370a650b3e5c7863285470d6425d8df510de05741d78e6d069a39da14dc67b07c1006600c843084e3064c277406b86ca01aa12fc5d30c8909761958370840b10f4102424987a215c2118c5870e0d08262e385b281bb03741a5413d8b9e32ba09cc6070c8d04c612c8d3682230ae401740b18a42001203ecdc1027a27cc03e89f5030e27dc09c89f9000e0444104407d827204f44f982090272181c664823100fa1a944e989c5078e061c4fb85d5111a04e41b289f9059e04c414d8663056a1f6c6eb407d93a608c44e283c7030e27dc2ea888d0272181c09e89f300fa02c44fc82cf07ce1a1421d87b90ec21182058c1390c0e) (ReplayFast.packedGroup 6 0x27bc03b86790cee042c4ef89e917b61084112833913ce19c4308879d0e261e9c21987bb0a021a1203bc00110fa37044f786810f861d0c4e1844d13d6119430889b9105201dc1c58387017e060414f854d0ec901de243848d021621f403e879913be01dc39f87bb0d0232ec2e98433106a0f444f3407790fa050c4dc407596121484561404f99420c1c260403f887a2cb201cc1c10d6a3af405480de803314441074013800200e2004c955087a24f2000c1dd00021ee41db8677065e2194004400b86b23562000c87d001600242ae800b00021cbc0ee83b70cf2004c296801d1091004e004811f104d002e43e801900160004397871700120774009803f0fee2044404852d0ba62dcc3fc8681065e19e42bd8c05100500fe0ac807500f2366441c81f311dd004e38b801280331c5c0ee814903d221f4009c22900021c8c0ee87f7001b0d34179400b801600043978009001a1c44009400d83ba2dcc025832e801700240ee818d0291000643e800b0002006438b815900ea01e411187f71b3220e478d87f703ba064c12988308017000400c800910fa002c03e833b08d1002e1ab83990011000643e803f00321cbc00481dd00ee01e440a834105b20004009857502921bec33a82011035000603b80790e5e0cfc1a086650cd200640ee800706ce002466087830b1e007441382670f7e1e2c006800b000221940fb832f0dfa1c0c3d0874b037216e413e83df0c220f2434e85210d5201f201fc0190e5e1c5c004815900ee01d403c887d0fee20546cc833f10720d9c36a40198e5e14b400c8847007e1fe400483650a420e64002403f85e21cbc38b81dd00ea01e4287822904b2090200cc7230e2e01d403c8019007e013c0f482f901de365c13a807a809f00fc00c81dd0e2e01d403c8149009e08f4287807b84562002027c3590012365c0ae87cf020e03ec1778785005500fe00c81dd0e2e01d403c803f0292013c28788010a3e078c402404f8e2e00240ac807500f2202444b8d9911de180c78d852111a100fe1e081dd05e21c8c38b800903d2062402782f901de01ec01f8605079e0f4460282390ffe200c27b808b011203141ac893f1cee03541a3812c81170774003807517b101ee0ee872305e619a43c180070b2500fe11488088033002419d81590f861d0c3918009003207a40a9867305b219c417a8139177d006600485e1047a07740038c32802721f41204009802600243dc401384a20062004c0090026227c0ee800700ee01e43c1872f007e0f042c785630cd2147c1a088c707e6215201fc4cd0026227c25d851f118d00660a7801383ba001c0048d830f2e1dfc70f83c10f761a146b78048801301ec03c887d00121ee4397879500260cbc00c837b007d0066009832f00121ee43ca872f10fa01ec03c8019007f022c0ea40198032004c19780090f721e5438b81dd02b201d403c803f1b32149c407850906ae35640a7403f807e01ec03c88ff011715ac2f4403f87221dc400880e110150066009832f00121ee43ca872f10fa077403d807911d20904293856b06f623bc29485ea802700243dc87950ede1cbc43e807700f601e400c88e904820b9c1bd82cd0c2217a400986a30cce092445f4019803200fc1738e53189a05dc26a403f83ba001c03d80790116394c6808149041a07fc7888c61007e3072045c23703ba0bac003807b00f2022c182814908920e3c1da8c6081170774003807918b500660ee800700f20dec1c080191ca60ffc1818c5a803307742398148802700243dc879500f601e425d83f71ca6158c2f488e88013077400383b70d0a19dc024832f04a2004c00482e709b6077400c8de9049d00663948b5480271d7437480b716a900260ee83b70cee0cbc009822503ba001c3428049076e19dc33c807b00f2022c06b801919ca2fe40048c468117002c048807700f601e460c8c11089633943608219182a305c60d8b430e1d004e15480130116029c1c080ea8117035c154826504da00945ef831e80270aa408781dd076e19dc197801304c223140458ce50bea1712045c26700160004048807700f6303c60981470431004e0ee83b70cee0cbc0038685009219e40458093011e024403b807b01560e0431b86a304ba304c0048bef00261394610410f83ba0edc33b832f026a075c1548e630e9a3c44785827f014e02ac075810f04bb339441785c4826b07740038685009201ec03c825d00323394630401981ae006409a425d83ba001c60e425183ba001c342842d0091093e3f6850111a10926292850a84831944418423d917e147c44b42398e2e08a603a807904e9078e290843d100d0566198815883ab27d4296885482b309040ac87fb03ba001c03a8079173221ac0f187b90e2e07520f1c1e305ce077400386810cf219dc4308729065d078e0ee800703c61ee4340867910c210b411e41e38e5e0a320acc2290f721e54397836502b221d40ee887d03c60b9c2ae808310e2108c1288d83065e21ac26a8e528453077400386810cf2007443041d584b209d20acc22910fa20640ac839110d601dc03c8711047221040ea87fa845321f440c8159072221ac358887104522d843fd415983ba0974124827310d6064c3fd887d04e621ac0ee81590ffa093a124c86710e209243dc872f0f2a360c147886a84bb219c0ee825d10e2001c138886b0492)))) (q (q (ReplayFast.packedGroup 6 0xce40f080ef0fc502de0c9804b135102ce02480a18c46180c1698436801b0b543dd800c80ef001c27e848e80cf01dc033400180021d1a02bc00100ad024e00086d08117000436d407780021aea03ac0010d6d01c600086e0805f122c4e84023805e008c0388dc1164901c6017802300e2007c6e086a700ea31a424e83b911f22db429b81550cb618a442280cb087101d629c8c6880e30e442f782171515008e03a802300e101d603888c300ed01c6038807503322b24055800710fa27b451b808b01aa0242045cac910fa27b40a481e91a6e02ac39581051bcd01d6050887d012601d44f3839118bd01d6049807514620e4478a40758586024c04581e9029201d2045cd370e561f0c0458d370e561f0c3908d2d01260b6c05b80b318d502de00386810f9619dc02485011bd2253c1dd8b128127024c50180d71889024e003887d012626c45cc86f112e1024e05b82db01261b5419e83670822090c10f844e8127001c05b8b990de2024a06bc007016e2e640b680930ade2f847bb8822816f0b0c43e8c5e812b2c240b1899a80e301c404a81990143007c53783910de50256050814906f6025456480ab0d5202dc34e40ab8a422c3a04ac37b0c120e4438880110ee202540708544814321f400380910e223132048c9ed13462e6458b407180e2024403b8357155e0934173837b0d4e182c7ab87710c562f341608450812302443548357000e0dec2ae8aaf0fea1a7412180490c221a143dc879503d62c5c74a8b2081230d5c3068d591bd2028435380779a062c3a038c199003e0e443538011014100be038809104f201c4048819700ee007c01780ab01b6041400e80d701e1037e1ab86a906f615745b783170d3a14dc4f240db81560d9435481050c76035c00e8be101b61584095825501ba005c19340db8d520d9414b801d009204140d181bf01b603bc09f80df06ce095400b853281b7134c1e080d5002e036c51940df9a120b1c50140dd813a027c41140d78ba61a043df86c50d523b44134848704be184451440ab815628c406ac01d0d52025c0358371009215440038e01004a2f8407782050246073c1aa853701fd02ae1ab86a917c22abc5b7824d0a6e06cc2b0402f80ea00bc2e9801d1e2a1574024812f00ee174c61981f5003a02ac02486850f721e5478a852106ae2abc121843f192d02ae2e980770216001434083570aba2abc3dc8c33161a090c3ca81f50ace16c42f48455087d00be2e98077005e042c34087b90f6e0a845858865161a159c17e85b0805f035403b81970156174c61981f503d21a1452885210f7200bc15087830f2a0ad4101828910ca090c64d843f0c9d02ae05580d5803a0a92055c5d318661a1429087b90f6e00743c18371156a193c33c83c102fd02466e080710122181c03c40919b822a54038807716461a2458c8567012202ac06a87270f0e1b3c2ca847b0782134c266867303f6084a06acd37064a28e2048cdc1152a0244055cc6900a2154412587f105fe12640d940919b822a540f4863b18d2020c0e7853717c210b4354809700d602442a8825501ba095c19388228123134c26783cb01f213a43378f2c80f30d9441940719b820cc40388a950a6a01e2044c7b5196501e66e08a6500f201dc58c89a503e60ae41bd808903161a7412186a919662c4438c871b0efe1d043678e5508f6136c0044089934a18441cf847b0c5e3132038c33100f201dc03880a3011202ac30880d514be001c04840d5829202de173837b045a020c2f982ad0cea361407482bc81570b9c1bd869d0d161a3466180ab02920714072822c81571aa400380a314be04445844089800e292c15c801f0122184405586c306ce0222055c6771a022a3a048c2b9012227aa044c69d0d5200bc5454071866201e403b897d00e226740038149041a07fc0f480b70d021ee4391808905f101c6198897700f202ac2e9897d016e1a043df878b05ce0dec03886a9085a2f8434e861101aa0c7c68f85ab02462ec42f980e681ab0854112827d133d01c6000837b0ba625f405b86810f7e1b1415b82bb00ee30cc0fa899b01aa267c06d83c101ae185406f8385034a06a436c890700e20cac5c840df8c221a8c29286411ade0a9425740d786c2262206ac865189902de33c8677132a267c2048c4c8157174c017810b13361b0c4f580a786ce023e308861e80f3370403b808f014e01e44d28b19147229940f982db057214641058b2310ca11ea053cdc100ee023c03c80a70153028c52f8007014601d408280a8814f26744b880a70542076c4cf40a78ba6024e4d089890ace1484085835c80f30dfc0f48093134a28e453282b90a3201e4591409383d2029c0498970814f029c50182b9000e00bc085800501530afc34040a783d2024e69b872b0f8601e400386851bd20122047cdc100ee2a5400f897d1496283415c808f03d21464548800703fa0246017810a811f37040c78a948117042c1db407983fe18142ba80790289022607783d10e9101e61fa883e80ef0cc443e8dc113de270c00389b900ee0ad415c8969000e01e443e827913ce02244f48b7301b61ee43df87950d8a022c4fa860706ca0a441918c5e8117153c4e84089800e01e443e82250a86005c03dc25b00f901e643e827913ce07a45d289e907d621941a289f5197e012421083f11e7d01de6e0887d1386) (q (ReplayFast.packedGroup 6 0xce391871704ee0be4019808080f7002c19880150f861d0c3dc871714c6268451a8d6d19660d641738db280d709640054039801600e40f48149005e002c19880150f861d0c3df86c5000e21f44dc896901ee016e6b680a71ce500e601c802f00160cc400680150f721c5c43e89b913ea25a43d589b0807300bc0058331002a1f0c3a187b90e2e0d64173887d1372025c4b4402f805e21f44f6402f801a002c00a87b90e46001c1788091189a04c451b400d801621f402d800d162e00bc04885d7004500be00683650c0e2b246ac80aa801b031c005805b10fa0cc4011800d137200e44b480f705720414017844c807321f41b286071ab201ea006c00b0192031c1988b99001a25dc2ae8a0305422194530400d801603240638b99001a07d40f7806b0072008c200800b020a0684354842d0d02241c4ca8ee513121ee43df87b70f86052c24583c70f061d6436287250e863b143d1858f08520f0c0d382b7133e199c23780571cfe0cb2035c3650c0e15740358d59002a103443287b910361e0c26683c10f46080a064c0c70016016c43e833114be279c01180c906ca181c6ac863c8193267415c807701ae2c22063c00b0bb2008a006c00b00b630cc00a800d0f721c6439f87231a6e0bcc51882d906b215744ce8097996636cc6b6407986b207fc78b87491122112202dc0e70015011619889b91a6e280a01cce9b1335002e43e89ef00162c645658c690072008c1e38045134a07cc3988b250baa122c0e1870b056a29940e08352808b31a4565800b1632008c1e386a900720d646ac8c930c0e2c9459185d50ace387c3c087790bb900e601c8c6900162c6456580230de208cc5f08b25164603742b3801711b6184c23d403980462b2c0058b19078e21f44f789a503e628e416d84dd1b3617542e58b23164a188423d400b8016183403c400b9596042c0228b2310fa27bc4d2800b14720424592803914ca0ae416d8acb0046122c3548437013e016c23d80eb0bee32d474887a50f4e0d9c21680970e461db41408af50012149427c83df0cf612a202dc05b0321011643e89ef134a002c51c8109164a00e453282b9004614640f4810301fd00e60118401001604245928c69099200e40638e1101920112063c9a514722c8c1228d5103822b2c011848b10fa27bc14e8045013a031c130826b170a30941b381e102660464004410b8a422c42005cc4d001631a2084c39118d103fe23d80eb035d03de4b4819313cd03c616b801e81d7173c2ec847a8083171c1bc401f9b82007a010c7270e36073200fc01f01d603c443e80f7000e0e4407f8be1087a1aa42168021002a05240118041009201840d087b903d2147c5ae872305e603bc16c856d024e14cc1bd85c081ff0cc443e827912ca27d41c88199000e26d400a82b90f7e00c436289c90736018207bc01f01ee03c400f80eb002a1ee439180ff189a052420b811481ff21f43e940f181e2007a07bc27901d503c607580e78c0a2f740738605021103ae440843d063103a61c88e231ade0ecc1ec40e7841a0522072c2ed0f090256566851f0129038e1b287b30376124a070cbe10d5210f4203817b029a208c06dc7f501bd035e198843d020a1a0435480a30c9a297a005c6050015016643e805881ab14fc3b8400384f2000a05fc01301ed004603e8b37135614640024003802217bc001836f0d4e18247998b79017e12ec348851b097605a426740bf800618243538661072211dc06785850d3e0c243048f331e622f740da40038c123ccc05f810701f61d4c6f080030b3d02fe06a860901ae02fc0b840d79ab6031c6b985a6817f0dbc30480bf1e66111c3538e2f03a2133a06ac6a70c12055405fc6a70c5611d46b540738cf2138a030c0150f721c8c0308073029207a426b85731e2e3cd205bc67305b20bda039c0150f721c8c0a481e900c20be40778d7a80c314d443e80150f7e1b140038061084e2d2c308855b0c8a01cc713807c80e72d2c00a87bf0d8a109c308855b000e19142438df306e6071c153406190fa15cc00a87bf0d8a001c158826f1a023cd42ad86111e6619143458e2700fa10f476e8e09136e19344b34015800e1a1405b804910ca005202dc62f0d72106c1878444802b02dc1db8015087a041433b8679017d00561db80070d0a02dc03986770cf201842db8af900b60054270406180e6001c34280b7076e19e40308af70c5a03f41f7842e80c3001c34280b7009218bc35c88510c0a01841db8679029204a40eb804104c63354194822f0ef901ce03983b70cf202dc0038685009221f433b886513c501ce0038685016e0124432800717321a1405b8049076e19dc33c86650cc6266420680d505ea1c9c3c3858f078201cc26940d581de364457780bf8a3e2aea05bc42d000e1a1405b8de9076e19dc67983cd0b5e13f4281819d12b102de0038685076e19dc05b801f09fa140c6798cea816f12e41db867701e6133c07d84c304060a4c12a87ee80e3060423280bf06da0e74038406180c2001c342842d01650186003868500c2012438886a7076e19dc05b805b16c2050205bc0070d0a08d4024406180221a9c43e80070d0a12e400e80b70a0233cc0308d6f099e0d2c21980b5078203bc14980e2816f21f400e8011076e12e433b807d016e269c593862919de01a41b3837b19d200143e88709044a) (ReplayFast.packedGroup 6 0x543dc87830782163c334887d1c3e00ec4fa402d81de031a000c33100ea174c00a87b90f06000433982d905c600b402a871513e9015600a87b900771c8c6a0402d810e0004171803906ca01d431d86071ab200b4005851d012201541508865159d00b601c800105c619c433980150f721c8c3c1808700ea205c01688650592038c0f486cf014500b62208558800300543dc87230f0600e404380750ba60004016803b005219d42b184d88077288c568887d0a3a27d40058d4309760fdc07785630ee61342016c0010072021c03a863b0b0e21f4016803b0152288c150843d008a2b7a054c233007100ee01c887d005a01d431d823301c2288c1508ade805b08cc4fa4001802a1efc3c587b90f061edc01c8087003a01d42e985671bee387c0f4803b060202a401689af103e273c21e8679001602ac25980170d7e275c16f82e1000100b603a85d3002a1ee43c18df71c3e00ec1e085670f7e1e2c39187b7010e00e400e81ef19b200b44218a19087a19e405586bf002e0b7451080018172184c000402d802a1ee4391802c815300541e080c10cfe1edc3dc81f9015103061e08da91e2902a63dc872314322adc6a1851d01de029e6cb800a810f01d42e980150f721e0c0548e1f078236a401c8075003a03041ab80150152174c3dc87831bee07a470f83c1010e18ec1a484230405000614d8000810f0b9c31d80c900161474023808714a6325406f4047808e19d2043c5a9002a1f0c3a183570426206c04381790346029c1c440c9877a0fda054c0a90072030403a863b01b6136c1a440a9818202a456840c18aba00e203ac07500720cc43788a5680eb00e42c3801d019210f4354807506ae030414b834901be0534022407580ea035c01c40c980ea00e406480d78de22892064c0c101522b4a060c6f1007101d601c80d70c0e032416d8007003a0d943788d5911422af456986790d9a13cc68284950f6e1f0c01b81e903de1d0c4328ae10aca030405984b501b2002c03a80e30dca0ad472a80f481af03240038039003a00543dc87b70f061bc455e8ae50cf2159c17e8e1e819300e443e86f10ab502ae04d80dc8147288469b89d68123147403e4039866200e202dc515001500e643e80910072064c0558007002a2e643df87c30ab61b143a1805a8123024401c819310fa10f42c44091807202ac04881f30146281c69b872b0f860052063cd91001502f615b8392815f15a41d28f5a807302bc21e800b085a21f40488007002a1ee43db851f0072259c4c880c9130e159c059c6790e5900e6057843d0016005428f87b9000e219443e809112ce03241508038815f031c00a87b90e461e0c003887d015e1484059800b017a259c4c88d430eea387a05ec0af0a42001c43e89670542219401c40b38a3a02be00a87b90e4621f4048849b027502ae43e80ab0e46024405785210a3e002c21e81c8815f21f406b80af00961a9c00a87b70e4a001c05587950e5e1e0c01c82a11cb22e944b389f5103e0f0401d819303da02f41d48d6f01661f8433582e10746273c2928cff0001035e43e800701560244064806b018d03264b78591135d031e04881931e2502be301800701561e0c04880b50c4615bc298804b0976079437784790306158c2c18773077d02ae3dc8014812302440c98eb9112902a628e8eb90015029e1b3803081230d640538d59085a0242053c1a10202065400581930a3a262a04bcd5901231aa4557837b06360ff40be408182a206b46cb403f9d6a2b7428f803f001501ee00e86ff0bbe21f400e807b13aa2b745668a1f000e012470080ef1b2231aa03dc63b10fa148402a807d165a0b6c00386791a0a2eec31e4079829a037a03bc51f001501ce0f982ce80d7147c02bc43d001500662b38d430e4e1c6c16d81f300323a4a01cc98f1732275a002c0951ba20012019cbb3044d00be28e800a80470f3c1eb8824801b173c00f400b9b82002c006802310fa170c378802f0cee174401989e7133a00542b787b90f7e1edc391878b0e4a14c458a856b0c7a2f840d0842d01661f8429b894f15da149405683df062a11b414a84b5015e16e473280730c36074c17981f100ad00ce011800b005e174433b887d0d021ee43c1841313a200bc011800b0cee174434087b90f06104c00686f117322622017c00d00161bc443e8023005e175c025899f173227a2017c00d00161bc42e1887d0662279c52f899d1626005467787b90f860d9c1bd87230e5e1d0c1c38c3b14610036005802f04f200cc005800d002a1ee43c1887d004627d44f38edb13a100ce0058023080200bc00680150f721e0c0198b15158e14842098b0d008a2c6a019c00b006600bc00e8023080200543df878b00722bb405c8b130c7a011600e8be1002e1b8c06f80dc8073002c017801d00460d9400a87bf0f161ee43c187b7000e159c70f8edb07822ad433c80b91eb22b1450d837b006100ce005800d004600543dc878316422c5c76d8ac8806308941738362805f00340178039006200cc4d0800b002a1ee43c18007133a159c0118bfb131100ce0058331015100c601c82f1005e003400580150f721c8c0358023029200c41068077057200cc0224077801605241068d3712e200ce26b80788063002c00a87b90e4634dc03d87bf0d8a001c324803100ee122c248803312e2267c4cd87f500c1))) (q (ReplayFast.packedGroup 6 0x5401a804303521d7c15c805d804e01d2012cd6f006223d407d8025020e12e402e816100be01bc1e583e51cda01b2037c8f5006203ec012805d02c212e45f4806d80f2002a02fc1070972139c1d68825037a04dc1f6806d06ea0884484405d806223d407d8025020e12e402e84e7075a0f945b5807900b5017602f805d0101017e1af801d0136066c6b2405d806223d407d835f020e024475e83730d560a0c321402586be00746b7828b0396070404c806f1da602440ba401b80ae10dc2ba8769013a027c0df854b03ca17fc3c7801b004a08140b9403180ba00c40d0805e80db06c4162406180c20234005405d8062313403c835900da000c00580e50afe023441d403186b2330c05a8083049a0d641bd80b30bbe1a2c02e801d006102d634886a900f201b2059c55d000d02b628f80428157147c027403b80d600ea00fc429003d02a6215801e81470f7400f40a187be007a04bc4f1003d02562ea801e812314140af400b8a36002a047c15700150236221800a80ff14f4005406f8a5e002a036c15d00150186263800a80bf1fd402f405d804e14aa025c0490a3e1484005843d00f900f600a80490a92013a01cc3c7003d009e356802700fe0182013c7c50072026c2e188730d4e009c00e808f0249009e3538b61011a00e402586a710fa01743568071000200f432584a101a6033c5d1801f04760cac2e5830d004e002201ec27b0d5a000402580710d4e00e443e805d06de12ec155807f076200f406180cb00de007c2e5806d097605e420e84cd1792013c5f4811c807b00f411d81170cea08742918404811f21f402e808d0072026c1b787c50ade1a642f6844717020c3c1818884811b1a9c01c887d0d3a15f4305860900ba0234251865a811b00e404d87c510e500e63e2856f0071021e290802e810314ec005407f82de37041c880010142001c2b3806b10fa00cc024804f0e6202fc00a407b809207cc02740798a0a018201fc15b00150006000803e8023000400840098002002203bc001068501d6000855e80e3000423d406380021222030c00118d1016600088dc80ab000457f4053800229aa027c0011325012600089dc808b000455f40438002296201dc00115d100d60008ad480670004452402f800226aa014c001167100560008a26800f001c000843d15cd001e0008402800b145c00540038976002a000c00301ce000c00a800706620004002843d0d52002c1b885310a3e015452a864d13190016000863d0066000c0028029099a35541b2840d06e2181c40b802f0bda14f434982c905ca081c071402f811a11043f482c9092500160028033000600bc01d86030daa1fcc311856f00a61f141c184bb03ca21cc2668be9011a00d4740844e807700cc002800310ca000407e80150f7e1d6400f8071097613341e0803b159a2cac593813d15ed00ee00080150f861d0c3df86c5000e04840488eb10ded00be0008eb90016147404a4005800210b400e803b066e374401780048077000c01984b903b233cc00e842d003e02d425280710a760a1430e823f0a1a369470d8043081e0c2c2dd804e80070124001803b008a00543dc872f000e000475c843d0de2137c2d080590dee380441580ef0101012601d8003000219f475c843d0b42048403d8086808b12ec019801f000213f4281804919e20e544ab403b800602ec43e8279029207fc42c8da8800700ec001803b000218f437880330076084403a82e701d2017a01dc00b007601840a4820d03fe206c28f8675029207a413c8033002a1ee4391833110fa008c05b8d6f0ab627d402289b680c3052413c887d03121c7a02fc359012d011600a87bf0d8a1e2c003801f00c2011405c805e808b00543dc872310fa028c4c7889900c500ee0058033002a1efc3c58007003e0cc400080550c7a147c52a8ad90d5210b455c864d017226340228ad6806700cc00e807f0d1201dc0f5803b00f20d2203bc07f00ee00cc34480010cfa1684378807b024101fe0198051081a154203bc0330d12000475c863c8067000429a803300ee18f42bc807f06b206da03fc53500ee000403f8121000e000426f86f70c7a12ec00a87b90f7e1f0c39186c50e8634fc047409186620004068408f866221f40008d4302763ac44de407f86de00ca02cc00100b101de019836f00ae14d400080770a3e263456d8007057e005203bc331000201ac52a4063866e018a019cc4d0a6a01d478c807700fe000437b84df0b420914043812109760cc40038521102e15bc52a8939033e00cc3e281a9015a21cc61380c50435021e00086f700020cc400a87c30e861efc362800700fe14847588a5480ff00543dc872310fa072203bc535087a01d600580150f721e54397800110fa147c31e8a1f131a275456c882b05b63c3c122850706ce023c2f34071800218f2031c007002a1efc3e186c50e8639cc65a807f1ada0a7c038405580021b2a01dc43d0016007400a87b710fa0004055851f002e287c56c89d5157238a405940398caa03540564001800200e425d8076807300543df86c50f721e0c003887d000200e42c3803b0c0e015403a801f1c32158c04380631c12147c308800b17c617e2043c00100720d940b28521030d01d601c803b081a0b5a02ac0390076103407880150f721e0c0008e190cd2198c003851f005a341201dc4cd000e) (q (ReplayFast.packedGroup 5 0x4c432807119c21e8c2b2820b0cf61e043c481f503de250439c8743096a12dc05e8cf9034e019c1b585b907c6022a009c00b0a8e000403c8015002221f402482db003a01140198027000e366c0f481f500f607bc002807119c21e8c309867b0f022d243b38739048e12d4007c4b700ce09f2002c00307d6089400780050a86023c08640118016151c02e400b8016009c01d80288017004400d80070016015c2cc80010a3e015c43e8015066e012416d83651ab2007402284b317c2004c07780fb1a860244395866d00e2005c0df80851ecd004e02b84b30026005c03880410cf63abc3b34013837e2eda005c01d00aa00d428f8003002a21f403e80110036001c013801300020084038800b0c2200b400780391c3e1e243958022801f000c02880190796001401f800f03be00aa016c611012a014400c83cb107601940ef85be8033011c11284188017006c003887d002a0cdc01a80270022007402a80130002008403885670a3e01f416d8019012a014400585e30f2e0b54011c02d1a85002e28f800308761154005805b1b36023c01f807f03d2061443682c9046e0a1c144870d055e180200cc567003219143bd87a508aa3b8a010c6130b8e08243d283350033116c05240138d1209bc03180710c2615ac33d80a1001a12b419a40118036001c00a833710fa0064010807d00a600bc16d80130572000400881e900f2000c0818071035e184c2b5800d1bde083c2d280f302a203bc34787ae8043015c0558021000e005412282db00ae21f428f8043011207a403d8001020614d4038800d035d006600c811b00e10066011801b0032230c0038015005e21f403e82db0c2615ac1078def01de05440018f170009008e46180788033005443e801b000e009c000860f08be004e03e8059005e004c00c401b8036181c0118371018e000c08380fb08e2218c04685f90d26016a011c0790d520dc400dc0150036008416d88c3005e008c000894d1ee201c2011c01b0d561814663401b8036008643e804a8037005416d801b005e0084000894d10ca01c2010c2fb0c0a15d401a8015066e20fc28f8003011a1bb4431401b80ae02b4018803d002a21940388129001a006c0f480211a6d006e00a83370c0a15d43b480230996006a01ec0ab00ad00c602b8015066e21f4000886500e2010428f803c802b00c400a806b016100160058e6d0009009604a8000803b03b425c84cf01f600741688d6e803b21f46e0802519e6002447a801d0062000407784b9009a35bc1e0811304aa10b402f8c6700e201dc0398086809b20b400e88f5020e33cc25c8d6f0f52125c275804d0626033202fc04f0092) (ReplayFast.packedGroup 4 0x6e08331001614840058547004e00140318043002a00740228097066e003400184cd000207a42528011000e0ad415c804f06ca031c6788009035230c43a8816b098900362a38078800f0004005801d008a001404b8547004e018c252887d008601240088015000e01c476680a11931001e1e081e9012e001c3248d230f4a1e9c3d681a90356069439187570e86350c054801f017a00dc0518092800f00740f380248003002c2a38027000a018c43e8049002a00740228097002234dc03c872700061e1c3ac84cd0782001c03883c1004e2194034823106520002003c0a1001a007a002c01510fa012416d80110016151c00b800100260f04002820b00e201e41f5800301f2011a002c017000221f403d81e9002a002c2a380490086004c1e08c9506ca014400481a9003203bc3af8079056a000c07d8005092607640b380610055001600a887d0092002c2a3801d008a005c00983c1000201ec64a8009003203bc6a187270f161e1c02182db1b620da403c87210b1616340f781f503d200440198007001e0014038400f8c2619ec7ad80af001d006628e80a6802f0f4400a887d0016151c19b807919a6029c00480ef01f60a6402f4013802a21f402482db003a011402180330022002c2a38027000201e40018cf10012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23095 : (runProg 6 (evenMask 217) (s23095,get4 s23095 0) p23095).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4017 := (m.poolC true [11, 44] [2] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4533 := (m.poolC true [37, 50] [2] 0 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4589 := (m.poolC true [42, 44] [2] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h64 h69 h78 h84 h91 h102 h106 h108 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u27 := (R u91 Z1341 91)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u91 Z3057 91) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s23095 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4211 u102 102),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z897,Z5509,Z897,Z897⟩,⟨Z1818,(R (R Z7255 u28 28) u116 116),Z1818,Z1818⟩,(R Z2771 u125 125)⟩,⟨⟨(R Z269 u14 14),Z4482,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1114,Z5674,Z1114,Z1114⟩,⟨(R u71 Z2022 71),(R (R Z7761 u28 28) u116 116),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨⟨(R u106 (R u78 Z479 78) 106),Z4722,(R u106 (R u78 Z479 78) 106),(R u106 (R u78 Z479 78) 106)⟩,⟨(R Z1339 u122 122),Z5802,(R Z1339 u122 122),(R Z1339 u122 122)⟩,Z2261,Z3495⟩,⟨⟨(R u7 Z713 7),Z5252,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u127 (R u91 Z1597 91) 127),(R Z6816 u116 116),(R u127 (R u91 Z1597 91) 127),(R u127 (R u91 Z1597 91) 127)⟩,(R u121 Z2550 121),Z3775⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4270 u102 102),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u91 (R u84 Z948 84) 91),(R Z5537 u102 102),(R u91 (R u84 Z948 84) 91),(R u91 (R u84 Z948 84) 91)⟩,⟨Z1835,Z7377,Z1835,Z1835⟩,Z2852⟩,⟨⟨(R u71 Z327 71),(R Z4541 u102 102),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1158 71),Z5693,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2075,(R Z7829 u108 108),Z2075,Z2075⟩,(R u127 (R Z3261 u125 125) 127)⟩,⟨⟨(R u91 Z538 91),Z4823,(R u91 Z538 91),(R u91 Z538 91)⟩,⟨(R u91 Z1421 91),Z5832,(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R u62 (R u46 Z2362 46) 62),Z3563⟩,⟨⟨(R u71 Z751 71),Z5288,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u1 Z1663 1),Z6858,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R (R Z2608 u116 116) u122 122),Z3823⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4371,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R u84 Z1022 84) u116 116),Z5569,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1911,(R (R Z7529 u28 28) u116 116),Z1911,Z1911⟩,Z2888⟩,⟨⟨(R u7 Z344 7),Z4630,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1212,(R Z5725 u102 102),Z1212,Z1212⟩,(R u121 Z2121 121),Z3326⟩,⟨⟨Z577,Z4869,Z577,Z577⟩,⟨(R (R Z1472 u30 30) u61 61),Z5858,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,(R u127 Z2444 127),Z3617⟩,⟨⟨(R u78 Z800 78),Z5354,(R u78 Z800 78),(R u78 Z800 78)⟩,⟨Z1712,(R Z6881 u116 116),Z1712,Z1712⟩,(R (R Z2663 u116 116) u123 123),Z3863⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4435,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1073 u69 69),Z5627,(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨(R Z1947 u54 54),(R Z7676 u116 116),(R Z1947 u54 54),(R Z1947 u54 54)⟩,(R Z2930 u116 116)⟩,⟨⟨(R u65 Z421 65),Z4667,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 Z1254 57),(R Z5744 u102 102),(R u57 Z1254 57),(R u57 Z1254 57)⟩,Z2212,Z3388⟩,⟨⟨(R u78 Z679 78),Z4891,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u126 Z1544 126),(R Z6754 u28 28),(R u126 Z1544 126),(R u126 Z1544 126)⟩,(R (R Z2506 u108 108) u110 110),Z3672⟩,⟨⟨(R u65 Z853 65),Z5383,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1779,(R (R Z7133 u28 28) u108 108),Z1779,Z1779⟩,Z2735,(R Z4006 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4231,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z903 84),(R Z5521 u102 102),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1822,(R Z7287 u108 108),Z1822,Z1822⟩,(R u126 Z2809 126)⟩,⟨⟨(R (R Z296 u69 69) u102 102),Z4491,(R (R Z296 u69 69) u102 102),(R (R Z296 u69 69) u102 102)⟩,⟨Z1124,Z5678,Z1124,Z1124⟩,⟨Z2041,(R (R Z7768 u28 28) u116 116),Z2041,Z2041⟩,(R (R (R Z3120 u108 108) u122 122) u123 123)⟩,⟨⟨(R u106 (R u78 Z485 78) 106),Z4777,(R u106 (R u78 Z485 78) 106),(R u106 (R u78 Z485 78) 106)⟩,⟨(R u91 Z1372 91),Z5817,(R u91 Z1372 91),(R u91 Z1372 91)⟩,Z2310,Z3501⟩,⟨⟨(R u7 Z722 7),(R Z5260 u102 102),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z6827 u116 116),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,Z2564,Z3783⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4281,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u91 Z958 91),Z5551,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1839,(R (R Z7449 u28 28) u108 108),Z1839,Z1839⟩,(R u127 Z2856 127)⟩,⟨⟨(R u71 Z331 71),(R Z4547 u102 102),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1167 71),Z5698,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2079 u102 102),(R (R Z7844 u108 108) u116 116),(R Z2079 u102 102),(R Z2079 u102 102)⟩,(R u127 (R u126 Z3293 126) 127)⟩,⟨⟨Z548,Z4843,Z548,Z548⟩,⟨(R u91 Z1426 91),Z5839,(R u91 Z1426 91),(R u91 Z1426 91)⟩,Z2406,Z3569⟩,⟨⟨Z777,Z5293,Z777,Z777⟩,⟨(R u1 Z1674 1),Z6864,(R u1 Z1674 1),(R u1 Z1674 1)⟩,Z2613,Z3829⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4387,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1044,Z5589,Z1044,Z1044⟩,⟨(R (R Z1921 u69 69) u102 102),(R (R Z7593 u28 28) u108 108),(R (R Z1921 u69 69) u102 102),(R (R Z1921 u69 69) u102 102)⟩,(R (R Z2904 u54 54) u64 64)⟩,⟨⟨(R u71 Z364 71),Z4638,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u84 Z1220 84),(R Z5729 u102 102),(R u84 Z1220 84),(R u84 Z1220 84)⟩,(R u121 Z2128 121),Z3341⟩,⟨⟨(R Z594 u108 108),Z4873,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R Z1495 u125 125),Z6724,(R Z1495 u125 125),(R Z1495 u125 125)⟩,(R u46 Z2465 46),Z3635⟩,⟨⟨Z809,Z5358,Z809,Z809⟩,⟨(R Z1734 u42 42),(R Z6955 u108 108),(R Z1734 u42 42),(R Z1734 u42 42)⟩,Z2668,Z3875⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4446,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1077,Z5635,Z1077,Z1077⟩,⟨(R u7 Z1992 7),(R Z7716 u116 116),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u57 Z2946 57)⟩,⟨⟨(R u65 Z428 65),Z4679,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5750 u102 102),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,(R (R Z2238 u108 108) u123 123),Z3415⟩,⟨⟨(R u78 Z684 78),Z5200,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1555,(R Z6762 u116 116),Z1555,Z1555⟩,(R u57 Z2515 57),Z3696⟩,⟨⟨Z864,Z5392,Z864,Z864⟩,⟨Z1791,(R Z7167 u108 108),Z1791,Z1791⟩,(R (R Z2744 u54 54) u61 61),Z4022⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4243,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z910,Z5526,Z910,Z910⟩,⟨Z1826,Z7320,Z1826,Z1826⟩,Z2825⟩,⟨⟨(R u7 Z309 7),Z4506,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1128,Z5683,Z1128,Z1128⟩,⟨Z2049,(R Z7808 u108 108),Z2049,Z2049⟩,(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126)⟩,⟨⟨Z500,Z4791,Z500,Z500⟩,⟨(R u91 Z1379 91),Z5821,(R u91 Z1379 91),(R u91 Z1379 91)⟩,Z2336,Z3519⟩,⟨⟨(R u71 Z736 71),(R Z5264 u102 102),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1646,(R Z6839 u28 28),Z1646,Z1646⟩,(R (R Z2582 u54 54) u58 58),Z3800⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4291,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1002 84),Z5560,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R (R Z1865 u108 108) u116 116),(R Z7479 u108 108),(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,(R u127 Z2865 127)⟩,⟨⟨(R u7 Z336 7),Z4598,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1174 71),Z5703,(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2083,(R u126 Z3304 126)⟩,⟨⟨Z555,Z4847,Z555,Z555⟩,⟨(R u84 Z1434 84),Z5844,(R u84 Z1434 84),(R u84 Z1434 84)⟩,(R u127 Z2430 127),Z3593⟩,⟨⟨(R u78 Z787 78),Z5332,(R u78 Z787 78),(R u78 Z787 78)⟩,⟨(R u65 Z1694 65),Z6868,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2623,Z3835⟩⟩,⟨⟨⟨Z87,Z4399,Z87,Z87⟩,⟨Z1054,(R Z5600 u102 102),Z1054,Z1054⟩,⟨(R u46 Z1926 46),(R Z7627 u108 108),(R u46 Z1926 46),(R u46 Z1926 46)⟩,Z2914⟩,⟨⟨(R u71 Z368 71),Z4651,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u84 Z1226 84),(R Z5734 u102 102),(R u84 Z1226 84),(R u84 Z1226 84)⟩,(R (R (R u106 Z2187 106) u110 110) u122 122),Z3357⟩,⟨⟨Z599,Z4879,Z599,Z599⟩,⟨(R Z1499 u125 125),Z6733,(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R Z2479 u64 64),Z3647⟩,⟨⟨(R u1 Z823 1),(R Z5365 u102 102),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u106 Z1752 106),(R Z6988 u108 108),(R u106 Z1752 106),(R u106 Z1752 106)⟩,Z2674,Z3939⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4455,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5656 u102 102),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u71 Z2007 71),(R (R Z7746 u28 28) u116 116),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u121 Z2962 121)⟩,⟨⟨Z443,Z4686,Z443,Z443⟩,⟨Z1288,Z5792,Z1288,Z1288⟩,Z2247,Z3427⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z5227,(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨(R u91 Z1585 91),(R Z6783 u28 28),(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R u57 Z2525 57),Z3738⟩,⟨⟨Z881,Z5397,Z881,Z881⟩,⟨Z1799,(R Z7192 u28 28),Z1799,Z1799⟩,Z2757,Z4034⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4263,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z940 u20 20),(R Z5533 u102 102),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1831,Z7337,Z1831,Z1831⟩,Z2837⟩,⟨⟨(R u71 Z319 71),(R Z4533 u102 102),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1145 7),Z5688,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2061,(R Z7823 u108 108),Z2061,Z2061⟩,(R u127 Z3257 127)⟩,⟨⟨(R u91 Z522 91),Z4817,(R u91 Z522 91),(R u91 Z522 91)⟩,⟨(R (R u91 Z1390 91) u123 123),Z5826,(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩,(R (R Z2345 u110 110) u125 125),Z3530⟩,⟨⟨(R u71 Z745 71),Z5280,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1655,(R Z6845 u28 28),Z1655,Z1655⟩,Z2592,Z3806⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4303,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5564,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R (R Z1870 u108 108) u116 116),(R Z7510 u116 116),(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,Z2874⟩,⟨⟨(R u7 Z340 7),Z4610,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1197,(R Z5719 u102 102),Z1197,Z1197⟩,(R u121 (R u106 Z2112 106) 121),Z3318⟩,⟨⟨(R Z570 u28 28),(R Z4853 u102 102),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨Z1461,Z5850,Z1461,Z1461⟩,(R u127 Z2437 127),Z3613⟩,⟨⟨(R u78 Z796 78),Z5344,(R u78 Z796 78),(R u78 Z796 78)⟩,⟨(R u65 Z1701 65),(R Z6876 u116 116),(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2637,Z3859⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4422,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1064,(R Z5606 u102 102),Z1064,Z1064⟩,⟨(R u46 Z1933 46),(R (R Z7648 u28 28) u108 108),(R u46 Z1933 46),(R u46 Z1933 46)⟩,(R Z2926 u116 116)⟩,⟨⟨(R u1 Z396 1),Z4659,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1235,(R Z5739 u102 102),Z1235,Z1235⟩,Z2196,Z3382⟩,⟨⟨(R u78 Z631 78),Z4884,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u126 (R u78 Z1536 78) 126),(R Z6744 u108 108),(R u126 (R u78 Z1536 78) 126),(R u126 (R u78 Z1536 78) 126)⟩,Z2500,Z3656⟩,⟨⟨(R u65 Z845 65),(R Z5369 u102 102),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1761 u102 102),(R (R Z7032 u108 108) u116 116),(R Z1761 u102 102),(R Z1761 u102 102)⟩,Z2683,Z3994⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4470 u102 102),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1103,(R Z5660 u102 102),Z1103,Z1103⟩,⟨(R u71 Z2016 71),(R (R Z7752 u28 28) u116 116),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u57 Z3021 57)⟩,⟨⟨(R u78 Z472 78),Z4699,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5797,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,Z2251,Z3443⟩,⟨⟨(R (R u78 Z704 78) u110 110),(R Z5247 u102 102),(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨(R u91 Z1591 91),Z6799,(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u121 Z2542 121),Z3757⟩,⟨⟨(R Z887 u20 20),Z5401,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1814,Z7232,Z1814,Z1814⟩,(R Z2766 u125 125),Z4199⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4219,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z899,Z5513,Z899,Z899⟩,⟨Z1819,(R Z7274 u108 108),Z1819,Z1819⟩,(R u126 Z2800 126)⟩,⟨⟨(R u78 Z284 78),Z4486,(R u78 Z284 78),(R u78 Z284 78)⟩,⟨Z1118,Z5675,Z1118,Z1118⟩,⟨(R u71 Z2023 71),(R (R Z7763 u28 28) u108 108),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨(R u106 Z481 106),Z4772,(R u106 Z481 106),(R u106 Z481 106)⟩,⟨(R u91 Z1368 91),Z5804,(R u91 Z1368 91),(R u91 Z1368 91)⟩,Z2262,Z3496⟩,⟨⟨(R u7 Z714 7),Z5254,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u127 (R u91 Z1598 91) 127),Z6822,(R u127 (R u91 Z1598 91) 127),(R u127 (R u91 Z1598 91) 127)⟩,(R u121 Z2551 121),Z3776⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4271 u102 102),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z950 84),(R Z5538 u102 102),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1836,(R Z7419 u108 108),Z1836,Z1836⟩,(R u127 Z2853 127)⟩,⟨⟨(R u71 Z328 71),(R Z4542 u102 102),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1161 71),Z5694,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2076,(R Z7830 u116 116),Z2076,Z2076⟩,(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩,⟨⟨Z541,(R Z4838 u102 102),Z541,Z541⟩,⟨(R u91 (R u84 Z1422 84) 91),Z5833,(R u91 (R u84 Z1422 84) 91),(R u91 (R u84 Z1422 84) 91)⟩,(R u46 (R (R Z2370 u14 14) u42 42) 46),Z3564⟩,⟨⟨Z758,Z5289,Z758,Z758⟩,⟨(R u1 Z1666 1),(R Z6859 u108 108),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R (R Z2610 u116 116) u122 122),Z3826⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4377 u102 102),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1023,Z5570,Z1023,Z1023⟩,⟨Z1914,(R Z7548 u108 108),Z1914,Z1914⟩,Z2897⟩,⟨⟨(R u71 Z361 71),Z4631,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u84 Z1215 84),(R Z5726 u102 102),(R u84 Z1215 84),(R u84 Z1215 84)⟩,(R u121 Z2123 121),Z3333⟩,⟨⟨Z584,Z4870,Z584,Z584⟩,⟨Z1475,Z5860,Z1475,Z1475⟩,(R u127 Z2446 127),Z3619⟩,⟨⟨Z801,Z5355,Z801,Z801⟩,⟨Z1715,(R Z6883 u116 116),Z1715,Z1715⟩,(R (R Z2664 u116 116) u123 123),Z3864⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4438,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1074 u69 69),Z5628,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R u7 Z1984 7),(R (R Z7693 u28 28) u108 108),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u57 Z2939 57)⟩,⟨⟨(R u65 Z422 65),Z4674,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z5745 u102 102),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,Z2214,Z3390⟩,⟨⟨(R u78 Z680 78),Z4895,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u126 (R u78 Z1545 78) 126),Z6757,(R u126 (R u78 Z1545 78) 126),(R u126 (R u78 Z1545 78) 126)⟩,Z2507,Z3677⟩,⟨⟨(R u65 Z854 65),Z5385,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1782,(R Z7154 u108 108),Z1782,Z1782⟩,(R (R Z2740 u54 54) u61 61),Z4014⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4234,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z904 84),Z5523,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1823,(R (R Z7288 u108 108) u116 116),Z1823,Z1823⟩,(R u126 Z2813 126)⟩,⟨⟨(R u7 Z302 7),Z4494,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1125,Z5680,Z1125,Z1125⟩,⟨Z2042,Z7798,Z2042,Z2042⟩,(R u126 Z3201 126)⟩,⟨⟨(R u106 Z486 106),Z4778,(R u106 Z486 106),(R u106 Z486 106)⟩,⟨(R u91 Z1373 91),Z5818,(R u91 Z1373 91),(R u91 Z1373 91)⟩,(R Z2321 u61 61),Z3503⟩,⟨⟨(R u7 Z723 7),(R Z5261 u102 102),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6832,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,Z2570,Z3784⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4283,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u84 Z997 84),Z5552,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1844,(R (R Z7451 u28 28) u116 116),Z1844,Z1844⟩,(R u127 Z2859 127)⟩,⟨⟨(R u71 Z332 71),Z4589,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1169 71),Z5699,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2080 u102 102),(R (R Z7849 u108 108) u116 116),(R Z2080 u102 102),(R Z2080 u102 102)⟩,(R u127 (R u126 Z3294 126) 127)⟩,⟨⟨Z550,Z4844,Z550,Z550⟩,⟨(R u91 (R u84 Z1428 84) 91),Z5840,(R u91 (R u84 Z1428 84) 91),(R u91 (R u84 Z1428 84) 91)⟩,Z2408,Z3570⟩,⟨⟨Z778,Z5296,Z778,Z778⟩,⟨(R u1 Z1675 1),(R Z6865 u108 108),(R u1 Z1675 1),(R u1 Z1675 1)⟩,Z2616,Z3830⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4393,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1050,Z5590,Z1050,Z1050⟩,⟨(R (R Z1922 u69 69) u102 102),(R (R Z7595 u28 28) u116 116),(R (R Z1922 u69 69) u102 102),(R (R Z1922 u69 69) u102 102)⟩,Z2907⟩,⟨⟨(R u71 Z365 71),Z4642,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u84 Z1221 84),(R Z5730 u102 102),(R u84 Z1221 84),(R u84 Z1221 84)⟩,(R u106 Z2171 106),Z3351⟩,⟨⟨(R Z596 u108 108),Z4874,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R Z1496 u125 125),(R Z6727 u108 108),(R Z1496 u125 125),(R Z1496 u125 125)⟩,(R u46 Z2467 46),Z3641⟩,⟨⟨(R u1 Z814 1),Z5360,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u106 Z1740 106),(R Z6957 u116 116),(R u106 Z1740 106),(R u106 Z1740 106)⟩,Z2669,Z3881⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4447,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1079,Z5636,Z1079,Z1079⟩,⟨(R u7 Z1993 7),(R (R Z7728 u108 108) u116 116),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u65 Z430 65),Z4681,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5789,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,(R (R Z2239 u108 108) u123 123),Z3422⟩,⟨⟨(R u78 Z689 78),Z5201,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1556,Z6772,Z1556,Z1556⟩,(R u57 Z2518 57),Z3716⟩,⟨⟨Z869,Z5393,Z869,Z869⟩,⟨Z1794,(R (R Z7168 u108 108) u116 116),Z1794,Z1794⟩,(R Z2745 u61 61),Z4026⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4246,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z915,Z5527,Z915,Z915⟩,⟨Z1827,Z7326,Z1827,Z1827⟩,Z2826⟩,⟨⟨(R u7 Z310 7),(R Z4518 u102 102),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u7 Z1135 7),Z5684,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2052,(R (R Z7813 u108 108) u116 116),Z2052,Z2052⟩,(R u127 Z3245 127)⟩,⟨⟨(R Z514 u27 27),Z4792,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u91 Z1381 91),Z5823,(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2339,Z3521⟩,⟨⟨(R u71 Z739 71),(R Z5266 u102 102),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1651,(R Z6841 u28 28),Z1651,Z1651⟩,(R Z2584 u58 58),Z3801⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4294,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z1007 84),Z5561,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R Z1867 u116 116),(R Z7483 u108 108),(R Z1867 u116 116),(R Z1867 u116 116)⟩,(R u127 Z2866 127)⟩,⟨⟨(R u7 Z337 7),Z4602,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1175 71),Z5705,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u57 Z2095 57),(R u126 Z3305 126)⟩,⟨⟨Z557,(R Z4850 u102 102),Z557,Z557⟩,⟨(R u84 Z1435 84),Z5845,(R u84 Z1435 84),(R u84 Z1435 84)⟩,(R u127 Z2433 127),Z3594⟩,⟨⟨(R u78 Z788 78),Z5333,(R u78 Z788 78),(R u78 Z788 78)⟩,⟨(R u65 Z1695 65),(R Z6870 u108 108),(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2632,Z3841⟩⟩,⟨⟨⟨Z88,Z4403,Z88,Z88⟩,⟨Z1056,(R Z5601 u102 102),Z1056,Z1056⟩,⟨Z1928,(R (R Z7628 u108 108) u116 116),Z1928,Z1928⟩,Z2920⟩,⟨⟨(R u71 Z369 71),Z4654,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u84 Z1227 84),(R Z5735 u102 102),(R u84 Z1227 84),(R u84 Z1227 84)⟩,(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),Z3372⟩,⟨⟨(R Z621 u14 14),Z4880,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u126 Z1530 126),(R Z6738 u28 28),(R u126 Z1530 126),(R u126 Z1530 126)⟩,Z2488,Z3649⟩,⟨⟨(R u1 Z825 1),(R Z5366 u102 102),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u106 Z1753 106),(R Z6990 u116 116),(R u106 Z1753 106),(R u106 Z1753 106)⟩,Z2677,Z3955⟩⟩,⟨⟨⟨Z189,Z4458,Z189,Z189⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5657 u102 102),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u71 Z2010 71),(R Z7749 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u121 Z2963 121)⟩,⟨⟨Z454,Z4694,Z454,Z454⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5793,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,Z2248,Z3428⟩,⟨⟨(R (R u78 Z701 78) u110 110),Z5228,(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨(R u127 (R u91 Z1586 91) 127),Z6786,(R u127 (R u91 Z1586 91) 127),(R u127 (R u91 Z1586 91) 127)⟩,(R u121 Z2535 121),Z3741⟩,⟨⟨Z882,Z5398,Z882,Z882⟩,⟨Z1805,(R Z7198 u108 108),Z1805,Z1805⟩,Z2758,Z4038⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4266,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z941 u20 20) u27 27),(R Z5534 u102 102),(R (R Z941 u20 20) u27 27),(R (R Z941 u20 20) u27 27)⟩,⟨Z1832,Z7338,Z1832,Z1832⟩,Z2838⟩,⟨⟨(R u71 Z320 71),(R Z4534 u102 102),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1146 7),Z5689,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2062,(R Z7825 u116 116),Z2062,Z2062⟩,(R u127 (R (R Z3258 u123 123) u125 125) 127)⟩,⟨⟨(R u91 Z525 91),Z4818,(R u91 Z525 91),(R u91 Z525 91)⟩,⟨(R (R u91 Z1391 91) u123 123),Z5828,(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,(R (R Z2346 u110 110) u125 125),Z3531⟩,⟨⟨(R u71 Z746 71),Z5285,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1656,(R (R Z6846 u28 28) u116 116),Z1656,Z1656⟩,Z2596,Z3808⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4306,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5566,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1871,(R Z7518 u108 108),Z1871,Z1871⟩,Z2878⟩,⟨⟨(R u7 Z341 7),Z4614,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1202,(R Z5720 u102 102),Z1202,Z1202⟩,(R u121 (R u106 Z2115 106) 121),Z3319⟩,⟨⟨(R Z571 u28 28),(R Z4855 u102 102),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5854,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,(R u127 Z2439 127),Z3614⟩,⟨⟨(R u78 Z797 78),Z5345,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u65 Z1703 65),(R Z6878 u108 108),(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2651,Z3860⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4426 u102 102),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1067,Z5617,Z1067,Z1067⟩,⟨(R u46 Z1935 46),(R (R Z7650 u28 28) u116 116),(R u46 Z1935 46),(R u46 Z1935 46)⟩,(R Z2927 u116 116)⟩,⟨⟨(R u1 Z398 1),Z4662,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1242 57),(R Z5740 u102 102),(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2198,Z3384⟩,⟨⟨(R u78 Z632 78),Z4885,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u126 Z1539 126),Z6745,(R u126 Z1539 126),(R u126 Z1539 126)⟩,(R (R Z2501 u108 108) u110 110),Z3658⟩,⟨⟨(R u65 Z847 65),(R Z5370 u102 102),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1765,(R Z7043 u28 28),Z1765,Z1765⟩,(R Z2689 u20 20),Z3998⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4477,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1104,(R Z5661 u102 102),Z1104,Z1104⟩,⟨(R u71 Z2018 71),(R (R Z7755 u28 28) u108 108),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u57 Z3032 57)⟩,⟨⟨(R u106 (R u78 Z473 78) 106),Z4702,(R u106 (R u78 Z473 78) 106),(R u106 (R u78 Z473 78) 106)⟩,⟨Z1326,Z5798,Z1326,Z1326⟩,Z2252,Z3471⟩,⟨⟨Z705,Z5249,Z705,Z705⟩,⟨(R u127 (R u91 Z1592 91) 127),(R Z6802 u108 108),(R u127 (R u91 Z1592 91) 127),(R u127 (R u91 Z1592 91) 127)⟩,(R u121 Z2544 121),Z3760⟩,⟨⟨(R u84 Z891 84),Z5405,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1815,(R Z7244 u108 108),Z1815,Z1815⟩,(R Z2767 u125 125),Z4203⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4223,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z901 84),Z5514,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1820,Z7275,Z1820,Z1820⟩,(R u126 Z2803 126)⟩,⟨⟨(R u78 Z287 78),Z4489,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨Z1121,Z5676,Z1121,Z1121⟩,⟨Z2024,(R (R (R Z7764 u28 28) u108 108) u116 116),Z2024,Z2024⟩,(R (R (R Z3097 u28 28) u58 58) u64 64)⟩,⟨⟨(R u106 Z482 106),(R Z4773 u102 102),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R u91 Z1369 91),Z5808,(R u91 Z1369 91),(R u91 Z1369 91)⟩,Z2295,Z3498⟩,⟨⟨(R u7 Z716 7),Z5256,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1614,Z6824,Z1614,Z1614⟩,Z2556,Z3778⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4278,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u91 (R u84 Z952 84) 91),(R Z5539 u102 102),(R u91 (R u84 Z952 84) 91),(R u91 (R u84 Z952 84) 91)⟩,⟨Z1837,Z7429,Z1837,Z1837⟩,Z2854⟩,⟨⟨(R u71 Z329 71),(R Z4545 u102 102),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1163 71),Z5695,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2077 u102 102),(R Z7832 u116 116),(R Z2077 u102 102),(R Z2077 u102 102)⟩,(R u127 (R u126 Z3291 126) 127)⟩,⟨⟨Z546,Z4840,Z546,Z546⟩,⟨(R u91 Z1423 91),Z5835,(R u91 Z1423 91),(R u91 Z1423 91)⟩,Z2401,Z3566⟩,⟨⟨Z768,Z5290,Z768,Z768⟩,⟨(R u1 Z1668 1),(R Z6861 u116 116),(R u1 Z1668 1),(R u1 Z1668 1)⟩,(R Z2611 u122 122),Z3827⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4378 u102 102),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1032,Z5574,Z1032,Z1032⟩,⟨(R (R Z1919 u69 69) u102 102),(R (R Z7562 u108 108) u116 116),(R (R Z1919 u69 69) u102 102),(R (R Z1919 u69 69) u102 102)⟩,(R (R Z2899 u54 54) u64 64)⟩,⟨⟨(R u71 Z362 71),Z4634,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1217,(R Z5727 u102 102),Z1217,Z1217⟩,(R u121 Z2125 121),Z3335⟩,⟨⟨Z586,Z4871,Z586,Z586⟩,⟨Z1481,Z5866,Z1481,Z1481⟩,Z2449,Z3620⟩,⟨⟨Z802,Z5356,Z802,Z802⟩,⟨Z1718,Z6926,Z1718,Z1718⟩,(R Z2665 u123 123),Z3866⟩⟩,⟨⟨⟨Z141,Z4442,Z141,Z141⟩,⟨(R Z1075 u69 69),Z5630,(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨(R u7 Z1987 7),(R (R Z7695 u28 28) u116 116),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u57 Z2941 57)⟩,⟨⟨(R u65 Z424 65),Z4675,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1268 121),(R Z5747 u102 102),(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2233,Z3412⟩,⟨⟨(R u78 Z681 78),Z5196,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u126 (R u78 Z1546 78) 126),(R Z6760 u108 108),(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,(R u57 Z2509 57),Z3689⟩,⟨⟨(R u65 Z856 65),Z5390,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1788,(R Z7156 u116 116),Z1788,Z1788⟩,(R (R Z2741 u54 54) u61 61),Z4017⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4235,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z906 84),Z5524,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1824,(R Z7290 u116 116),Z1824,Z1824⟩,(R u126 Z2816 126)⟩,⟨⟨(R u7 Z304 7),Z4498,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1126,Z5681,Z1126,Z1126⟩,⟨Z2044,(R Z7799 u108 108),Z2044,Z2044⟩,(R u126 Z3203 126)⟩,⟨⟨Z493,Z4787,Z493,Z493⟩,⟨(R u91 Z1375 91),Z5819,(R u91 Z1375 91),(R u91 Z1375 91)⟩,Z2332,Z3505⟩,⟨⟨(R u7 Z725 7),(R Z5262 u102 102),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1638,(R Z6835 u108 108),Z1638,Z1638⟩,Z2576,Z3789⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4286,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z998 84),Z5556,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1845,(R Z7470 u108 108),Z1845,Z1845⟩,(R u127 Z2860 127)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4590,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u71 Z1171 71),Z5700,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2081,(R (R Z7851 u108 108) u116 116),Z2081,Z2081⟩,(R u126 Z3301 126)⟩,⟨⟨Z551,Z4845,Z551,Z551⟩,⟨(R u91 (R u84 Z1429 84) 91),Z5841,(R u91 (R u84 Z1429 84) 91),(R u91 (R u84 Z1429 84) 91)⟩,(R Z2426 u63 63),Z3589⟩,⟨⟨(R Z780 u14 14),Z5328,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R u65 Z1689 65),Z6866,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2619,Z3832⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4394,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1051,Z5592,Z1051,Z1051⟩,⟨(R Z1923 u69 69),(R Z7614 u108 108),(R Z1923 u69 69),(R Z1923 u69 69)⟩,Z2908⟩,⟨⟨(R u71 Z366 71),Z4643,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1224,(R Z5732 u102 102),Z1224,Z1224⟩,(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),Z3352⟩,⟨⟨(R Z597 u108 108),Z4876,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R Z1497 u125 125),(R Z6729 u116 116),(R Z1497 u125 125),(R Z1497 u125 125)⟩,(R u46 Z2469 46),Z3642⟩,⟨⟨(R u1 Z817 1),Z5361,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1741,(R Z6978 u108 108),Z1741,Z1741⟩,Z2671,Z3895⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4450,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1082,(R Z5654 u102 102),Z1082,Z1082⟩,⟨(R u7 Z1995 7),(R (R Z7739 u28 28) u116 116),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R u65 Z431 65),Z4682,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1279 121),Z5790,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R (R Z2240 u108 108) u123 123),Z3424⟩,⟨⟨(R u78 Z690 78),Z5223,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R (R Z1579 u27 27) u63 63),(R Z6775 u108 108),(R (R Z1579 u27 27) u63 63),(R (R Z1579 u27 27) u63 63)⟩,(R u57 Z2521 57),Z3719⟩,⟨⟨Z871,Z5394,Z871,Z871⟩,⟨Z1796,Z7181,Z1796,Z1796⟩,Z2748,Z4027⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4259,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z917,Z5529,Z917,Z917⟩,⟨Z1828,Z7335,Z1828,Z1828⟩,Z2831⟩,⟨⟨(R u7 Z314 7),(R Z4530 u102 102),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1139 7),Z5685,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2053,(R Z7819 u108 108),Z2053,Z2053⟩,(R u127 Z3246 127)⟩,⟨⟨Z515,Z4814,Z515,Z515⟩,⟨(R u91 Z1384 91),Z5824,(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R (R Z2342 u110 110) u125 125),Z3527⟩,⟨⟨(R u71 Z740 71),Z5277,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1653,(R Z6843 u28 28),Z1653,Z1653⟩,(R (R Z2585 u54 54) u58 58),Z3803⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4295,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z1008 84),Z5562,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R (R Z1868 u108 108) u116 116),(R (R Z7484 u108 108) u116 116),(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,(R u127 Z2868 127)⟩,⟨⟨(R u7 Z338 7),Z4603,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1182,(R Z5717 u102 102),Z1182,Z1182⟩,(R u57 Z2097 57),(R u126 Z3306 126)⟩,⟨⟨Z561,(R Z4851 u102 102),Z561,Z561⟩,⟨(R u84 Z1440 84),Z5847,(R u84 Z1440 84),(R u84 Z1440 84)⟩,Z2434,Z3596⟩,⟨⟨Z791,Z5340,Z791,Z791⟩,⟨(R u65 Z1698 65),(R Z6872 u116 116),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2634,Z3854⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4407,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1058,(R Z5602 u102 102),Z1058,Z1058⟩,⟨(R u46 Z1929 46),(R Z7639 u108 108),(R u46 Z1929 46),(R u46 Z1929 46)⟩,Z2924⟩,⟨⟨(R u71 Z370 71),Z4655,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1228,(R Z5736 u102 102),Z1228,Z1228⟩,Z2189,Z3375⟩,⟨⟨(R u78 Z628 78),Z4881,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R u126 Z1533 126),Z6741,(R u126 Z1533 126),(R u126 Z1533 126)⟩,Z2489,Z3651⟩,⟨⟨(R u65 Z840 65),(R Z5367 u102 102),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1754,(R (R Z6997 u28 28) u108 108),Z1754,Z1754⟩,Z2678,Z3982⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4459,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5658 u102 102),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u71 Z2012 71),(R (R Z7750 u28 28) u108 108),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z4695,(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5794,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,Z2249,Z3430⟩,⟨⟨(R (R u78 Z702 78) u110 110),Z5235,(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨(R u127 Z1588 127),(R Z6789 u108 108),(R u127 Z1588 127),(R u127 Z1588 127)⟩,(R u121 Z2538 121),Z3749⟩,⟨⟨Z884,Z5399,Z884,Z884⟩,⟨Z1808,(R Z7200 u116 116),Z1808,Z1808⟩,Z2761,Z4042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4267,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u91 (R u84 Z945 84) 91),(R Z5535 u102 102),(R u91 (R u84 Z945 84) 91),(R u91 (R u84 Z945 84) 91)⟩,⟨Z1833,(R Z7341 u116 116),Z1833,Z1833⟩,Z2848⟩,⟨⟨(R u71 Z321 71),(R Z4535 u102 102),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1148 7),Z5690,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2073,(R Z7827 u108 108),Z2073,Z2073⟩,(R u127 (R (R Z3259 u123 123) u125 125) 127)⟩,⟨⟨(R u91 Z529 91),Z4819,(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R (R u91 Z1392 91) u123 123),Z5829,(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,(R u62 (R u46 Z2351 46) 62),Z3534⟩,⟨⟨(R u71 Z748 71),Z5286,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1657,Z6849,Z1657,Z1657⟩,Z2605,Z3809⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4307,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5567,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1879,(R Z7520 u116 116),Z1879,Z1879⟩,Z2884⟩,⟨⟨(R u7 Z342 7),Z4626,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1205 u20 20),(R Z5722 u102 102),(R Z1205 u20 20),(R Z1205 u20 20)⟩,(R u121 (R u106 Z2117 106) 121),Z3321⟩,⟨⟨(R Z572 u28 28),(R Z4857 u102 102),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5855,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R u127 Z2441 127),Z3615⟩,⟨⟨(R u78 Z798 78),Z5346,(R u78 Z798 78),(R u78 Z798 78)⟩,⟨(R u65 Z1704 65),(R (R Z6879 u108 108) u116 116),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R (R Z2660 u116 116) u123 123),Z3861⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4427 u102 102),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1070 u69 69),Z5625,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u46 Z1939 46),(R Z7665 u116 116),(R u46 Z1939 46),(R u46 Z1939 46)⟩,Z2928⟩,⟨⟨(R u65 Z415 65),Z4665,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1245 57),(R Z5741 u102 102),(R u57 Z1245 57),(R u57 Z1245 57)⟩,Z2207,Z3385⟩,⟨⟨(R u78 Z635 78),Z4886,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u126 Z1541 126),(R Z6746 u116 116),(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R (R Z2503 u108 108) u110 110),Z3665⟩,⟨⟨(R u65 Z849 65),(R Z5371 u102 102),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1770,(R Z7049 u108 108),Z1770,Z1770⟩,(R Z2691 u20 20),Z3999⟩⟩,⟨⟨⟨Z247,Z4478,Z247,Z247⟩,⟨Z1105,Z5672,Z1105,Z1105⟩,⟨(R u71 Z2019 71),(R (R Z7757 u28 28) u116 116),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3071⟩,⟨⟨(R u78 Z477 78),Z4710,(R u78 Z477 78),(R u78 Z477 78)⟩,⟨(R Z1336 u122 122),Z5799,(R Z1336 u122 122),(R Z1336 u122 122)⟩,Z2259,Z3488⟩,⟨⟨(R u7 Z707 7),Z5250,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u127 Z1594 127),Z6811,(R u127 Z1594 127),(R u127 Z1594 127)⟩,(R u121 Z2547 121),Z3762⟩,⟨⟨(R u84 Z892 84),Z5409,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1816,(R (R Z7253 u28 28) u108 108),Z1816,Z1816⟩,(R Z2769 u125 125),Z4206⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4227,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z902 84),Z5518,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1821,(R Z7276 u116 116),Z1821,Z1821⟩,(R u126 Z2807 126)⟩,⟨⟨(R u78 Z290 78),Z4490,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1123,Z5677,Z1123,Z1123⟩,⟨Z2030,(R (R Z7765 u28 28) u108 108),Z2030,Z2030⟩,(R (R (R (R Z3118 u108 108) u116 116) u122 122) u123 123)⟩,⟨⟨(R u106 (R u78 Z484 78) 106),Z4776,(R u106 (R u78 Z484 78) 106),(R u106 (R u78 Z484 78) 106)⟩,⟨(R u91 Z1370 91),Z5811,(R u91 Z1370 91),(R u91 Z1370 91)⟩,(R u46 Z2304 46),Z3500⟩,⟨⟨(R u7 Z719 7),(R Z5259 u102 102),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z6825 u108 108),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,Z2560,Z3780⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4279,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u91 Z954 91),(R Z5540 u102 102),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1838,(R Z7432 u116 116),Z1838,Z1838⟩,Z2855⟩,⟨⟨(R u71 Z330 71),(R Z4546 u102 102),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1165 71),Z5696,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2078 u102 102),(R (R Z7838 u108 108) u116 116),(R Z2078 u102 102),(R Z2078 u102 102)⟩,(R u127 (R u126 Z3292 126) 127)⟩,⟨⟨Z547,Z4842,Z547,Z547⟩,⟨(R u91 (R u84 Z1425 84) 91),Z5838,(R u91 (R u84 Z1425 84) 91),(R u91 (R u84 Z1425 84) 91)⟩,Z2402,Z3568⟩,⟨⟨Z775,Z5292,Z775,Z775⟩,⟨(R u1 Z1672 1),Z6863,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R Z2612 u116 116) u122 122),Z3828⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4379 u102 102),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1038,Z5578,Z1038,Z1038⟩,⟨(R (R Z1920 u69 69) u102 102),Z7572,(R (R Z1920 u69 69) u102 102),(R (R Z1920 u69 69) u102 102)⟩,(R (R Z2900 u54 54) u64 64)⟩,⟨⟨(R u71 Z363 71),Z4635,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u84 Z1219 84),(R Z5728 u102 102),(R u84 Z1219 84),(R u84 Z1219 84)⟩,(R u121 Z2126 121),Z3337⟩,⟨⟨Z593,Z4872,Z593,Z593⟩,⟨Z1487,Z5869,Z1487,Z1487⟩,Z2454,Z3632⟩,⟨⟨Z803,Z5357,Z803,Z803⟩,⟨Z1724,(R Z6930 u116 116),Z1724,Z1724⟩,Z2667,Z3868⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4443,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1076,Z5632,Z1076,Z1076⟩,⟨(R u7 Z1990 7),(R Z7714 u108 108),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u57 Z2945 57)⟩,⟨⟨(R u65 Z427 65),Z4678,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5748 u102 102),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,(R (R Z2236 u108 108) u123 123),Z3413⟩,⟨⟨(R u78 Z683 78),(R Z5197 u102 102),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1553,Z6761,Z1553,Z1553⟩,(R u57 Z2512 57),Z3691⟩,⟨⟨Z859,Z5391,Z859,Z859⟩,⟨Z1790,(R Z7163 u108 108),Z1790,Z1790⟩,(R (R Z2743 u54 54) u61 61),Z4018⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4239,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z909,Z5525,Z909,Z909⟩,⟨Z1825,Z7314,Z1825,Z1825⟩,(R Z2821 u102 102)⟩,⟨⟨(R u7 Z308 7),Z4502,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1127,Z5682,Z1127,Z1127⟩,⟨Z2047,(R Z7801 u116 116),Z2047,Z2047⟩,(R u126 Z3208 126)⟩,⟨⟨Z497,(R Z4788 u102 102),Z497,Z497⟩,⟨(R u91 Z1378 91),Z5820,(R u91 Z1378 91),(R u91 Z1378 91)⟩,Z2334,Z3506⟩,⟨⟨(R u71 Z733 71),(R Z5263 u102 102),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1643,(R Z6837 u116 116),Z1643,Z1643⟩,(R (R Z2581 u54 54) u58 58),Z3793⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4287,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z999 84),Z5559,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1857,(R Z7472 u116 116),Z1857,Z1857⟩,(R u127 Z2862 127)⟩,⟨⟨Z334,Z4594,Z334,Z334⟩,⟨(R u71 Z1172 71),Z5702,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R Z2082 u102 102),(R u126 Z3302 126)⟩,⟨⟨Z553,Z4846,Z553,Z553⟩,⟨(R u84 Z1431 84),Z5843,(R u84 Z1431 84),(R u84 Z1431 84)⟩,Z2428,Z3591⟩,⟨⟨(R u78 Z785 78),(R Z5329 u102 102),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R u65 Z1692 65),(R Z6867 u116 116),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2620,Z3833⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4395,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1053,Z5596,Z1053,Z1053⟩,⟨Z1925,(R Z7616 u116 116),Z1925,Z1925⟩,Z2913⟩,⟨⟨(R u71 Z367 71),Z4650,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u84 Z1225 84),(R Z5733 u102 102),(R u84 Z1225 84),(R u84 Z1225 84)⟩,(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),Z3353⟩,⟨⟨(R Z598 u108 108),Z4877,(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R Z1498 u125 125),Z6731,(R Z1498 u125 125),(R Z1498 u125 125)⟩,Z2472,Z3645⟩,⟨⟨(R u1 Z821 1),(R Z5364 u102 102),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u106 Z1746 106),(R Z6980 u116 116),(R u106 Z1746 106),(R u106 Z1746 106)⟩,Z2672,Z3911⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4451,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1088,(R Z5655 u102 102),Z1088,Z1088⟩,⟨(R u7 Z1996 7),(R (R Z7744 u28 28) u108 108),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u121 Z2961 121)⟩,⟨⟨Z440,Z4683,Z440,Z440⟩,⟨(R u121 Z1280 121),Z5791,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R Z2241 u123 123),Z3425⟩,⟨⟨(R u78 Z692 78),(R Z5224 u102 102),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u127 Z1583 127),(R Z6777 u116 116),(R u127 Z1583 127),(R u127 Z1583 127)⟩,(R u57 Z2524 57),Z3735⟩,⟨⟨Z873,Z5395,Z873,Z873⟩,⟨Z1797,Z7182,Z1797,Z1797⟩,Z2749,Z4030⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4262,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z938 u20 20) u27 27),Z5530,(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,⟨Z1829,Z7336,Z1829,Z1829⟩,Z2832⟩,⟨⟨(R u7 Z317 7),(R Z4531 u102 102),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1141 7),Z5687,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2055,(R Z7821 u116 116),Z2055,Z2055⟩,(R u127 Z3247 127)⟩,⟨⟨(R Z519 u27 27),(R Z4815 u102 102),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R (R u91 Z1389 91) u123 123),Z5825,(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,(R (R Z2344 u110 110) u125 125),Z3528⟩,⟨⟨(R u71 Z742 71),Z5278,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1654,(R (R Z6844 u28 28) u108 108),Z1654,Z1654⟩,(R (R Z2586 u54 54) u58 58),Z3805⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4299,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z1017 84),Z5563,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R (R Z1869 u108 108) u116 116),(R Z7508 u108 108),(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,(R u127 Z2869 127)⟩,⟨⟨(R u7 Z339 7),Z4606,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1191,(R Z5718 u102 102),Z1191,Z1191⟩,(R u57 Z2099 57),Z3317⟩,⟨⟨Z564,(R Z4852 u102 102),Z564,Z564⟩,⟨Z1447,Z5848,Z1447,Z1447⟩,(R u127 Z2435 127),Z3611⟩,⟨⟨(R u78 Z795 78),(R Z5341 u102 102),(R u78 Z795 78),(R u78 Z795 78)⟩,⟨(R u65 Z1700 65),(R Z6874 u108 108),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2635,Z3858⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4414,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1062,(R Z5605 u102 102),Z1062,Z1062⟩,⟨Z1931,(R Z7641 u116 116),Z1931,Z1931⟩,(R Z2925 u116 116)⟩,⟨⟨(R u1 Z389 1),Z4658,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1232,(R Z5738 u102 102),Z1232,Z1232⟩,Z2194,Z3380⟩,⟨⟨(R u78 Z629 78),Z4883,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R u126 Z1535 126),Z6743,(R u126 Z1535 126),(R u126 Z1535 126)⟩,Z2490,Z3654⟩,⟨⟨(R u65 Z843 65),(R Z5368 u102 102),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u106 Z1758 106),(R (R Z6999 u28 28) u116 116),(R u106 Z1758 106),(R u106 Z1758 106)⟩,Z2680,Z3986⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4462,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5659 u102 102),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u71 Z2013 71),(R Z7751 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u106 Z470 106),Z4698,(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5796,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,Z2250,Z3437⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z5239,(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨(R u127 Z1589 127),(R Z6791 u116 116),(R u127 Z1589 127),(R u127 Z1589 127)⟩,(R u121 Z2541 121),Z3756⟩,⟨⟨(R Z885 u20 20),Z5400,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1813,(R Z7223 u108 108),Z1813,Z1813⟩,Z2764,Z4191⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4269 u102 102),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z947 84),(R Z5536 u102 102),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1834,(R (R Z7360 u28 28) u116 116),Z1834,Z1834⟩,(R Z2850 u63 63)⟩,⟨⟨(R u71 Z322 71),(R Z4539 u102 102),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1149 7),Z5691,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2074,(R (R Z7828 u108 108) u116 116),Z2074,Z2074⟩,(R u127 (R (R Z3260 u123 123) u125 125) 127)⟩,⟨⟨(R u91 Z535 91),Z4820,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R (R u91 Z1393 91) u123 123),Z5830,(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,(R u62 (R u46 Z2356 46) 62),Z3547⟩,⟨⟨(R u71 Z749 71),Z5287,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1659,Z6856,Z1659,Z1659⟩,(R (R Z2607 u116 116) u122 122),Z3821⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4370,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5568,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1893,(R (R Z7527 u28 28) u108 108),Z1893,Z1893⟩,Z2885⟩,⟨⟨(R u7 Z343 7),Z4627,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u84 Z1209 84),(R Z5723 u102 102),(R u84 Z1209 84),(R u84 Z1209 84)⟩,(R u121 (R u106 Z2119 106) 121),Z3325⟩,⟨⟨Z573,Z4868,Z573,Z573⟩,⟨(R (R Z1471 u30 30) u61 61),Z5857,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,(R u127 Z2443 127),Z3616⟩,⟨⟨(R u78 Z799 78),(R Z5352 u102 102),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1706,(R Z6880 u108 108),Z1706,Z1706⟩,(R (R Z2661 u116 116) u123 123),Z3862⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4434,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1072 u69 69),Z5626,(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R u46 Z1942 46),(R Z7669 u108 108),(R u46 Z1942 46),(R u46 Z1942 46)⟩,(R Z2929 u116 116)⟩,⟨⟨(R u65 Z418 65),Z4666,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 Z1253 57),(R Z5743 u102 102),(R u57 Z1253 57),(R u57 Z1253 57)⟩,Z2210,Z3386⟩,⟨⟨(R Z651 u69 69),Z4887,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R u126 (R u78 Z1542 78) 126),Z6753,(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,(R Z2504 u110 110),Z3671⟩,⟨⟨(R u65 Z851 65),Z5382,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1773,(R Z7078 u108 108),Z1773,Z1773⟩,Z2719,Z4002⟩⟩,⟨⟨⟨(R Z268 u14 14),Z4479,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1108,Z5673,Z1108,Z1108⟩,⟨(R u71 Z2021 71),(R (R Z7759 u28 28) u108 108),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R (R Z3092 u58 58) u64 64)⟩,⟨⟨(R u78 Z478 78),Z4711,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R Z1337 u122 122),Z5800,(R Z1337 u122 122),(R Z1337 u122 122)⟩,Z2260,Z3489⟩,⟨⟨(R u7 Z710 7),Z5251,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u127 Z1595 127),(R Z6814 u108 108),(R u127 Z1595 127),(R u127 Z1595 127)⟩,(R u121 Z2548 121),Z3763⟩,⟨⟨(R u84 Z894 84),Z5415,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1817,(R Z7254 u28 28),Z1817,Z1817⟩,(R Z2770 u125 125),Z4207⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23095 ok23095)
