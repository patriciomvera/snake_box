import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1_H3_R1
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
private def s28938 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391789) (lf 57349) (lf 57349)) (node (lf 6375612447) (lf 8412490002516081475612) (lf 6375612447) (lf 6375612447)) (node (lf 1548445) (lf 7010528434717234380808) (lf 1548445) (lf 1548445)) (lf 122610245099727)) (node (node (lf 9731907717) (lf 3457381) (lf 9731907717) (lf 9731907717)) (node (lf 12148056197) (lf 105565196386356) (lf 12148056197) (lf 12148056197)) (node (lf 125907571876035) (lf 855785093665898508) (lf 125907571876035) (lf 125907571876035)) (lf 1621361844068073544)) (node (node (lf 9731940489) (lf 11543830572) (lf 9731940489) (lf 9731940489)) (node (lf 8707655931444491223180) (lf 131954281152576) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1663051) (lf 7674584212968361459744) (lf 1663051) (lf 1663051)) (lf 141303419117745)) (node (node (lf 1253401) (lf 15436177510) (lf 1253401) (lf 1253401)) (node (lf 169328347856932) (lf 136355548954736) (lf 169328347856932) (lf 169328347856932)) (node (lf 1728659) (lf 8781541988576371720240) (lf 1728659) (lf 1728659)) (lf 3350935))) (node (node (node (lf 1335429) (lf 3424567) (lf 1335429) (lf 1335429)) (node (lf 14966841503) (lf 963856090620674076) (lf 14966841503) (lf 14966841503)) (node (lf 12953575583) (lf 7305766411889671651336) (lf 12953575583) (lf 12953575583)) (lf 15369789603)) (node (node (lf 1155085) (lf 3482023) (lf 1155085) (lf 1155085)) (node (lf 15503581351) (lf 8486529193584326639668) (lf 15503581351) (lf 15503581351)) (node (lf 56630687883331) (lf 7010438369321756573716) (lf 56630687883331) (lf 56630687883331)) (lf 1071986469458493610)) (node (node (lf 10134659219) (lf 1035926879670681652) (lf 10134659219) (lf 10134659219)) (node (lf 11879702695) (lf 8486529204579442917448) (lf 11879702695) (lf 11879702695)) (node (lf 15906513093) (lf 7453376406470775062560) (lf 15906513093) (lf 15906513093)) (lf 1859763)) (node (node (lf 84122774184073) (lf 1117018061242564708) (lf 84122774184073) (lf 84122774184073)) (node (lf 11437512780695877238806) (lf 1117024657439916144) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 52232641372183) (lf 108863999901766) (lf 52232641372183) (lf 52232641372183)) (lf 3293453))) (node (node (node (lf 2483101701) (lf 3211591) (lf 2483101701) (lf 2483101701)) (node (lf 725166411895472272) (lf 8043591158634331406380) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 106115288670369) (lf 999873890375893000) (lf 106115288670369) (lf 106115288670369)) (lf 1062975421309026468)) (node (node (lf 253963) (lf 3359103) (lf 253963) (lf 253963)) (node (lf 96768164659336) (lf 8412697182392592056374) (lf 96768164659336) (lf 96768164659336)) (node (lf 8486466157489704943750) (lf 5903651740395191353366) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 69826572574823)) (node (node (lf 10268876947) (lf 1035933476740448320) (lf 10268876947) (lf 10268876947)) (node (lf 11216124835161333678096) (lf 126458199326806) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 6375989319) (lf 8781442903887011250214) (lf 6375989319) (lf 6375989319)) (lf 16712130743)) (node (node (lf 87421711769747) (lf 98966247473176) (lf 87421711769747) (lf 87421711769747)) (node (lf 12416639157) (lf 7305586267904576503816) (lf 12416639157) (lf 12416639157)) (node (lf 66526426882121) (lf 7453376426261984362564) (lf 66526426882121) (lf 66526426882121)) (lf 3277079))) (node (node (node (lf 13221798021) (lf 3424599) (lf 13221798021) (lf 13221798021)) (node (lf 12013887651) (lf 125355869110316) (lf 12013887651) (lf 12013887651)) (node (lf 14161584323) (lf 8781343810401557757964) (lf 14161584323) (lf 14161584323)) (lf 1108016365720846502)) (node (node (lf 1695879) (lf 10200743947) (lf 1695879) (lf 1695879)) (node (lf 1417261) (lf 9150639002936354357302) (lf 1417261) (lf 1417261)) (node (lf 48933166948361) (lf 8191210135125922136086) (lf 48933166948361) (lf 48933166948361)) (lf 1080995317913796782)) (node (node (lf 84022336846697872777953286) (lf 14630469639) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1466419) (lf 8855473103149164445786) (lf 1466419) (lf 1466419)) (node (lf 1513271052884099088) (lf 8781559997477323096102) (lf 1513271052884099088) (lf 1513271052884099088)) (lf 17181802684)) (node (node (lf 2214830093) (lf 8486484142194890063896) (lf 2214830093) (lf 2214830093)) (node (lf 16711622809) (lf 7674566185375712411656) (lf 16711622809) (lf 16711622809)) (lf 122610245001371) (lf 3277089)))) (node (node (node (node (lf 548869) (lf 3178801) (lf 548869) (lf 548869)) (node (lf 4228112407) (lf 8855247889082935050268) (lf 4228112407) (lf 4228112407)) (node (lf 12685058221) (lf 828759097586614280) (lf 12685058221) (lf 12685058221)) (lf 122610177982622)) (node (node (lf 13490069641) (lf 3342697) (lf 13490069641) (lf 13490069641)) (node (lf 125906229502117) (lf 117659824472116) (lf 125906229502117) (lf 125906229502117)) (node (lf 1646789) (lf 7453340366678639755276) (lf 1646789) (lf 1646789)) (lf 61030076604459)) (node (node (lf 10805715081) (lf 1035922481624170540) (lf 10805715081) (lf 10805715081)) (node (lf 1433647) (lf 9150611986836148224064) (lf 1433647) (lf 1433647)) (node (lf 14698537163) (lf 7674593220167616217120) (lf 14698537163) (lf 14698537163)) (lf 9445818464107209818288)) (node (node (lf 18143619768329) (lf 16107044875) (lf 18143619768329) (lf 18143619768329)) (node (lf 103916265447573) (lf 9150621013826612281444) (lf 103916265447573) (lf 103916265447573)) (node (lf 14698569923) (lf 891817192172601406) (lf 14698569923) (lf 14698569923)) (lf 3547567))) (node (node (node (lf 1335431) (lf 3375425) (lf 1335431) (lf 1335431)) (node (lf 87045020344130017658339344) (lf 126454307012636) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 12819292319) (lf 8781505937789120135176) (lf 12819292319) (lf 12819292319)) (lf 15772442819)) (node (node (lf 9887652997286160605194) (lf 3506547) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 11879637157) (lf 9150620987438333214772) (lf 11879637157) (lf 11879637157)) (node (lf 98531217821735768159698950) (lf 7010456383720266088468) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 15906726117)) (node (node (lf 10403111059) (lf 900819985864507403) (lf 10403111059) (lf 10403111059)) (node (lf 12819226795) (lf 8855473093253559795784) (lf 12819226795) (lf 12819226795)) (node (lf 114362766885004) (lf 999887084515426336) (lf 114362766885004) (lf 114362766885004)) (lf 8523817079)) (node (node (lf 88520954912905) (lf 1117019160754192486) (lf 88520954912905) (lf 88520954912905)) (node (lf 135802505339063) (lf 7305541231908302716936) (lf 135802505339063) (lf 135802505339063)) (node (lf 103367511432038939215052822) (lf 114361558040656) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3244303))) (node (node (node (lf 4630618117) (lf 3342663) (lf 4630618117) (lf 4630618117)) (node (lf 864779649611399312) (lf 8855256905078282829868) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 9445602264933595545760) (lf 6272559594774731063308) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 7449927719)) (node (node (lf 647215) (lf 3473791) (lf 647215) (lf 647215)) (node (lf 1400875) (lf 125356540198966) (lf 1400875) (lf 1400875)) (node (lf 4899528773) (lf 7305631311597431685142) (lf 4899528773) (lf 4899528773)) (lf 69826438324303)) (node (node (lf 86321931657349) (lf 13422878792) (lf 86321931657349) (lf 86321931657349)) (node (lf 12953460911) (lf 14362329174) (lf 12953460911) (lf 12953460911)) (node (lf 14027448519) (lf 909828290939273254) (lf 14027448519) (lf 14027448519)) (lf 1117028512710705334)) (node (node (lf 14698127515) (lf 9150449835259330035736) (lf 14698127515) (lf 14698127515)) (node (lf 106115288719513) (lf 5903651732698609958920) (lf 106115288719513) (lf 106115288719513)) (node (lf 1549287205854838808) (lf 936856480538820676) (lf 1549287205854838808) (lf 1549287205854838808)) (lf 3424537))) (node (node (node (lf 319495) (lf 3277145) (lf 319495) (lf 319495)) (node (lf 29140078338083) (lf 136350985551916) (lf 29140078338083) (lf 29140078338083)) (node (lf 15235342531) (lf 7674566187574735667212) (lf 15235342531) (lf 15235342531)) (lf 9076870067985174806694)) (node (node (lf 7600842271574581133446) (lf 819740903416971292) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 26941055082509) (lf 8043681241621995257920) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436416009) (lf 8191246163922941165590) (lf 5436416009) (lf 5436416009)) (lf 1076488969238724782)) (node (node (lf 100615582834835) (lf 1035947770391609434) (lf 100615582834835) (lf 100615582834835)) (node (lf 3691405347) (lf 126459138850916) (lf 3691405347) (lf 3691405347)) (node (lf 16174948559) (lf 909828291207708714) (lf 16174948559) (lf 16174948559)) (lf 1720444884563509310)) (node (node (lf 88521223397517) (lf 126454038577176) (lf 88521223397517) (lf 88521223397517)) (node (lf 12819259563) (lf 7010501413119470108680) (lf 12819259563) (lf 12819259563)) (lf 122060489179290) (lf 3162407)))) (node (node (node (node (lf 548875) (lf 3375413) (lf 548875) (lf 548875)) (node (lf 10805829783) (lf 105563585773596) (lf 10805829783) (lf 10805829783)) (node (lf 35738356211743) (lf 855785093397463048) (lf 35738356211743) (lf 35738356211743)) (lf 6913040483)) (node (node (lf 106507) (lf 3457387) (lf 106507) (lf 106507)) (node (lf 56628540137507) (lf 8486484157588052852788) (lf 56628540137507) (lf 56628540137507)) (node (lf 13490495621) (lf 891789697939456012) (lf 13490495621) (lf 13490495621)) (lf 1630361895557480490)) (node (node (lf 14027071633) (lf 819754091852234763) (lf 14027071633) (lf 14027071633)) (node (lf 7449485359) (lf 117661166649416) (lf 7449485359) (lf 7449485359)) (node (lf 15772377291) (lf 855785095008075808) (lf 15772377291) (lf 15772377291)) (lf 974899)) (node (node (lf 48930482233365) (lf 16644137080) (lf 48930482233365) (lf 48930482233365)) (node (lf 846776247694688404) (lf 1080989263351119972) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1720468) (lf 999903583229689918) (lf 1720468) (lf 1720468)) (lf 3227913))) (node (node (node (lf 1597579) (lf 3522881) (lf 1597579) (lf 1597579)) (node (lf 10625612834976674545680) (lf 10470015004) (lf 10625612834976674545680) (lf 10625612834976674545680)) (node (lf 175926223028272) (lf 7453376393276635529224) (lf 175926223028272) (lf 175926223028272)) (lf 6778806309)) (node (node (lf 11611021453) (lf 3408249) (lf 11611021453) (lf 11611021453)) (node (lf 11879637129) (lf 8043645207327418089526) (lf 11879637129) (lf 11879637129)) (node (lf 127007486189767) (lf 6272613642368306118676) (lf 127007486189767) (lf 127007486189767)) (lf 1974509)) (node (node (lf 14161240211) (lf 1035927979182309430) (lf 14161240211) (lf 14161240211)) (node (lf 16040583343) (lf 1053952272424058952) (lf 16040583343) (lf 16040583343)) (node (lf 1695823) (lf 936849888569327652) (lf 1695823) (lf 1695823)) (lf 8523800679)) (node (node (lf 828750302635278484) (lf 1117024657037197323) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 135802505322647) (lf 5903624711100845686792) (lf 135802505322647) (lf 135802505322647)) (node (lf 122609976533143) (lf 130854232637528) (lf 122609976533143) (lf 122609976533143)) (lf 3178773))) (node (node (node (lf 10000343173) (lf 3260747) (lf 10000343173) (lf 10000343173)) (node (lf 2886000675) (lf 109962706092076) (lf 2886000675) (lf 2886000675)) (node (lf 1597507) (lf 6272568601973985820684) (lf 1597507) (lf 1597507)) (lf 131407143526599)) (node (node (lf 1302673) (lf 774702708119928856) (lf 1302673) (lf 1302673)) (node (lf 129204361732267) (lf 136351656640566) (lf 129204361732267) (lf 129204361732267)) (node (lf 44535120453641) (lf 7305658333195195957270) (lf 44535120453641) (lf 44535120453641)) (lf 132507192090855)) (node (node (lf 12147957909) (lf 1053952273028038728) (lf 12147957909) (lf 12147957909)) (node (lf 16174686381) (lf 125358956118106) (lf 16174686381) (lf 16174686381)) (node (lf 14966972619) (lf 1071957877524906022) (lf 14966972619) (lf 14966972619)) (lf 17181909238)) (node (node (lf 8043492070650799079562) (lf 9150485864056349065240) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 136901614297241) (lf 828747002958528520) (lf 136901614297241) (lf 136901614297241)) (node (lf 1794139) (lf 8781560015069509140550) (lf 1794139) (lf 1794139)) (lf 3244315))) (node (node (node (lf 1368199) (lf 3277149) (lf 1368199) (lf 1368199)) (node (lf 10773348923200854310916) (lf 8855473077860397006892) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1613893) (lf 828755799320117260) (lf 1613893) (lf 1613893)) (lf 8121098343)) (node (node (lf 3288473613) (lf 1026906486276390940) (lf 3288473613) (lf 3288473613)) (node (lf 1351106279510409228) (lf 117660629778496) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 114912455614601) (lf 6272613645666841002010) (lf 114912455614601) (lf 114912455614601)) (lf 62129856716849)) (node (node (lf 118208171532435) (lf 1117012563684425818) (lf 118208171532435) (lf 118208171532435)) (node (lf 12148170915) (lf 15301853284) (lf 12148170915) (lf 12148170915)) (node (lf 132505178546321) (lf 8781559999676346351658) (lf 132505178546321) (lf 132505178546321)) (lf 17248952513)) (node (node (lf 846764701413228692) (lf 10201579544) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 104466222563498) (lf 6272640657369000624136) (lf 104466222563498) (lf 104466222563498)) (lf 23354621980) (lf 3309863)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506485) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12819095707) (lf 109961632350236) (lf 12819095707) (lf 12819095707)) (node (lf 69823216672815) (lf 936849886690279432) (lf 69823216672815) (lf 69823216672815)) (lf 7181459523)) (node (node (lf 1155211) (lf 3285391) (lf 1155211) (lf 1155211)) (node (lf 11745419427) (lf 128654940913716) (lf 11745419427) (lf 11745419427)) (node (lf 15369543813) (lf 5682272796012252938260) (lf 15369543813) (lf 15369543813)) (lf 131407411765419)) (node (node (lf 1543675923) (lf 900818886352863243) (lf 1543675923) (lf 1543675923)) (node (lf 4228243495) (lf 128656283091016) (lf 4228243495) (lf 4228243495)) (node (lf 14027415749) (lf 999900283084193824) (lf 14027415749) (lf 14027415749)) (lf 2023651)) (node (node (lf 10330573011789929414664) (lf 1035953267949748324) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 34638307581975) (lf 1080990362862747750) (lf 34638307581975) (lf 34638307581975)) (node (lf 1761367) (lf 107764488273988) (lf 1761367) (lf 1761367)) (lf 3178765))) (node (node (node (lf 7158066364012550996100) (lf 3227973) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 106113677893785) (lf 9150620974244193681436) (lf 106113677893785) (lf 106113677893785)) (node (lf 106115691389089) (lf 8781541966586139164680) (lf 106115691389089) (lf 106115691389089)) (lf 130307497435301)) (node (node (lf 11611119757) (lf 3539321) (lf 11611119757) (lf 11611119757)) (node (lf 12416491657) (lf 8486403093894271664182) (lf 12416491657) (lf 12416491657)) (node (lf 7896134315035445444742) (lf 720657310145576980) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 1941677)) (node (node (lf 29139004465171) (lf 981890277923356683) (lf 29139004465171) (lf 29139004465171)) (node (lf 35737416605713) (lf 119861129461846) (lf 35737416605713) (lf 35737416605713)) (node (lf 7449747535) (lf 891802892078989348) (lf 7449747535) (lf 7449747535)) (lf 7986798647)) (node (node (lf 1269787) (lf 85772107743256) (lf 1269787) (lf 1269787)) (node (lf 9076626847213796245654) (lf 5903633718300100444168) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1108007568553951382) (lf 8191246185913173721150) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3326229))) (node (node (node (lf 11074117765) (lf 3260753) (lf 11074117765) (lf 11074117765)) (node (lf 15235063971) (lf 8855401020266358947884) (lf 15235063971) (lf 15235063971)) (node (lf 5570650179) (lf 7010456379322219577356) (lf 5570650179) (lf 5570650179)) (lf 135805726941351)) (node (node (lf 1433739) (lf 864774700667502616) (lf 1433739) (lf 1433739)) (node (lf 11745452195) (lf 1026920779055136822) (lf 11745452195) (lf 11745452195)) (node (lf 48933703852101) (lf 999900282413105174) (lf 48933703852101) (lf 48933703852101)) (lf 132507192058031)) (node (node (lf 6641530511650192507012) (lf 14362001419) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12953460881) (lf 136354072559706) (lf 12953460881) (lf 12953460881)) (node (lf 16040845519) (lf 7453376409769309945894) (lf 16040845519) (lf 16040845519)) (lf 17181909176)) (node (node (lf 2214830107) (lf 9150548914451132366872) (lf 2214830107) (lf 2214830107)) (node (lf 16711622837) (lf 6051252706886319079432) (lf 16711622837) (lf 16711622837)) (node (lf 52232909840411) (lf 8191291228506517274698) (lf 52232909840411) (lf 52232909840411)) (lf 3440925))) (node (node (node (lf 79791760533807327459983364) (lf 3514795) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 125905692565667) (lf 1116987274044571692) (lf 125905692565667) (lf 125905692565667)) (node (lf 11953940559313576148996) (lf 8191120057635816423436) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 7584129097)) (node (node (lf 5435957257) (lf 810742494416699403) (lf 5435957257) (lf 5435957257)) (node (lf 97318390243469) (lf 9150566950839874437184) (lf 97318390243469) (lf 97318390243469)) (node (lf 936859236700815496) (lf 909828290133966874) (lf 936859236700815496) (lf 936859236700815496)) (lf 141303419363537)) (node (node (lf 7895918115861830975622) (lf 15301640203) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12282388627) (lf 15436071014) (lf 12282388627) (lf 12282388627)) (node (lf 5839151171) (lf 101166881636400) (lf 5839151171) (lf 5839151171)) (lf 3227907)) (node (node (lf 1302559) (lf 9150666008041444212760) (lf 1302559) (lf 1302559)) (node (lf 104465551409306) (lf 747672310840082440) (lf 104465551409306) (lf 104465551409306)) (lf 69825364418639) (lf 3244331))))) (node (node (node (node (node (lf 90117) (lf 3440941) (lf 90117) (lf 90117)) (node (lf 2080595991) (lf 8855211860285916020764) (lf 2080595991) (lf 2080595991)) (node (lf 12953559221) (lf 7305676339897124077576) (lf 12953559221) (lf 12953559221)) (lf 122610245099679)) (node (node (lf 10268778629) (lf 3539301) (lf 10268778629) (lf 10268778629)) (node (lf 15369412773) (lf 109963242962996) (lf 15369412773) (lf 15369412773)) (node (lf 1614019) (lf 909828289194442764) (lf 1614019) (lf 1614019)) (lf 1621361844068057160)) (node (node (lf 10805715085) (lf 11543085067) (lf 10805715085) (lf 10805715085)) (node (lf 8707709976289488486540) (lf 136352327729216) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12175256455500754599946) (lf 738678305724858400) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 1153054011731837136)) (node (node (lf 18143619768341) (lf 15704580202) (lf 18143619768341) (lf 18143619768341)) (node (lf 169328347856916) (lf 16107159664) (lf 169328347856916) (lf 169328347856916)) (node (lf 14698602707) (lf 8191291214212866113584) (lf 14698602707) (lf 14698602707)) (lf 3449251))) (node (node (node (lf 1597573) (lf 3522871) (lf 1597573) (lf 1597573)) (node (lf 1318945) (lf 119857237147676) (lf 1318945) (lf 1318945)) (node (lf 106115691372719) (lf 7453340364479616499720) (lf 106115691372719) (lf 106115691372719)) (lf 15772475619)) (node (node (lf 80999653353768227677749252) (lf 3359091) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 15503646887) (lf 8855464075059188760628) (lf 15503646887) (lf 15503646887)) (node (lf 98530627489893313900199942) (lf 675621313871790100) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 1062978719843958954)) (node (node (lf 10403094675) (lf 1080962874132037643) (lf 10403094675) (lf 10403094675)) (node (lf 12819243183) (lf 8855464086054305038408) (lf 12819243183) (lf 12819243183)) (node (lf 14027366541) (lf 7674737335355692335136) (lf 14027366541) (lf 14027366541)) (lf 1728691)) (node (node (lf 101715094462613) (lf 125352782102539) (lf 101715094462613) (lf 101715094462613)) (node (lf 11437512784544503480342) (lf 6051162634893771505672) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 103367511432038939215151174) (lf 999907981276201030) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3326221))) (node (node (node (lf 4630585349) (lf 3227975) (lf 4630585349) (lf 4630585349)) (node (lf 864779649745649816) (lf 98967589650476) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 141300197630113) (lf 1071931485487562760) (lf 141300197630113) (lf 141300197630113)) (lf 129757741613220)) (node (node (lf 385035) (lf 3383707) (lf 385035) (lf 385035)) (node (lf 101166211170440) (lf 8486484158687564480566) (lf 101166211170440) (lf 101166211170440)) (node (lf 1646665) (lf 7010456384819777716246) (lf 1646665) (lf 1646665)) (lf 62129856897071)) (node (node (lf 99516339626131) (lf 1080969471201902603) (lf 99516339626131) (lf 99516339626131)) (node (lf 11216124835161333661712) (lf 128657222615126) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 7449731143) (lf 855785095410728998) (lf 7449731143) (lf 7449731143)) (lf 16577781975)) (node (node (lf 10671595675) (lf 8043600154838469885976) (lf 10671595675) (lf 10671595675)) (node (lf 101717107974297) (lf 7453160220494521352200) (lf 101717107974297) (lf 101717107974297)) (node (lf 48934106505241) (lf 7674737355146901635140) (lf 48934106505241) (lf 48934106505241)) (lf 3293463))) (node (node (node (lf 1105927) (lf 3490135) (lf 1105927) (lf 1105927)) (node (lf 15235113123) (lf 126455380754476) (lf 15235113123) (lf 15235113123)) (node (lf 15235326147) (lf 6272613637970259607564) (lf 15235326147) (lf 15235326147)) (lf 1071983720075411622)) (node (node (lf 1433759) (lf 10201686040) (lf 1433759) (lf 1433759)) (node (lf 26941055131685) (lf 9150666024534118629430) (lf 26941055131685) (lf 26941055131685)) (node (lf 4899512329) (lf 7305793441184017317910) (lf 4899512329) (lf 4899512329)) (lf 8855513644349823500462)) (node (node (lf 84023517438318590189256710) (lf 14630469643) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3691421747) (lf 9150666044325327929434) (lf 3691421747) (lf 3691421747)) (node (lf 12396716465226540187664) (lf 999890383050309670) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 69826438225983)) (node (node (lf 1946329101) (lf 8634058094784834912280) (lf 1946329101) (lf 1946329101)) (node (lf 9150449853405433594008) (lf 720650713075810312) (lf 9150449853405433594008) (lf 9150449853405433594008)) (lf 120410684874907) (lf 3326241)))) (node (node (node (node (lf 155655) (lf 3211569) (lf 155655) (lf 155655)) (node (lf 6375596055) (lf 7379517370382741323804) (lf 6375596055) (lf 6375596055)) (node (lf 12685058205) (lf 7305703361494888349704) (lf 12685058205) (lf 12685058205)) (lf 122610177917086)) (node (node (lf 13490135177) (lf 3359083) (lf 13490135177) (lf 13490135177)) (node (lf 125905692565637) (lf 8412679166894570913844) (lf 125905692565637) (lf 125905692565637)) (node (lf 15369576645) (lf 7305793435686459179020) (lf 15369576645) (lf 15369576645)) (lf 1630363545429098570)) (node (node (lf 11879456905) (lf 1080958476085461003) (lf 11879456905) (lf 11879456905)) (node (lf 3288719403) (lf 1026926276613275712) (lf 3288719403) (lf 3288719403)) (node (lf 15772278987) (lf 7305676353091263610912) (lf 15772278987) (lf 15772278987)) (lf 1153054011731607728)) (node (node (lf 48930482233367) (lf 16107266160) (lf 48930482233367) (lf 48930482233367)) (node (lf 101716973625493) (lf 1035953267077333092) (lf 101716973625493) (lf 101716973625493)) (node (lf 14698569875) (lf 909831590682116158) (lf 14698569875) (lf 14698569875)) (lf 3383707))) (node (node (node (lf 1597575) (lf 3408193) (lf 1597575) (lf 1597575)) (node (lf 10625473221738958618640) (lf 128653330300956) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 864796144030826654) (lf 7305793433487435923464) (lf 864796144030826654) (lf 864796144030826654)) (lf 15772442787)) (node (node (lf 9731940485) (lf 3539315) (lf 9731940485) (lf 9731940485)) (node (lf 12416508069) (lf 9150666023434607001652) (lf 12416508069) (lf 12416508069)) (node (lf 113812943986883) (lf 7305604288900155785236) (lf 113812943986883) (lf 113812943986883)) (lf 1941739)) (node (node (lf 12013723795) (lf 981884780365135883) (lf 12013723795) (lf 12013723795)) (node (lf 16040452267) (lf 9150620998433449492552) (lf 16040452267) (lf 16040452267)) (node (lf 129756332376204) (lf 828753601907441700) (lf 129756332376204) (lf 129756332376204)) (lf 8121147495)) (node (node (lf 101715631349909) (lf 126453166358630) (lf 101715631349909) (lf 101715631349909)) (node (lf 105015642841255) (lf 630578720528236552) (lf 105015642841255) (lf 105015642841255)) (node (lf 122609976631495) (lf 999913478834339920) (lf 122609976631495) (lf 122609976631495)) (lf 3260687))) (node (node (node (lf 2483200005) (lf 3162443) (lf 2483200005) (lf 2483200005)) (node (lf 1335331) (lf 7379562415175108132908) (lf 1335331) (lf 1335331)) (node (lf 9445602264933595480224) (lf 7010429357724455305228) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 6912794663)) (node (node (lf 81605370723245044590002182) (lf 3539327) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 10994466657705893576714) (lf 126456051843126) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 40136939708425) (lf 720658409657204758) (lf 40136939708425) (lf 40136939708425)) (lf 69826438324271)) (node (node (lf 99516339658901) (lf 13422911560) (lf 99516339658901) (lf 99516339658901)) (node (lf 16174686383) (lf 8855464093750886432854) (lf 16174686383) (lf 16174686383)) (node (lf 14966989007) (lf 936849888703545382) (lf 14966989007) (lf 14966989007)) (lf 2039929)) (node (node (lf 10671579283) (lf 7896107267041817853976) (lf 10671579283) (lf 10671579283)) (node (lf 136902151184567) (lf 6051225685288554807304) (lf 136902151184567) (lf 136902151184567)) (node (lf 12691900403601495359512) (lf 7674755370644922777670) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 3490073))) (node (node (node (lf 581639) (lf 3342681) (lf 581639) (lf 581639)) (node (lf 29140078338053) (lf 11543756844) (lf 29140078338053) (lf 29140078338053)) (node (lf 14161633475) (lf 828753600296828940) (lf 14161633475) (lf 14161633475)) (lf 7584145509)) (node (node (lf 1187857) (lf 864776899690758172) (lf 1187857) (lf 1187857)) (node (lf 1351106279510458404) (lf 109964048269376) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 5973286921) (lf 936831191771381782) (lf 5973286921) (lf 5973286921)) (lf 1974385)) (node (node (lf 100615985504407) (lf 1053962168901124186) (lf 100615985504407) (lf 100615985504407)) (node (lf 3691405331) (lf 128658162139236) (lf 3691405331) (lf 3691405331)) (node (lf 16174948553) (lf 936849888971980842) (lf 16174948553) (lf 16174948553)) (lf 14093884494345342271550)) (node (node (lf 86322065875085) (lf 128653061865496) (lf 86322065875085) (lf 86322065875085)) (node (lf 12819259547) (lf 7305649318299359805448) (lf 12819259547) (lf 12819259547)) (lf 120410617757850) (lf 3211559)))) (node (node (node (node (lf 286739) (lf 3391797) (lf 286739) (lf 286739)) (node (lf 12819112095) (lf 8412580074508629049372) (lf 12819112095) (lf 12819112095)) (node (lf 69823350956087) (lf 882806691161735176) (lf 69823350956087) (lf 69823350956087)) (lf 7181475939)) (node (node (lf 221195) (lf 3506539) (lf 221195) (lf 221195)) (node (lf 10846928735012479320070) (lf 8855419039062914973748) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 125907571875973) (lf 8781541968785162420236) (lf 125907571875973) (lf 125907571875973)) (lf 131407546245347)) (node (node (lf 14027202705) (lf 864790088797028363) (lf 14027202705) (lf 14027202705)) (node (lf 3154468903) (lf 119860189937736) (lf 3154468903) (lf 3154468903)) (node (lf 129207314800843) (lf 891813892027105312) (lf 129207314800843) (lf 129207314800843)) (lf 811059)) (node (node (lf 48929945329673) (lf 1106046) (lf 48929945329673) (lf 48929945329673)) (node (lf 1499191) (lf 1117018060370149476) (lf 1499191) (lf 1499191)) (node (lf 14094467220) (lf 1071961177267748926) (lf 14094467220) (lf 14094467220)) (lf 3260681))) (node (node (node (lf 1335443) (lf 3547567) (lf 1335443) (lf 1335443)) (node (lf 88521357631641) (lf 8855464061865049227292) (lf 88521357631641) (lf 88521357631641)) (node (lf 175926223028256) (lf 7674737322161552801800) (lf 175926223028256) (lf 175926223028256)) (lf 6778560549)) (node (node (lf 95118293049477) (lf 3424633) (lf 95118293049477) (lf 95118293049477)) (node (lf 12416508041) (lf 105565330604086) (lf 12416508041) (lf 12416508041)) (node (lf 127008023060679) (lf 828750302298767380) (lf 127008023060679) (lf 127008023060679)) (lf 16175177901)) (node (node (lf 7748434236364146507923) (lf 1080963973643681803) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1450033) (lf 9150666034429723279432) (lf 1450033) (lf 1450033)) (node (lf 5436465227) (lf 999900283352629284) (lf 5436465227) (lf 5436465227)) (lf 8523800663)) (node (node (lf 828746454143238280) (lf 1117024658312331376) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 7010591510958326464662) (lf 7305577260705321746440) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804653068439) (lf 1071978769453793374) (lf 135804653068439) (lf 135804653068439)) (lf 3195157))) (node (node (node (lf 11074084997) (lf 3178833) (lf 11074084997) (lf 11074084997)) (node (lf 11208532131) (lf 8486403088396713525292) (lf 11208532131) (lf 11208532131)) (node (lf 4765294659) (lf 7305586270103599759372) (lf 4765294659) (lf 4765294659)) (lf 131407143526567)) (node (node (lf 1433745) (lf 819738704125280280) (lf 1433745) (lf 1433745)) (node (lf 11611234467) (lf 12214845494) (lf 11611234467) (lf 11611234467)) (node (lf 5973286983) (lf 855785094336987158) (lf 5973286983) (lf 5973286983)) (lf 132507192090831)) (node (node (lf 10537312389) (lf 1117002668079775816) (lf 10537312389) (lf 10537312389)) (node (lf 106114751766673) (lf 126458467762266) (lf 106114751766673) (lf 106114751766673)) (node (lf 16040714443) (lf 7305766428382346068006) (lf 16040714443) (lf 16040714443)) (lf 140754200477880)) (node (node (lf 1286173) (lf 117657945423896) (lf 1286173) (lf 1286173)) (node (lf 12953526453) (lf 7010456377123196321800) (lf 12953526453) (lf 12953526453)) (node (lf 6376087635) (lf 936857580050448454) (lf 6376087635) (lf 6376087635)) (lf 3277083))) (node (node (node (lf 1630343) (lf 3162463) (lf 1630343) (lf 1630343)) (node (lf 11611185315) (lf 9150620983040286703660) (lf 11611185315) (lf 11611185315)) (node (lf 1459221259681833026) (lf 7305676342096147333132) (lf 1459221259681833026) (lf 1459221259681833026)) (lf 7584145481)) (node (node (lf 5435957261) (lf 1080949679992307723) (lf 5435957261) (lf 5435957261)) (node (lf 97318390292645) (lf 119859653066816) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912455598217) (lf 7010483408616565243930) (lf 114912455598217) (lf 114912455598217)) (lf 7583965233)) (node (node (lf 118209782145171) (lf 119855223881739) (lf 118209782145171) (lf 118209782145171)) (node (lf 12148170899) (lf 128658296356966) (lf 12148170899) (lf 12148170899)) (node (lf 1080978823360086160) (lf 855785096081817648) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 141303889133760)) (node (node (lf 846764701413228684) (lf 8486529178191163850776) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 104466222563482) (lf 828753600028393480) (lf 104466222563482) (lf 104466222563482)) (lf 1826911) (lf 3326247)))) (node (node (node (node (lf 1106053) (lf 3522869) (lf 1106053) (lf 1106053)) (node (lf 14966579355) (lf 900805695837372444) (lf 14966579355) (lf 14966579355)) (node (lf 11732417495893667069982) (lf 101164197281800) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 15504023779)) (node (node (lf 1269899) (lf 3309935) (lf 1269899) (lf 1269899)) (node (lf 12282290339) (lf 131953475846196) (lf 12282290339) (lf 12282290339)) (node (lf 15369543813) (lf 5903633724897170210836) (lf 15369543813) (lf 15369543813)) (lf 129207851638955)) (node (node (lf 1812111379) (lf 12080701492) (lf 1812111379) (lf 1812111379)) (node (lf 7449468967) (lf 131954818023496) (lf 7449468967) (lf 7449468967)) (node (lf 14027415693) (lf 1071957877122252832) (lf 14027415693) (lf 14027415693)) (lf 2023635)) (node (node (lf 10330573015638421454856) (lf 1080989262411497479) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 11437260579116744491030) (lf 1117019159881777254) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 52232775721031) (lf 999906881764573252) (lf 52232775721031) (lf 52232775721031)) (lf 3195149))) (node (node (node (lf 1089541) (lf 3260741) (lf 1089541) (lf 1089541)) (node (lf 106113677893777) (lf 9150666010240467468316) (lf 106113677893777) (lf 106113677893777)) (node (lf 106115691323553) (lf 909801897425715208) (lf 106115691323553) (lf 106115691323553)) (lf 129757741859012)) (node (node (lf 6346382602072256233604) (lf 3187075) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12416589961) (lf 117659958689846) (lf 12416589961) (lf 12416589961)) (node (lf 8486430125394151096454) (lf 828753600833699860) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1957999)) (node (node (lf 29139004497941) (lf 12885426183) (lf 29139004497941) (lf 29139004497941)) (node (lf 62126769446957) (lf 8412697199984778100822) (lf 62126769446957) (lf 62126769446957)) (node (lf 5302214727) (lf 999889283538681892) (lf 5302214727) (lf 5302214727)) (lf 7986667575)) (node (node (lf 10404098780955983101962) (lf 8043555118842196099096) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 9076653869361651826838) (lf 6051207670890045292552) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1108003719927611542) (lf 8781541996272953114686) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3162391))) (node (node (node (lf 13221601413) (lf 3293521) (lf 13221601413) (lf 13221601413)) (node (lf 11476983971) (lf 119858310889516) (lf 11476983971) (lf 11476983971)) (node (lf 6644392003) (lf 7305604284502109274124) (lf 6644392003) (lf 6644392003)) (lf 131407143297191)) (node (node (lf 1695883) (lf 963853892201398296) (lf 1695883) (lf 1695883)) (node (lf 15772016811) (lf 8855473083357955145782) (lf 15772016811) (lf 15772016811)) (node (lf 5436416069) (lf 1071957876451164182) (lf 5436416069) (lf 5436416069)) (lf 131407411994831)) (node (node (lf 1237015) (lf 1035945571099918422) (lf 1237015) (lf 1237015)) (node (lf 16174817457) (lf 14630764634) (lf 16174817457) (lf 16174817457)) (node (lf 1712209) (lf 7674737338654227218470) (lf 1712209) (lf 1712209)) (lf 2105581)) (node (node (lf 15944730714125) (lf 963853891597418520) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953526425) (lf 828750301493461000) (lf 12953526425) (lf 12953526425)) (node (lf 12765570287405265141786) (lf 999910174259609674) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3178785))) (node (node (node (lf 9740205138888510980100) (lf 3375461) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12148121765) (lf 7379517383576880857140) (lf 12148121765) (lf 12148121765)) (node (lf 1459221259681832964) (lf 828759097855049740) (lf 1459221259681832964) (lf 1459221259681832964)) (lf 8121000009)) (node (node (lf 3288604689) (lf 819749693805658123) (lf 3288604689) (lf 3288604689)) (node (lf 103915460010125) (lf 125357211287616) (lf 103915460010125) (lf 103915460010125)) (node (lf 110514207752328) (lf 936849887898239002) (lf 110514207752328) (lf 110514207752328)) (lf 141303419363505)) (node (node (lf 7896026202252887867526) (lf 15301959780) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1466531) (lf 131957099724906) (lf 1466531) (lf 1466531)) (node (lf 1761491) (lf 7305766433879904206896) (lf 1761491) (lf 1761491)) (lf 3260675)) (node (node (lf 2214846491) (lf 1116976278928293912) (lf 2214846491) (lf 2214846491)) (node (lf 1581245) (lf 8191102041038283653128) (lf 1581245) (lf 1581245)) (lf 69825364418591) (lf 3260715))))) (node (node (node (node (node (lf 155653) (lf 3457325) (lf 155653) (lf 155653)) (node (lf 4228112411) (lf 98966515908636) (lf 4228112411) (lf 4228112411)) (node (lf 12953559213) (lf 7453250292487068925960) (lf 12953559213) (lf 12953559213)) (lf 122610177982670)) (node (node (lf 13490004101) (lf 3228009) (lf 13490004101) (lf 13490004101)) (node (lf 15369281669) (lf 8855337974269622157364) (lf 15369281669) (lf 15369281669)) (node (lf 15369543875) (lf 936849886958714892) (lf 15369543875) (lf 15369543875)) (lf 1925227)) (node (node (lf 11879456909) (lf 11543863340) (lf 11879456909) (lf 11879456909)) (node (lf 8707709974640019669132) (lf 12885934144) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12175328513094792527882) (lf 828753601639006240) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 1153054011731837104)) (node (node (lf 13745439023113) (lf 15704342539) (lf 13745439023113) (lf 13745439023113)) (node (lf 1387137825643986964) (lf 16644030584) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14430134467) (lf 8781650074967428808752) (lf 14430134467) (lf 14430134467)) (lf 3482023))) (node (node (node (lf 1138823) (lf 3244351) (lf 1138823) (lf 1138823)) (node (lf 35736342732825) (lf 8855419025868775440412) (lf 35736342732825) (lf 35736342732825)) (node (lf 106115691372703) (lf 855758701897170952) (lf 106115691372703) (lf 106115691372703)) (lf 15504007363)) (node (node (lf 9887580933094851559428) (lf 3391859) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 127005875298467) (lf 1026919679543509044) (lf 127005875298467) (lf 127005875298467)) (node (lf 98531217785703672605851654) (lf 5903651739295679725588) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1071985919098699946)) (node (node (lf 12013707411) (lf 1116991672963498036) (lf 12013707411) (lf 12013707411)) (node (lf 16040468655) (lf 9150611991234194735176) (lf 16040468655) (lf 16040468655)) (node (lf 15906414733) (lf 891800693055733792) (lf 15906414733) (lf 15906414733)) (lf 135255098540210)) (node (node (lf 88520954929289) (lf 1053968765970890854) (lf 88520954929289) (lf 88520954929289)) (node (lf 105015777091751) (lf 828739306377019400) (lf 105015777091751) (lf 105015777091751)) (node (lf 103367511432038939215151126) (lf 1071965575314260038) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3162383))) (node (node (node (lf 1409392645) (lf 3260743) (lf 1409392645) (lf 1409392645)) (node (lf 864779649745649808) (lf 8412526040109193527340) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 7121298999747529801888) (lf 5534689831825006821388) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 1892455)) (node (node (lf 647179) (lf 3408255) (lf 647179) (lf 647179)) (node (lf 101166882275464) (lf 8855419040162426601526) (lf 101166882275464) (lf 101166882275464)) (node (lf 44535120453701) (lf 6051252714582900473878) (lf 44535120453701) (lf 44535120453701)) (lf 69826572574767)) (node (node (lf 10537312403) (lf 1116998270033264704) (lf 10537312403) (lf 10537312403)) (node (lf 11879702701) (lf 131955757547606) (lf 11879702701) (lf 11879702701)) (node (lf 7449862223) (lf 882806693175001126) (lf 7449862223) (lf 7449862223)) (lf 16577781943)) (node (node (lf 120407194837147) (lf 100065759117336) (lf 120407194837147) (lf 120407194837147)) (node (lf 136901614297269) (lf 675614716802023432) (lf 136901614297269) (lf 136901614297269)) (node (lf 66526426882073) (lf 891820484265033796) (lf 66526426882073) (lf 66526426882073)) (lf 3326231))) (node (node (node (lf 73735) (lf 3178841) (lf 73735) (lf 73735)) (node (lf 8338730055520019054755) (lf 128654404042796) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13624729795) (lf 7010483400919983849484) (lf 13624729795) (lf 13624729795)) (lf 1108012517094375590)) (node (node (lf 1695903) (lf 83572212875288) (lf 1695903) (lf 1695903)) (node (lf 26941055131661) (lf 1080963974583681078) (lf 26941055131661) (lf 26941055131661)) (node (lf 5973352521) (lf 7674737329858134196246) (lf 5973352521) (lf 5973352521)) (lf 1080995317913600174)) (node (node (lf 84023517546404981246148614) (lf 14630871130) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 3557187619) (lf 1080983765792981082) (lf 3557187619) (lf 3557187619)) (node (lf 1513271052884049936) (lf 7305703380186586021930) (lf 1513271052884049936) (lf 1513271052884049936)) (lf 1720444884563640414)) (node (node (lf 10477894764999764770828) (lf 8855419023669752184856) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 12819341467) (lf 8191075019440519381000) (lf 12819341467) (lf 12819341467)) (lf 122060489244874) (lf 3195173)))) (node (node (node (node (lf 155659) (lf 3244337) (lf 155659) (lf 155659)) (node (lf 6375858207) (lf 100066027552796) (lf 6375858207) (lf 6375858207)) (node (lf 12684992669) (lf 792708307113869320) (lf 12684992669) (lf 12684992669)) (lf 122609909481630)) (node (node (lf 7379382255801213173892) (lf 3391851) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8412526040113556504708) (lf 119858847760436) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13490495621) (lf 7453376395475658784780) (lf 13490495621) (lf 13490495621)) (lf 1630363545429098538)) (node (node (lf 14026940553) (lf 1116987274916986924) (lf 14026940553) (lf 14026940553)) (node (lf 3288719399) (lf 8855473088855513284672) (lf 3288719399) (lf 3288719399)) (node (lf 14698504387) (lf 7305703374689027883040) (lf 14698504387) (lf 14698504387)) (lf 1153054011597390000)) (node (node (lf 48929945346057) (lf 16644104312) (lf 48929945346057) (lf 48929945346057)) (node (lf 846777897163571364) (lf 9150639028225121796196) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 14161584277) (lf 936853188446388286) (lf 14161584277) (lf 14161584277)) (lf 3178761))) (node (node (node (lf 1204363) (lf 3440961) (lf 1204363) (lf 1204363)) (node (lf 10625612834976808796176) (lf 131951865233436) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 1581121) (lf 7674728314962298044424) (lf 1581121) (lf 1581121)) (lf 8634112179769926238370)) (node (node (lf 95118293082253) (lf 3252619) (lf 95118293082253) (lf 95118293082253)) (node (lf 11208532105) (lf 1116991672091082804) (lf 11208532105) (lf 11208532105)) (node (lf 118210990497987) (lf 7453178241490100633620) (lf 118210990497987) (lf 118210990497987)) (lf 15906726061)) (node (node (lf 14161207443) (lf 12214255627) (lf 14161207443) (lf 14161207443)) (node (lf 12819226791) (lf 1035937873914544200) (lf 12819226791) (lf 12819226791)) (node (lf 129755929673868) (lf 8781442902787499622436) (lf 129755929673868) (lf 129755929673868)) (lf 8121147479)) (node (node (lf 101715094446217) (lf 1117021359777448042) (lf 101715094446217) (lf 101715094446217)) (node (lf 105015642841239) (lf 5534689829625983565832) (lf 105015642841239) (lf 105015642841239)) (node (lf 122609976631447) (lf 1071971072872398928) (lf 122609976631447) (lf 122609976631447)) (lf 3293455))) (node (node (node (lf 4630683653) (lf 3195211) (lf 4630683653) (lf 4630683653)) (node (lf 2617548835) (lf 105564659515436) (lf 2617548835) (lf 2617548835)) (node (lf 9445602264933327044768) (lf 666609716570521612) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 61029808365607)) (node (node (lf 1187979) (lf 702645113813434392) (lf 1187979) (lf 1187979)) (node (lf 10994736874783047434250) (lf 128655075131446) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 48933703852103) (lf 738672808166719510) (lf 48933703852103) (lf 48933703852103)) (lf 69826438291503)) (node (node (lf 10537345173) (lf 1026930675532202056) (lf 10537345173) (lf 10537345173)) (node (lf 12953460909) (lf 9150639020528540401750) (lf 12953460909) (lf 12953460909)) (node (lf 16040730831) (lf 101166210547750) (lf 16040730831) (lf 16040730831)) (lf 206716307161176)) (node (node (lf 14698143899) (lf 109961363914776) (lf 14698143899) (lf 14698143899)) (node (lf 12416639129) (lf 6125012661583527231496) (lf 12416639129) (lf 12416639129)) (node (lf 12691900403601495359512) (lf 909835982286176326) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 3162395))) (node (node (node (lf 1122439) (lf 3391835) (lf 1122439) (lf 1122439)) (node (lf 55528894341157) (lf 8855464070661142249516) (lf 55528894341157) (lf 55528894341157)) (node (lf 15235375299) (lf 7305658327697637818380) (lf 15235375299) (lf 15235375299)) (lf 8121016421)) (node (node (lf 1140957193) (lf 10469212171) (lf 1140957193) (lf 1140957193)) (node (lf 1351106279510458380) (lf 8633977051981774651456) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 114912455614661) (lf 999881586957287446) (lf 114912455614661) (lf 114912455614661)) (lf 7584211025)) (node (node (lf 118208171548823) (lf 1080983764853276679) (lf 118208171548823) (lf 118208171548823)) (node (lf 12282405043) (lf 131956697071716) (lf 12282405043) (lf 12282405043)) (node (lf 14027399313) (lf 999900283755282474) (lf 14027399313) (lf 14027399313)) (lf 17249018097)) (node (node (lf 88521223348365) (lf 131951596797976) (lf 88521223348365) (lf 88521223348365)) (node (lf 12819194011) (lf 738665111585325064) (lf 12819194011) (lf 12819194011)) (lf 999919527894007962) (lf 3227943)))) (node (node (node (node (lf 548883) (lf 3424565) (lf 548883) (lf 548883)) (node (lf 14966595743) (lf 8855301932278463594524) (lf 14966595743) (lf 14966595743)) (node (lf 69823350956079) (lf 891813890416492552) (lf 69823350956079) (lf 69823350956079)) (lf 6778806307)) (node (node (lf 352267) (lf 3539307) (lf 352267) (lf 352267)) (node (lf 10847144907794593103878) (lf 125356405981236) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1876165) (lf 8191264172823892541452) (lf 1876165) (lf 1876165)) (lf 130307900137643)) (node (node (lf 7674638256168252833928) (lf 864790093830291508) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 4228243499) (lf 125357748158536) (lf 4228243499) (lf 4228243499)) (node (lf 129207314768067) (lf 936849888300892192) (lf 129207314768067) (lf 129207314768067)) (lf 679987)) (node (node (lf 48930482233353) (lf 1032203) (lf 48930482233353) (lf 48930482233353)) (node (lf 34638307680279) (lf 9150639029324633423974) (lf 34638307680279) (lf 34638307680279)) (node (lf 14094467220) (lf 891820490707484740) (lf 14094467220) (lf 14094467220)) (lf 3293449))) (node (node (node (lf 1597587) (lf 3178821) (lf 1597587) (lf 1597587)) (node (lf 106113677910169) (lf 1026906485403975708) (lf 106113677910169) (lf 106113677910169)) (node (lf 175926222913568) (lf 891787498916200456) (lf 175926222913568) (lf 175926222913568)) (lf 1603336999258325028)) (node (node (lf 10537246853) (lf 3449251) (lf 10537246853) (lf 10537246853)) (node (lf 12416589989) (lf 8043681236124437119030) (lf 12416589989) (lf 12416589989)) (node (lf 127008023044291) (lf 7010483405318030360596) (lf 127008023044291) (lf 127008023044291)) (lf 1941733)) (node (node (lf 1220629) (lf 1116992772475125814) (lf 1220629) (lf 1220629)) (node (lf 35737416622125) (lf 1080973870188331080) (lf 35737416622125) (lf 35737416622125)) (node (lf 5436465223) (lf 1071957877390688292) (lf 5436465223) (lf 5436465223)) (lf 8523800631)) (node (node (lf 828750302635278472) (lf 131949851967499) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 9076653869361651925158) (lf 666607517547266056) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1108007568553951430) (lf 7674737351848366751806) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3227925))) (node (node (node (lf 13221568645) (lf 3211601) (lf 13221568645) (lf 13221568645)) (node (lf 11476967587) (lf 900814491930394668) (lf 11476967587) (lf 11476967587)) (node (lf 5033730115) (lf 6272586616372495335436) (lf 5033730115) (lf 5033730115)) (lf 127008828350631)) (node (node (lf 1695889) (lf 819738704393715736) (lf 1695889) (lf 1695889)) (node (lf 129204227498147) (lf 8855464076158700388406) (lf 129204227498147) (lf 129204227498147)) (node (lf 48933166964745) (lf 936849887629803542) (lf 48933166964745) (lf 48933166964745)) (lf 132507192090799)) (node (node (lf 12147990677) (lf 109959619084299) (lf 12147990677) (lf 12147990677)) (node (lf 132504104607917) (lf 128657491050586) (lf 132504104607917) (lf 132504104607917)) (node (lf 14966972615) (lf 8781505954281794551846) (lf 14966972615) (lf 14966972615)) (lf 140754200477880)) (node (node (lf 18143888236565) (lf 8412679151501408124952) (lf 18143888236565) (lf 18143888236565)) (node (lf 136902151184565) (lf 7305604282303086018568) (lf 136902151184565) (lf 136902151184565)) (node (lf 6107586635) (lf 999907975236354118) (lf 6107586635) (lf 6107586635)) (lf 3293467))) (node (node (node (lf 1122313) (lf 3318163) (lf 1122313) (lf 1122313)) (node (lf 12148056227) (lf 9150666019036560490540) (lf 12148056227) (lf 12148056227)) (node (lf 1459205866317692932) (lf 7453250294686092181516) (lf 1459205866317692932) (lf 1459205866317692932)) (lf 8121016393)) (node (node (lf 2214731785) (lf 1116978478823964700) (lf 2214731785) (lf 2214731785)) (node (lf 97318390292621) (lf 8412697187890150195264) (lf 97318390292621) (lf 97318390292621)) (node (lf 114362699792580) (lf 7305631313796454940698) (lf 114362699792580) (lf 114362699792580)) (lf 1657386792661942320)) (node (node (lf 118209782210711) (lf 15301640199) (lf 118209782210711) (lf 118209782210711)) (node (lf 1499315) (lf 131956831289446) (lf 1499315) (lf 1499315)) (node (lf 1728595) (lf 891813893100847152) (lf 1728595) (lf 1728595)) (lf 3162371)) (node (node (lf 846763051944411276) (lf 8855464059666025971736) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 104466222497946) (lf 7305658325498614562824) (lf 104466222497946) (lf 104466222497946)) (lf 69825364451415) (lf 3162411)))) (node (node (node (node (lf 1138821) (lf 3359031) (lf 1138821) (lf 1138821)) (node (lf 12819095703) (lf 117658213859356) (lf 12819095703) (lf 12819095703)) (node (lf 12953575607) (lf 999900281473581064) (lf 12953575607) (lf 12953575607)) (lf 15772459235)) (node (node (lf 1400971) (lf 3342703) (lf 1400971) (lf 1400971)) (node (lf 15503515811) (lf 136351522422836) (lf 15503515811) (lf 15503515811)) (node (lf 1630279) (lf 6272568606372032331796) (lf 1630279) (lf 1630279)) (lf 1071986469458690250)) (node (node (lf 1812127763) (lf 12080734260) (lf 1812127763) (lf 1812127763)) (node (lf 7449600047) (lf 136352864600136) (lf 7449600047) (lf 7449600047)) (node (lf 15906463941) (lf 7305766425083811184672) (lf 15906463941) (lf 15906463941)) (lf 2023603)) (node (node (lf 10330573015638421438472) (lf 1080989262411497483) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 11437512784544503578662) (lf 9150666053121420951658) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 52232775720983) (lf 1071964475802632260) (lf 52232775720983) (lf 52232775720983)) (lf 3244301))) (node (node (node (lf 872488965) (lf 3342661) (lf 872488965) (lf 872488965)) (node (lf 106113677861009) (lf 1080949680932519964) (lf 106113677861009) (lf 106113677861009)) (node (lf 141300197744817) (lf 8191264170624869285896) (lf 141300197744817) (lf 141300197744817)) (lf 129757741858980)) (node (node (lf 139275) (lf 3219847) (lf 139275) (lf 139275)) (node (lf 828759099600830600) (lf 963870384271835190) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 8486466154191170060422) (lf 936849887495585812) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 62129856929895)) (node (node (lf 10182728842672787832836) (lf 12885426187) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 11215908654132681342992) (lf 8855419057754612645974) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 6375989323) (lf 828755801064947750) (lf 6375989323) (lf 6375989323)) (lf 16712130791)) (node (node (lf 85232590831888008332066826) (lf 94568200896536) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 9076653868811560468630) (lf 6272568599774962565128) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1108007568553853078) (lf 8191291221909447508030) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3211543))) (node (node (node (lf 11074183301) (lf 3342673) (lf 11074183301) (lf 11074183301)) (node (lf 12013854883) (lf 8412697176895033917484) (lf 12013854883) (lf 12013854883)) (node (lf 13356277955) (lf 7453178237092054122508) (lf 13356277955) (lf 13356277955)) (lf 135805189808295)) (node (node (lf 1302663) (lf 981868290979348504) (lf 1302663) (lf 1302663)) (node (lf 15771984035) (lf 9150620988537844842550) (lf 15771984035) (lf 15771984035)) (node (lf 44535120437257) (lf 7305766419586253045782) (lf 44535120437257) (lf 44535120437257)) (lf 131407411994799)) (node (node (lf 47832447000599) (lf 1117010364661170262) (lf 47832447000599) (lf 47832447000599)) (node (lf 16174686353) (lf 8486529214475047567450) (lf 16174686353) (lf 16174686353)) (node (lf 1513254010252492816) (lf 891803991590617126) (lf 1513254010252492816) (lf 1513254010252492816)) (lf 2105533)) (node (node (lf 18143888187405) (lf 119856968712216) (lf 18143888187405) (lf 18143888187405)) (node (lf 16711688377) (lf 7305631303900850290696) (lf 16711688377) (lf 16711688377)) (node (lf 122610245066955) (lf 1071978764487606360) (lf 122610245066955) (lf 122610245066955)) (lf 3211553))) (node (node (node (lf 9740205143286557491204) (lf 3391845) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11611185285) (lf 100067638165556) (lf 11611185285) (lf 11611185285)) (node (lf 13490495683) (lf 7305703363693911605260) (lf 13490495683) (lf 13490495683)) (lf 8121098313)) (node (node (lf 5436088337) (lf 864785690750451723) (lf 5436088337) (lf 5436088337)) (node (lf 6936768500368374268044) (lf 126456722931776) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 114362699792520) (lf 7674737332057157451802) (lf 114362699792520) (lf 114362699792520)) (lf 132507191877809)) (node (node (lf 7896026205551489900678) (lf 15436144742) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1466515) (lf 136355146301546) (lf 1466515) (lf 1466515)) (node (lf 1794259) (lf 7674737344151785357360) (lf 1794259) (lf 1794259)) (lf 3318163)) (node (node (lf 2214846487) (lf 7379472334386467536924) (lf 2214846487) (lf 2214846487)) (node (lf 1548469) (lf 8781397851398063046664) (lf 1548469) (lf 1548469)) (lf 12913148743045081579550) (lf 3309867))))) (node (node (node (node (node (lf 286725) (lf 3522861) (lf 286725) (lf 286725)) (node (lf 6375596059) (lf 8412526031313100505116) (lf 6375596059) (lf 6375596059)) (node (lf 12953559197) (lf 8191120055436793167880) (lf 12953559197) (lf 12953559197)) (lf 1004422578034032798)) (node (node (lf 10268844169) (lf 3309929) (lf 10268844169) (lf 10268844169)) (node (lf 99517413499013) (lf 900818889976905780) (lf 99517413499013) (lf 99517413499013)) (node (lf 15369543875) (lf 1071957875780075532) (lf 15369543875) (lf 15369543875)) (lf 61030076801099)) (node (node (lf 14026940557) (lf 1026915279751708683) (lf 14026940557) (lf 14026940557)) (node (lf 8707709976289488437388) (lf 8855464081656258527296) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 13893198019) (lf 7305658338692754096160) (lf 13893198019) (lf 13893198019)) (lf 1085498367919390896)) (node (node (lf 48929945346069) (lf 15704612970) (lf 48929945346069) (lf 48929945346069)) (node (lf 169328347742228) (lf 8855473108646722584676) (lf 169328347742228) (lf 169328347742228)) (node (lf 14430134419) (lf 882809992917844030) (lf 14430134419) (lf 14430134419)) (lf 3514795))) (node (node (node (lf 1204359) (lf 3350935) (lf 1204359) (lf 1204359)) (node (lf 35736342700049) (lf 125354795368476) (lf 35736342700049) (lf 35736342700049)) (node (lf 12819292335) (lf 8191210127429340741640) (lf 12819292335) (lf 12819292335)) (lf 15504007331)) (node (node (lf 9887652990688889487364) (lf 3424627) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 8486322024707295297670) (lf 8855473082258443518004) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 98531217821735768226848774) (lf 6272586620770541846548) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 16175177963)) (node (node (lf 14161191059) (lf 864791188308672523) (lf 14161191059) (lf 14161191059)) (node (lf 11745452199) (lf 8634112164368642523208) (lf 11745452199) (lf 11745452199)) (node (lf 129756332376260) (lf 8191246169420499304480) (lf 129756332376260) (lf 129756332376260)) (lf 2023543)) (node (node (lf 101715631349911) (lf 1080990363735162982) (lf 101715631349911) (lf 101715631349911)) (node (lf 105015777091735) (lf 7010393326728413020168) (lf 105015777091735) (lf 105015777091735)) (node (lf 103367511405016791359471638) (lf 936859785516154954) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3211535))) (node (node (node (lf 2483134469) (lf 3293511) (lf 2483134469) (lf 2483134469)) (node (lf 864779649745617040) (lf 100067101294636) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 9445602264933595545776) (lf 5682263784414951669772) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 7449927751)) (node (node (lf 647199) (lf 3441023) (lf 647199) (lf 647199)) (node (lf 101166882259080) (lf 9150566945342316298294) (lf 101166882259080) (lf 101166882259080)) (node (lf 48933166964805) (lf 828750302432985110) (lf 48933166964805) (lf 48933166964805)) (lf 69826438324327)) (node (node (lf 12147925139) (lf 13422362631) (lf 12147925139) (lf 12147925139)) (node (lf 132503030849709) (lf 136353804124246) (lf 132503030849709) (lf 132503030849709)) (node (lf 14027448523) (lf 891813892429758502) (lf 14027448523) (lf 14027448523)) (lf 16577650871)) (node (node (lf 10537361555) (lf 105563317338136) (lf 10537361555) (lf 10537361555)) (node (lf 12953526455) (lf 8191029983444245594120) (lf 12953526455) (lf 12953526455)) (node (lf 66526426767385) (lf 8781541999571487998020) (lf 66526426767385) (lf 66526426767385)) (lf 3408153))) (node (node (node (lf 188423) (lf 3227993) (lf 188423) (lf 188423)) (node (lf 1351717) (lf 131952938975276) (lf 1351717) (lf 1351717)) (node (lf 14161600707) (lf 7305631306099873546252) (lf 14161600707) (lf 14161600707)) (lf 1108016365720617126)) (node (node (lf 1695919) (lf 819740897712504843) (lf 1695919) (lf 1695919)) (node (lf 24741897609229) (lf 1116992771602710582) (lf 24741897609229) (lf 24741897609229)) (node (lf 48933703852041) (lf 891795195497594902) (lf 48933703852041) (lf 48933703852041)) (lf 1080995317645164718)) (node (node (lf 87421443301523) (lf 1026940571136852058) (lf 87421443301523) (lf 87421443301523)) (node (lf 3557187603) (lf 1117012562812010586) (lf 3557187603) (lf 3557187603)) (node (lf 14027448521) (lf 8781442906086034505770) (lf 14027448521) (lf 14027448521)) (lf 1720444884563640382)) (node (node (lf 88521223397525) (lf 125354526933016) (lf 88521223397525) (lf 88521223397525)) (node (lf 12684976283) (lf 828752500516749320) (lf 12684976283) (lf 12684976283)) (lf 122060489244826) (lf 3227941)))) (node (node (node (node (lf 286731) (lf 3309873) (lf 286731) (lf 286731)) (node (lf 10805829787) (lf 8855256896282189807644) (lf 10805829787) (lf 10805829787)) (node (lf 1564735) (lf 8781442887394336833544) (lf 1564735) (lf 1564735)) (lf 1004422578034032798)) (node (node (lf 1138699) (lf 3441003) (lf 1138699) (lf 1138699)) (node (lf 1368103) (lf 8412697181293080428596) (lf 1368103) (lf 1368103)) (node (lf 15369576645) (lf 7674737324360576057356) (lf 15369576645) (lf 15369576645)) (lf 1630363545428901930)) (node (node (lf 11879587985) (lf 94566456066059) (lf 11879587985) (lf 11879587985)) (node (lf 4228259887) (lf 9150666030031676768320) (lf 4228259887) (lf 4228259887)) (node (lf 15772246211) (lf 7674638256163890004000) (lf 15772246211) (lf 15772246211)) (lf 974947)) (node (node (lf 18143619751945) (lf 16643981323) (lf 18143619751945) (lf 18143619751945)) (node (lf 846777897163571348) (lf 9150666049822886068324) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 1720516) (lf 104465953390654) (lf 1720516) (lf 1720516)) (lf 3211529))) (node (node (node (lf 1335435) (lf 3473729) (lf 1335435) (lf 1335435)) (node (lf 10625612834976808763408) (lf 136349911810076) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 35738356162593) (lf 882780299661443080) (lf 35738356162593) (lf 35738356162593)) (lf 1876069)) (node (node (lf 10537279629) (lf 3375481) (lf 10537279629) (lf 10537279629)) (node (lf 12416589991) (lf 7379562420672666271798) (lf 12416589991) (lf 12416589991)) (node (lf 127007083520195) (lf 693635712381304852) (lf 127007083520195) (lf 127007083520195)) (lf 16175177957)) (node (node (lf 12013756563) (lf 1026920777309929483) (lf 12013756563) (lf 12013756563)) (node (lf 16040452263) (lf 8855491107652069310536) (lf 16040452263) (lf 16040452263)) (node (lf 129756332327052) (lf 855785095276511268) (lf 129756332327052) (lf 129756332327052)) (lf 8121147447)) (node (node (lf 720660063086346376) (lf 128651317035019) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 105015642742935) (lf 5682263782215928414216) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804653068487) (lf 122058139484248) (lf 135804653068487) (lf 135804653068487)) (lf 3326223))) (node (node (node (lf 9463472261) (lf 3244363) (lf 9463472261) (lf 9463472261)) (node (lf 2885984291) (lf 8043681230626878980140) (lf 2885984291) (lf 2885984291)) (node (lf 9445602263833815416992) (lf 5682272791614206427148) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 61029808136231)) (node (node (lf 1187975) (lf 702645114081869848) (lf 1187975) (lf 1187975)) (node (lf 11745468587) (lf 131953610063926) (lf 11745468587) (lf 11745468587)) (node (lf 5436416071) (lf 828753600967917590) (lf 5436416071) (lf 5436416071)) (lf 110620845065368920025317422)) (node (node (lf 10268876933) (lf 1035937874786959432) (lf 10268876933) (lf 10268876933)) (node (lf 11879686289) (lf 1117010363788755030) (lf 11879686289) (lf 11879686289)) (node (lf 13893198023) (lf 999900283486847014) (lf 13893198023) (lf 13893198023)) (lf 141303956299961)) (node (node (lf 14698111123) (lf 8412616101106624823320) (lf 14698111123) (lf 14698111123)) (node (lf 16711622839) (lf 6272586614173472079880) (lf 16711622839) (lf 16711622839)) (node (lf 1549304248486395928) (lf 8191264204709729747014) (lf 1549304248486395928) (lf 1549304248486395928)) (lf 3195163))) (node (node (node (lf 1237127) (lf 3490139) (lf 1237127) (lf 1237127)) (node (lf 55528894275589) (lf 9150611975841031946284) (lf 55528894275589) (lf 55528894275589)) (node (lf 8338874188302428700867) (lf 7453232280287582666764) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 6913040457)) (node (node (lf 2214731789) (lf 1026906483658555403) (lf 2214731789) (lf 2214731789)) (node (lf 1351104630041640972) (lf 900825487046672448) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 110514274869385) (lf 8781650060673777647638) (lf 110514274869385) (lf 110514274869385)) (lf 7584210993)) (node (node (lf 118209782161559) (lf 1080983764853276683) (lf 118209782161559) (lf 118209782161559)) (node (lf 1482931) (lf 136354743648356) (lf 1482931) (lf 1482931)) (node (lf 16174948497) (lf 7674737340853250474026) (lf 16174948497) (lf 16174948497)) (lf 17249018049)) (node (node (lf 103914654638229) (lf 136349643374616) (lf 103914654638229) (lf 103914654638229)) (node (lf 12013887643) (lf 8191093033839028895752) (lf 12013887643) (lf 12013887643)) (lf 745501) (lf 3260711)))) (node (node (node (node (lf 548899) (lf 3473717) (lf 548899) (lf 548899)) (node (lf 10671579287) (lf 9150449837458353291292) (lf 10671579287) (lf 10671579287)) (node (lf 69823350956063) (lf 909828288926007304) (lf 69823350956063) (lf 69823350956063)) (lf 7181492323)) (node (node (lf 614411) (lf 3244399) (lf 614411) (lf 614411)) (node (lf 88859811120685952352403462) (lf 126455917625396) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1613957) (lf 8781559983183671934988) (lf 1613957) (lf 1613957)) (lf 131407411962027)) (node (node (lf 1204243) (lf 900818886352863239) (lf 1204243) (lf 1204243)) (node (lf 7449468971) (lf 126457259802696) (lf 7449468971) (lf 7449468971)) (node (lf 8634058124478159274122) (lf 101165807894560) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 1666396739890462770)) (node (node (lf 10330573015638421454868) (lf 1138814) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 30239992635415) (lf 9150666050922397696102) (lf 30239992635415) (lf 30239992635415)) (node (lf 1605780) (lf 936856486981271620) (lf 1605780) (lf 1605780)) (lf 3326217))) (node (node (node (lf 1597603) (lf 3195205) (lf 1597603) (lf 1597603)) (node (lf 88521223381137) (lf 8855473069064303984668) (lf 88521223381137) (lf 88521223381137)) (node (lf 106115691421873) (lf 8191246156226359771144) (lf 106115691421873) (lf 106115691421873)) (lf 125909316706469)) (node (node (lf 11610988677) (lf 3506553) (lf 11610988677) (lf 11610988677)) (node (lf 11879620745) (lf 109963377180726) (lf 11879620745) (lf 11879620745)) (node (lf 127008023109831) (lf 7305631310497920057364) (lf 127008023109831) (lf 127008023109831)) (lf 15906676909)) (node (node (lf 29138736029715) (lf 900825483422728203) (lf 29138736029715) (lf 29138736029715)) (node (lf 62126769446959) (lf 1117002667207360584) (lf 62126769446959) (lf 62126769446959)) (node (lf 6376005711) (lf 7674737337554715590692) (lf 6376005711) (lf 6376005711)) (lf 7986798679)) (node (node (lf 828750302635262088) (lf 136348771008632) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 9076653869361651925142) (lf 5682272789415183171592) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 999917328870719638) (lf 891817185730150462) (lf 999917328870719638) (lf 999917328870719638)) (lf 3277077))) (node (node (node (lf 10000375941) (lf 3244369) (lf 10000375941) (lf 10000375941)) (node (lf 12013838499) (lf 117659287601196) (lf 12013838499) (lf 12013838499)) (node (lf 5033746499) (lf 828747003226963980) (lf 5033746499) (lf 5033746499)) (lf 135805726941383)) (node (node (lf 1302667) (lf 864774695634010123) (lf 1302667) (lf 1302667)) (node (lf 15772000427) (lf 9150611981338590085174) (lf 15772000427) (lf 15772000427)) (node (lf 4899528713) (lf 101165136805910) (lf 4899528713) (lf 4899528713)) (lf 132507192058063)) (node (node (lf 12147925125) (lf 14362402902) (lf 12147925125) (lf 12147925125)) (node (lf 132503030833297) (lf 131956025983066) (lf 132503030833297) (lf 132503030833297)) (node (lf 16040714439) (lf 7305793449980110340134) (lf 16040714439) (lf 16040714439)) (lf 16712122552)) (node (node (lf 18143888236557) (lf 8486466127796380549144) (lf 18143888236557) (lf 18143888236557)) (node (lf 12416622745) (lf 8191047997842755108872) (lf 12416622745) (lf 12416622745)) (node (lf 6107521051) (lf 1071965570348023878) (lf 6107521051) (lf 6107521051)) (lf 3391773))) (node (node (node (lf 9739988966106397196292) (lf 3342687) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15369281699) (lf 1080958477025542188) (lf 15369281699) (lf 15369281699)) (node (lf 11953940559313576148996) (lf 765688908372852748) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 8121098341)) (node (node (lf 3288473609) (lf 85771236130844) (lf 3288473609) (lf 3288473609)) (node (lf 95119232770189) (lf 8855419045659984740416) (lf 95119232770189) (lf 95119232770189)) (node (lf 936859236700815496) (lf 828753601236353050) (lf 936859236700815496) (lf 936859236700815496)) (lf 132507192107217)) (node (node (lf 6715326495144419672198) (lf 15301927012) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12282388643) (lf 136354877866086) (lf 12282388643) (lf 12282388643)) (node (lf 6107619411) (lf 936849889374634032) (lf 6107619411) (lf 6107619411)) (lf 3195139)) (node (node (lf 846764701413179532) (lf 9150620972045170425880) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 103366039781530) (lf 7453232278088559411208) (lf 103366039781530) (lf 103366039781530)) (lf 69825364451407) (lf 3195179)))) (node (node (node (node (lf 1204357) (lf 3408183) (lf 1204357) (lf 1204357)) (node (lf 14966579351) (lf 8412679153700431380508) (lf 14966579351) (lf 14966579351)) (node (lf 12953575599) (lf 1071957875511640072) (lf 12953575599) (lf 12953575599)) (lf 15369789635)) (node (node (lf 1663115) (lf 3457393) (lf 1663115) (lf 1663115)) (node (lf 12282355879) (lf 12080627764) (lf 12282355879) (lf 12282355879)) (node (lf 56630687899719) (lf 828744804740546580) (lf 56630687899719) (lf 56630687899719)) (lf 1071986469458690218)) (node (node (lf 5570224147) (lf 1026919677798285323) (lf 5570224147) (lf 5570224147)) (node (lf 11879702699) (lf 13422805064) (lf 11879702699) (lf 11879702699)) (node (lf 13624713357) (lf 7305793446681575456800) (lf 13624713357) (lf 13624713357)) (lf 1859795)) (node (node (lf 88520954929301) (lf 1117018059967332363) (lf 88520954929301) (lf 88520954929301)) (node (lf 11437512784544503578646) (lf 1117021358905032810) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 48934106488855) (lf 936857586492899398) (lf 48934106488855) (lf 48934106488855)) (lf 3260685))) (node (node (node (lf 1409359877) (lf 3162439) (lf 1409359877) (lf 1409359877)) (node (lf 7084274890716363292816) (lf 7379508371979579588652) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 106115557171361) (lf 936823495189987336) (lf 106115557171361) (lf 106115557171361)) (lf 125909249589412)) (node (node (lf 253969) (lf 3416479) (lf 253969) (lf 253969)) (node (lf 101166882275492) (lf 119858981978166) (lf 101166882275492) (lf 101166882275492)) (node (lf 8486466157489772093574) (lf 891794095985967124) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 69826572574827)) (node (node (lf 86321931657363) (lf 1026926274868150283) (lf 86321931657363) (lf 86321931657363)) (node (lf 11216124826914795126800) (lf 125358687682646) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 7449731147) (lf 828759099599880230) (lf 7449731147) (lf 7449731147)) (lf 16712130775)) (node (node (lf 10404368998033136959498) (lf 8855211858086892765208) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 106115288719541) (lf 828744803935240200) (lf 106115288719541) (lf 106115288719541)) (node (lf 9076798001593970114710) (lf 999903577189843006) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3227927))) (node (node (node (lf 13221666949) (lf 3359063) (lf 13221666949) (lf 13221666949)) (node (lf 15235080355) (lf 8855419034664868462636) (lf 15235080355) (lf 15235080355)) (node (lf 13624713411) (lf 8191048000041778364428) (lf 13624713411) (lf 13624713411)) (lf 1108016365720846534)) (node (node (lf 1433735) (lf 10201653272) (lf 1433735) (lf 1433735)) (node (lf 8633859947400709554314) (lf 1035927978309894198) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5973286981) (lf 855766398478565398) (lf 5973286981) (lf 5973286981)) (lf 1080995317913796814)) (node (node (lf 47832447049751) (lf 117656200593419) (lf 47832447049751) (lf 47832447049751)) (node (lf 8855301943827497320592) (lf 8855464095949909688410) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 12396716465226540187664) (lf 8191246172719034187814) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 1941693)) (node (node (lf 2214830101) (lf 8412697165899917639704) (lf 2214830101) (lf 2214830101)) (node (lf 136902151184537) (lf 7453205256490795139080) (lf 136902151184537) (lf 136902151184537)) (lf 122610245066907) (lf 3244321))) (node (node (node (lf 9740205143287027277830) (lf 3424613) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 15369347237) (lf 7379562419573154644020) (lf 15369347237) (lf 15369347237)) (node (lf 13490495683) (lf 8781442889593360089100) (lf 13490495683) (lf 13490495683)) (lf 1621357445350457416)) (node (node (lf 5436219409) (lf 981879282806915083) (lf 5436219409) (lf 5436219409)) (node (lf 8707709976289488486564) (lf 128655746220096) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114362699776136) (lf 7305649331493499338784) (lf 114362699776136) (lf 114362699776136)) (lf 132507057660081)) (node (node (lf 7896026205551422750854) (lf 15435874315) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1482805) (lf 15704506474) (lf 1482805) (lf 1482805)) (node (lf 1728707) (lf 891809489148756016) (lf 1728707) (lf 1728707)) (lf 3326211)) (node (node (lf 4228128799) (lf 94568469331996) (lf 4228128799) (lf 4228128799)) (node (lf 1548461) (lf 828755799051681800) (lf 1548461) (lf 1548461)) (lf 12913288357382309134366) (lf 3375405))))))
set_option maxRecDepth 524288 in
private def p28938 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3ca60888e0c854f01c415342df813a0b7a25dc073097505de037817682fb01bc0be417f80de05fa046c06d011902ee04c80ba82f701bc0bd417980de05e26f3c09b1bcd074604d81d0897b01cc25e44bf80e612fa25cc07309713c9e39e8e6c9c4711947114de180e23782792c3311d953c8e0ca822a8fdf0844037819f0fdd3c86049811b03aa06ea03fc4e700fd3c7e31480389d8300fc07b8ec10f671e3c45e87b302793c761778817100b22844024f1b81ee3b0278cc4091e2f1ae417f4f158e7e1d4219ec30f01f610bc19e42cd812a081416681ba89831ae4293444d80e61302166c44d05991fee305860d0fa7160c2f5444d8ff61f4a222c44d0eba1112789c56b0a4d1f3645d87cc9e23024407882e9008e028a787c11903060582786c12300713c2e10880e89e13148c2c74f0782d204ca6ffc0551bfd2b0e19586e88f572b0c562866b15810a56034829481971eac0654f058de6157a781c1131e03152c0744eff869203a277ec34b01d11ede44c87b69df710bc11447bb8f7622ec3d8813c9df320fc3c64ef7879a0ed277ac099013e14aa779c841109b22f44264843813a0c7c074435786ae03a2407c10f04811ea6065880f02c51e9606587a50f5222ec456878d108601e400484a28a2f027c28b4ef190a61572762c4dd0ab901fe03f8ec5045d3bbe378855e8fe30e643f84eed807a029a3fcc7910ff11ebe3d780ca9dd7032c3d288bb0f1a01ea774c0650312058a773c79110ad3b963d280ca9d173a2c14a48a5917e229438b4ea180ca3a82771c79110193b8607a8ead80ca01fa750c04100ed3a5e0328ea08fe3019475688750fe20a4c00980071d2d3ab603287950f863ab274cc0cb1d3208ba76fc7bf0fa13a7600c80cb1d3a1dda3fec8750ff93b7619286e8907322b441c4edb84aa0c0a424c82710911e9e3d380ca9c0b032c702855c9db3032c2b18e059c0a1e9276bcecf08693b563c8879c859702541654ed38f7e1f7a3fdc8990ff53b4642e88270f451e863fe88750f413af604c810505f23af2767c8b310591e063c0885c9d9b2314436c8bf10d922ce45a88b28f5b1eb40654e7f9cfe0e02460c8c311823a0a765c54d01d13b262ac860a9d73040475c4ec780de08741d381768feb22ec3fa47ed915a1fb2762c7df0f2322b43c84ec180d23b02761c09105d2029a716c0511c593b0601f80768f3722f43cd480990120cfa75fc4710b1d3af602c80ba8fef22f43fb4eb180d23ac275dc0f105d20cfa75cc099009e02ea3c0c0cb0f021eba75bc7a901953ad606584a50f523ace45688429d63094414a4eaf88ae16842544ead80ee00140b0480b8f3622f44054eab813e3aa62a380e88f7f22b43df480f8f7e22b43d4477d8efa203a753c4850c753a9645d87ba9d47019c02080f503123a8603b8e8781963a1c3c64e9f91321f4a3f4c8bb0fd11f3e45e87ce907f22ec41f4e9d917a1e9a74dc7db04553a6674387da8fdf04840bb47c18f8222643f74e9782c201dc74ac7bb11761e32749c7dd1d2322f43d94e21813e3882747c77d0fe13a36462888d917e2232745c7f101961df43d64e89867a202606588091d0f22ec3d2489f879e1d4a3c2c785113d208e24a863a8f13123c2c7425f8f12208a12ec25d04be1c92723c4071c8d1e2e3c588c09d0b05bc1dc40af815e14ba741c7290ed13a063a683831cff22c4409c8bf102539f62be8e748f171e2c457874c9cf71cdc24f85a29cf30db41c74e778afa164273ac4890b1d39ce09a83829ce31d043b783cb0ea939be3b687529cdb1db43a84e6b8e521d32734ce25007139962bd8e649ccf1cd43b44e6582aa1642731c829103b230c40e4e6181ce183272fc57b1cbb05342c84e5581ce10aa40ac3fd1ca91e0e40a84330f0620b272dc8c11186204272ac3d71ca939661b183829caf022c27e4e5586de05441c74e5382ba0e7a453c76f07ba1d523e5c8a70e2d1e1e3c387ca9ca31e0c410839e90bf230c42f4e4f87e60fd41bd82de9c9b1f64725c8b510293926131832b05bd391e11d80af03e539160ae85a4864f0c9c16f4e438d5614442934e418e6a104c1ce425784ae09541fb4e3f87e60fdc04e825506520b7a703c5350de6381a71ec09f0a9e119428b4e3b833e38e609081589c6f38dc61f84cf186938de27284d3186538d61ff83f69c67155410f85b10c0d38c606a80e5048138be03984bb0e8612e2716c06d021206a40464e2b91321f02714c3fd06de0e32713c0db01c200e2712c25704b21c922dbc7430b6e01cc2a784ba9c4701cc2a784b89c43154428b4e1f8716056270ec0730ea21cf439f84c09c3715640744e198e321c7c2dc4e178a96385610a86069c0f002400084cf0946381c2af4e138ede1d62708c73d0ead383e299856090e7042410881a50481092645d88728487092406882429c1b152c2b94e0b81c60912704c10f06bd381e41f8e059176214a2dec5bd0e3616da701c54b0ae603443054e018b7216dc3a186098a9201cc276845d0975181630480e50c0937ee2a48dfa9bff01b408684f3011937f62a484f1097137ee27885729bf31ae46fbc40d0ec137d6203876090fb22fc43e4df38d721d826f8c05f03ed37be3b38ded915e37ae46188c09bd31cb42e2874c9bcf04c40e84de58e5e1d326f1c57f0b0200e26f0c25b064e0a9a6efc33b05d5) (ReplayFast.packedGroup 6 0x3f14253439b87361c441d150778bb2140a3d0c2e501461e841655075842641ce191842aa0e3034c1235051808e4142837cee90f3941b6797879ca0d71ad431d4fc981da00f47e481d3014941a6026813ca0cf027419480e8a0cb1aac34f50638e461642830c7770f1d417e3c7879b11091ea603387a89dbf076c10181bb1dbe058a3fcc7f905954176172905b84a20b2a82cc0610071093e12782e70595415e31287450e490d4e1a984050d7241560588302a0a7150c32384a4a0a30ba4053880b90160cfa827c217025205fa826c555097d40b62a7902ca0970db4205838ea0931a3420782c907e1411e20e837507e117de2fb86c90ec9411605c81f6a0870f641c74e1387ba384a820c27b071940fe3b78760a07b1afc3b3503b8b1e40e638f863aa06f0ca421550358afa163a819c76d1ee940c62ac86e6a05f1dbc1ef8754a05b119425d502b8e36163a814c76d0ec1409e3898634a04b1abc38650238912165a810c36f07ed407e2fa85daa03b15f42ca501b817207240fa50198e8e16fa80bc747076d40563b8835b0e09404e2bd8592a0230d8c209839ea01f15ec2c8500d892a165a805c88b0ffd40260e490078a2217aa802c4950c81400e16b8e34a0031afc3474fff8c3a1a727fec40f07e53fee28885e49ff31d1c0b785b89fef07242f34ff58ebe1d743814ff3811613fa227c77106b6113a7f8c83710a93fbe458874c9fdb1dc43b04fe79fce0e0a7f5c1530b293fa6310861f00713f9e388874c86af15f42f24347868e0d5a767cecf08653f960aa83909fc70cec1764fe18d563f7e20087609fbb0ffc3b04fdb892a163a7ecc2d70d3d3f5e16b83f09fab095416f4fd3812e02547e8c6130d213f3e03488471d663a3c75b800f05293f3604b853f10953f2e04c810301d13f2608882449f8f1e6c4204fc59df201ea780c21502223c027e1c1dd01453f06311869c9f7f010c26584a51f7b3be403c4fbb8d7214b22efc5df1bcd3ee631186e49f6f384c1224fb5842e068c0bb4fb3879a05fa0b0c209073205827d8c45d0b623d627d7c0f30092029a7b0c6a91ec13eb6108843b048d3eae10982469f5308843064f1f817207ca6ecc04100f5373e3158f1e9b97373c29b85411b95373e6ec85351b9d195e32886570e493e9e2be85ea9f4b18b43924fa388d2119c3924fa18912149a7cfc54909753e762bd858e9f0b07b47c2443d886e10f43b04f9b891202327ccc36d07193e5e29b884a9f2b01bc10e80e89f2700f426e8f91917a01e27c7c1a302b13e3610f81768df71ac437d87609f171aac3514f899cc610c27c3c61d0c753dee21584011ef53e160cf823e9f070d3475c4f0b80de3c2a37fc7010dfe1d827c0c6110c693dfe1c9842a9efb10ac7bdc37507ed3de621080e89eef0c8c1108f029eeb1ac43b04f738442386a7b8c6e70dca3dbe31186a29edb15ec73a4f6b88a6128a369c6d301d13da6090817e9e4b08740378f249ecf191425d4f658f361f727b1c5591e790ec61d883ad0e49386e1988e1a9ec318743514f5f8c4619927aec6a70d453d6e773855c9eb3155425c4f57917a01da7aac64b19193d4e0ed813c9ea3152425c4f4f8702204c41584308ef7058c715877a9da716741158ed302c53d366ff85969d37212c74d4143828609d401c4f4b8d461874315828c9e9311742264e9d88a63a727a3ce2505193d163c8807a9e87155c7a0c45d09753a8e07b84e71d453cfe3bf88109e7b0cc43734f3b8a92113279cc21d1e6f04840bb43018aae03a217ec3010ebe0bf279ac1271ce93cce2b5870c9e631aac3b04871806604ac1c7828c90c7218c4384f2f8f2201da787c7f900ed1ece01f87b300ed3bb635683029dd31ed409e4ee582220902762c8310865118e23184610e493abe103884a9d471bc429c855e9d170cc42154e07903a2042461c76d0eb122fe1dd8178917b1e3c3cd80a491771e7405243bb8e8e0ed21d9c3b30e3a0eea45ac6f30ac901fe032807e915b01a474548ab83fa3a8a2dbc5b70b710b3618a82cc915303e476248a38a6e158a450c53d1d5d227607f8e06913707f4787489983fa3ba2442c0911dd901ee032807a80ef019403b407d80ca01f203cc06500f106ee04981ba852701a414940a78122029a0dec093037906fe04981be894b01ac25240a38122028a282c0970a09128e03584a2895301ac25444a780d6129a14bc069052d058e033816282cb019c0b2416180ce0582281c0970a05029604880a48153024405447cb916a1f2a430c8b510c1208645a88208f9322d43e4487f916a21fa400c8bf10011f5e45f87d68ef322b43bc4879915a2212433c8ad10cd1f9e45687e68f6b22b43da484b91763b923bac8bb0ee920ce45d884a906320cc418481b9066206a403c833100d21be43c886e90c721e4431489191422242440c8a111011dfe461877e9117230c4454827904e2272444c827111121de413887690d7209c435485d904e217241ec827107921d643a889a910f21d444345f1913217c2434c89910d11f8644c87e08eef22f43bb4837917a20da3f2c8bd0fc91c5e455871690e322a438b477f91461c5a2f8c8710be100663bf80188ef71dec00c47798ef200623bbc77700311dd63ba80189e4307ec7904f2d8e7a1d42795c73f0ea9392604e8e48864f02741934dfd80e637f26fdc10d1bf5)) (q (ReplayFast.packedGroup 6 0x1c742df4bb392fa30542708d9492fb13542638c1292b71cb43a646678cce4532450c4eb19cd1c462758d7e8ccf25f433387111142135c27584c301c2033c2b986eb00e601c40378063004e006c65f8d7f19ce35748a880f704160c3428c85231b9a324404b853d211600f440487990f1a0294174807703a634e40c08e1e914344ac388c66712fa17cc38888a109a601cc037806d22b12286039807100de01b40318c0d186a2f145fc8541041613243258c2f0a32148c61d8bab114203c47e7466780e601b44ad86671766134c5da46678cce256e4be9155229a01cc4ad91290986038406782b5229215cc37e84d700e601c403791510a3213ac69c8d2519ce35746eb8dcd0a8a0c6c899495b8be61c4426180e1019e01cc037806d0ae61bf44ad8c3522b32f042ce895692b701c403986630be61c44037806d09a62f145fc864f0b42256a8a3c073228e456426a84d11b5145666d084e71b3d45568aa914ca2af01cc03684d71c6d4556261915381c2033c37f8572a2a3138c2758dc4a29b454426b914ca2a301cc0368e36849f0c4c127514f86263ac28a6c0732285452e10487f0a29306ac013801b071207bc0ac514780e601b460a8c1b099a306288bcc35221b13246174dd589a6445a674c1c906ea0fca4becdd509ae234c4c68ce90cea25f2674c0e101ba33a44ab860d221937568a3807300da375461a911789be30aa6ead14701c2037403984eb1baa163c2bd9116a28f234c4c684950cf625da8a2c8b1102639628a1c4e909d6374a8a0c0e101ba44fe73b860ea27b21147598e2b1d6e00340b1513b899230b289cc61b0c7944de38f87190b7544d67e6878ca267025c455513186321fc2674c74319d144be37c8760a2071dc486c4feda2063fb4123466789ae199a896c813070d199e03984eb197d198e33387190cc544ae039912989d6135c6d051278dfe0b12892cc1509ce3682891c1dd20dd44868908cf503b6319a890c1dd03aa316a651c189194532de039806f1992061465b511f8e521d9288ec5110d39446e2f0860aa2331ae405c852ea22f15f43035115849a22b2889c60d1881443e22b8502a11b080c846506fa0de0292885c04300f211dc41b878ea2131e3441f84a29f8f3f1c0524f4f86c63d3a7dfc4531f7d3b8e39f8ce89b473cfc1c0464f80e601b4621864f18690cfe771833e91a744244694d5f881e0ef2674c07300de3f12469cda307ba01c46748d6300de33b4885910d1b46037c06e80cf221e091c6948189079e234c1cc842b1b7d33a68858d5f221a01bc0398ce909aa2524039806d2223122427d4d5f9b460f74885859f221a06346d1910f079e01cc06e80711abe037c4698399085636e2887c3e11b454436039806f00da31045e3859f186d442e03780730b7a255a7dcc6651f72199a6d1d10900de01cc2de80711b5e368c66c8d4f0b3e1d5c39e864b12b5442607080dd00e601bc306860b0e7e160c2dd51079836062c5df4c9fa20e06240c78c9ea20f32cc0c28cc6a20b43fc3b0510381ba033c880c247080e090287fc0e1019e1ac42b950fd8826399c87dc43121f320c44655045881a411287bc813070539ee1fe876090c7186c33247378e6e218c73d50f58f26211426884a3001201e2879c6990d36197a7e7c30d1f9d22b618688aca1e31c7c3918264a1df0ffc1f950ed88a6131c25150eb849a0c6c14a4f458aba3d1442b50e9809e040404650e7804600ac018803721cb378c2c94e9f9c4e12ea3eac6db0c46197a3d0c0d501a61ba23cfc2e50f3e06ec00280130f411e7e3ea8e9f0ffa1e7c16580070145438e7ef80baa1c317640df47a186161e8286fc06704161eb286ec46d0e491c2e0cf8178852f0c4c14b47078e0e1d6c38550db82f20ef2823c3fb208d43661fd8760a1af15ec86ac7470e493cee27d8f3b09fd227e3a0889ea1a71d1c2dc43c38786412a868c21320cd433e3458e8d0ec94336288852ca197186c31d50c98e8e16d2863c373028e0e42862c40d0d7202e418150c38902124c01c50c1882610ca7b7c09f013a3dba85fcd3d1a921a246a850998e7a426285ec0db01b2027c04e87190e7a1a9285dc09f013617a285cc9650bea265a85bc08b036942d635787608d4b1a8c35286a70dcd42ce4408816a16309fc17e50af880a026404e835519e142b61b1813b0705329e04c809b03e9312604e8ca71892075c0ed8cb09893329c04c809d189207546314c45993231140eb8c9a9ca71cec72950ab813e026c7d350a991ea17bc4b850a787c23caa678c6b30605329e04c809d0136315467881dd194d425e04c809b19e7312c6794c658e5e429a625cc4b196a076c6324e519ca2231a679d09719e54296852839ea14f0e7c3a690a584be22e2851c5730a55428604f809b0fa5417e01e905f00f1427e04c809b03e542763e588c6a1371cfc84cc76f0ea9425e65481dd18b1312e0ea81d71895425613082630e49424e3ae837b21231c9413183f6a11f025418587aca11b04743d4508b812e14f442550898e621d9a843c10f210b084c0745083821e420610a80e8a0ff014c0464b238cf619dc59448c18ce219d43368b228b5f230445744698b0a16bc23487248e2301bc388507d8b063fda83dc6130c6941e683380e901360fda767cecf1bc93f162bd85ba9f7b3ef4251471180e616f21d1c53509a2) (ReplayFast.packedGroup 6 0xf843ac4bff8e361d525f3c7330ec92f4686487ee977f1c6c3a84bab87fa0fc23d2c7a5000600447de4ba587e60fe41ff8e48971304848074b2d8e421992595c61d0d5218f2592c723077125f61b783fd07e5255e0be8f69036d0a5e2ac82210c150946128829691bf0d1414648cd8cf219cc33e8b889183041417c835e9177228459686bd1661228636086bf164d226e71b84d722851ff633586790cee2caa3fccb2511822c823fac06d0202386a3f8c57d0bcd1fa639284630f87189c01c47bb88ba3d423d9c4550a050c9e21583fb07ed096e12d83268f1708440818f848e23154488d46e182523b1a36fc6ab0c52143c34e466788be163a129c253054d193e36f80e70dc1116e16b82fe887f0bd421cc05b01750f9629a845309b20124079806388ea3fc42ae401b8036018c26b806f00da134c5e243978f3a1f9c13842fb826a403a165c78b0ec905960ef822a81bb17840e840cf85961ff4847406385f6006c333813500c6167c807895680c70e5c031806d0cce04d403781af11bd018e00d915700c6130c07080cf0ae603743b8843f2209037626180e1019e199c00d83970ae601c40368bf90232018c06e824503a60f945d58045087216640b287bd0f861e6c74780a501e2303437e8c430c9e0ad48758bec82cb01b40388bf901be03740b081651efe309221cc06d003603740678397048a03841f28bab03a6444c33380450232006c3dd80be87cb01b4291910c872f199c09a85970986006c03686670302060c5f191570a42038406e80cf072d018e333806d00c60f940c2818718350f9600d806f00da2efc26a8cd6872f3fb42b94063a28e01b417d801b00c625f460d40638cce01b403782fb177e04640388bf30036130c07080cf0a462e940228519182e14ec22b857300c61ef40b083971822080c5e883e5224d018e048807100da2fcc06f8063005221343cd8777119a14141268bff0d0a2f9c16f82e105e6029c0788c08872f0bec036866700de2efc00d811902c6167c60d42fb89ae006a05fc20b0b42058a00dc0bf00e644a400d80bf00e60e5c388801b0cce02fc21c807305f510e63d9807322861fa4275818501ba01cc0388d5d08b63c6c21c878f0f363f223f4c4eb19211ece039806f11411cde19d843488b703dc039807100de339c6ae8db7061a452a220c2b50c790e5e220807309860374067914322a6091420680732286110406f80cf06be100437f42fba286148c8a8401b817e199c039801b1a260bec686839700e600fc63380ed08b622ec0398c6701da04d465b87e888b701cc63380ed00de33240388d07026a32dc01f912108b63474104913088b701cc1f68d0b08b60b9c15a8cfe88b701c40398d0704a20c4c0768f0f05950bee333807300de006c664811900e2341c09a80bf196e3c6c186878d0fea3a940b08d1d05f6116c633912107da4174685445b817e006c1cbc07309d2138c69185231a3d0bee039806f1992046409a8cb700e23b04683401b88b6006c17d80bf0cce01bc0398ce50232063c07a87b280370bec05f8667031e03d4067807300e201bc00d81d303ba075422d8d5b19ca323c67e81fd01760b841cb8ebd05ea34dc6b78ea1049a0c4c3fc439780de01cc67280711ab635f41cb8f1b0fe21e346da87f507da416c6b7445b89d202fa1cbc073061a0c641898d7b07da359217dc2fb03fa02fc333806f00e6063c07a803f09c6338c03b85230f1e314c3cd87ce85f702fc33384c301c2033c87f857305f60e5c22d87368fd300fc7974737831e03d401f807300c61d8437f86f909c601dc3c6878f0f361f3c63e8c9319160c3428c8fcd1919116e07080cf098615cc87f85230a36063c07a803f00e6018c3b086f91afe0c6c2718dc1226a01da1cbc0bf00e6199c038839718da148c2718d56872f01bc039807119a204640c780f5007e448a17dc0bf09c60bec05f8667031e03d401f807300e20e5c636906d0f9d0e5e17d80bf0cce063c07a803f00e601dc3c6878f0f9a1e6c3e7845b191614641cb445b80e60f9c7908c5a872f063c07a803f00e601bc03180770f1a1e3c75287e90f361f3c6298c8d18e6046444c889b09d60c4c4668eb1072e422c2bc845b0e6d0bee3ae80e1019e130c2b990ff0036308417d90e298431d74067801b18420d448714d7f89c6371a610c07100da0b0246dc1350b2d02fe039806d0cce30546eb80bf18691f3e0ee87ce919b025412887768f9f03bc05247b18d6218f20dec747077902fe036807300de2f040c3813501ba009c73b80bf175206f45ea81d103d2236a0dec06d00e601bc5e08187026a39dc05f8ba90232038410181630f7a1f3c0de87b1201e165c28f8c3121c2385461b47b180da01cc0378bc1030e04d45ee81af03aa23320dec06d00e601bc5e081870232080c0b187bd1d221f3c05f8ba9026a074c09e81bd009a30ac28f8c310bb21ec461b48db835e403c46d47b181c203748078606817f01b4039806f1782046405f8edf17a902fe022806d00e601bc5e0811900e22fd406e802703a2074c09e87b10f6a3a943ce816102c6308405f83ed014635fc6014dd78cce01b4039806f1782166461a859d1bae30da70fc0451ea5375e09a91409b9b011407791229aff0b941738c0b056a2faa69cc4cf22751e063c08560997f09341494c3b8d82104c8444c138e46))) (q (q (ReplayFast.packedGroup 6 0x378c2c751b18d6219ec58991af891215ac27c8eb90a5d469e2db91a6a35b139426f84d31b8546ae2fa8b3ea3531c841f851a79c7a17bc5a8849523121c3c5a9867509ea2c4a8d2cb690cea2c528cfc5c1167d44ee358913b092a4624899875d0a5e145c07380d501ca3a8405d801f1ef916de2db919b8d62440a886ce4b10fe0e1488686348b6f16dc88dc57d1fb5415631082770c7935ee35781cd07fe35ec88d470f8d5e432a2dbd0550b6e2a745b78a6904da15f42c78e7708e204d485945b78b6e1c3c57d45b78b6e1c3e82a919f0afa179c73a858f08e239dc09a90b304da19b424b919b0e1e29445318f0d0b82189c1bd8a57191b1d0c392470f8e1e09b464688b10e9a1ca48d0c67b163d32362be91a08e1f19ec52845b7984a44c482a919f0afa179c73a8e770b1e125c0ac8135220a14348cd8c21162a3c341bd870f0b822cfc7fc85b7191a068427284eb18311c3e24b857d234a1c3c3898e80a34b44c404f85010cea2da43f4874516e21b2456451a3853a198a859d0b320f5468643e881320f644341c3519f952a15f473a919d8cf62a0a889c29d0c4e0992886c471026a165282ac57d0bce44c4284850d0d660ffc0e6857d013e466c6bd8347221a444c1bd905507e1466e73a9120a2932e148a48b768d93104c1b18de51d82319445888af117207f4409888d103a20c48a6868b1c8210c436480fb222946663a287e8a32f15f48cac061232701742ca4ffd83723ff28c8c6c722923a34844518f8bea45fa8c6c3750e821c92750cea105bd462e38e8664a3131abc2a391330a2d452e3578e3d0c36452c31d8553090a145a8c3c42b07e146161ba83f8a307104c7a74507813e039c0728507007210ac1be83f0a2ff4524746917ea2771abc89d518190ea211a750c6211d41409e8138380a2ff1b1c3988764a2fb0d8c4528feea2870a8c8a1517b86a2431289dd1332276145a8bcc2df07e13df60e88f7d07e90f2e1ba9047083a1d041e5825b076945de1b187390efd1a46409888d0d220e0a8bac35b088d45ce35d9154a16742cc1c35171a1f63fb276ecedd0e1945be2208752a2db0dd48b5c745077145a639f8e6c9eff186c3a28f7ea2cf2b448a88a68a2cb09b473fce7f1bc9458e0828706a2c31db444f515f84b60f1c606515d881e0fc28adc72307f13bf61ae8efca2b308944e051578ad61c0a8aac3330e0d454e35d8feca2a309b48a6c3630701437623590dca29744e433182a90e0d40fe1fd903ea293185c363868aa28f1d4c1578704a28b0fec1ba841d07e5450e3a28c0ca2831db489dc5470aa61c0a82ad0550e0d44d685983849eff0a8c332462d88263dfa236c46d0c5944ce236845f0c7544c62c581cf0bcd44b63a1865ea2570dd482b512989ea015427e5055813e154c19890549d8b3b144654f7d83a23df2891c21903a1448600d8948a2270ffc889511b868e443413c82fea227146c37f83029cff0d8c73f510d868e00e405b8302a0ab0d1c82a80e8826311ac0988e270a2d441628c85470b1e15fc2be851697a32f442de50ff8a8e15ca87ac22513cd2cbe2028b2e9e473c8c3a646918e261a42871c09f1bc6163c2c8845f028a00e2542c6770cf62a12870c5170a8e14ba783c1411e0d426e58a908f8b8e279a845c023092e02dc28b85690a5d421e072842a9e1b027c2c7859108be3c32836c1d101ca145a82ec4971fd5416e09181589d9f17045a14ec188263b3a4a8c01b12a135ee0e782d307fe15f46bd80390162125c297859502263b0280fcb35173219bc5c8501b81ce145a070c56d01d100ae01580e0a017103c3b44fff8b0a00e276bced70e993fc61a883069fdb1cd42098766846708cc07440e181c2145a7e9d1190a8e18ec7e7c46d0a2d3f2639f85b49f871c7c38c85b49f6b122c8654fad876e3e4e10b812903a13e1608885729eff1e0c72c4f458c363d127a9c429076d0bce16282f305853d1639e865e9e67392c1c34b298d7e1b1c5944f2f8d7e1b1c5ba4f23a25a22c2790c5f521f93c6e01c837d1e1f161c3924edf8bea2d02769c58702e64062763c0ff1db13b0e4ab81b49d8301741834eb181c6091a2d7c5af0e993a8612a8640965f0d3418348a191422cba748c0610a5d3936246852e9c9345146f24e37a0021afc44888c90ecd0a2e24c828b0c81387e36090889c37083c0744e158cea2da26ebc27f0c85371e13f863c9b8339341c34db586561c126bfc20f048935f61a783069af70b3c0e680e89adf0cac3724d6581f23d123cfc30f0f3d050e14081429abb0804769407f81f201fa438c12110e1356e07c90f49aaf03d479143a381f20e8a5d2c72117491fd604c87f488b71ab422d4d39821e3eb269bc11b1c3d34760238ec29a17135c69c4cfd89ae4542591c66d1645339e07980a499cb0c8c8434ce3808a3f0a668c577203d3326200901a996f1ac47994c9381e63e4a451c0fd11451ece29987b28e23086c3884c918436037221fc105087d1f3e02287ce8e1708443854c8f8826399a646c1291f692216076888497570dbc5d543c38d523ffa0a5c14b07850f7e1ef909a8bbf086c2ef4c7d8d2e3922610cc7d01220254481897918422612645c059051931f6481826d12f131ce15d870698db07242f44c538ab20cac0744c4384da0bba612c1c90fe13086177900b1fa530361ba83b49813) (ReplayFast.packedGroup 6 0x1ad4767c49521953a8679988029b0b1074823874722bd360e402882f086135ee75c84f899b300e41bd87e890df3364437857d00562dec5b58e75158d199e3338b7a99b3446c437c86f091200ac1668b7b16d62b1e33c8b1890df2dfc2c7802b10de2df45aa871b0afe16042bd85171686039c06a80e50a8e154c2fa8ac7079640bc566817f13d605745b3c3dd19b12b1e5328b7b15fe0d7c19d8d850dda360a515c57b1f91254619d889584da3d3a437c02b16f60b34333c67716d5141e2388596859b125416685068bb7015c05d4507892a41aa166c71f0b1d00ae0d38a990bb600ac0d3866680570b3405c86b10bb6422c1ff802b21c60b4c1398304859b141c0d385db059a199e5aa85ef14550b365bf866716fa1ca41668667100f29945b5826d100e164473a814d1632171c4f5480790de1d3409a88b10b2a21f44098471204d0b3633386b10056027c2bf85170ad246946f1824b16fa15ec1668ecf16862c642e2848913d61c3e0a68596859b1ca42bd840103a614045aa8b43100e0b343a68135014222c40fa886d03723342166c72916aa29945a18b6b0e9a17d413688b1115e2004409886d1bd60bbc1c08cd10ed20d9c16645078d62176c8c484950a0e422c88c858f0056027c83682d31bc5141e24a86b1233644ec31685068bb71c3c35890290a121ac43b68f27220a176a449c6b31fb91c3e88281a70afa30942f385090a1a44c404f870f0afa39d45be8b6b0cf62c62387c57d1cea254435884951af61c3c2ca852f00ae02ec06981050dd21c1a437cb7d1e462a62403cb7d15322dac7e98a648c5b188431d41a78c5a069c333c6b12282145c23586668c5b069c793862c8d230ef460683d102f118b60d390350a321db435887610a12176e76e8ff48b6f04ec112862c834f1a4454e91a7034e1ac42db90c8834f469c200919b0d621a442db802b1c7a027c28088070aea1c6c38f87230afe15ec28b80e701ca15a42a991a51bc63a840d3842b1c9e0fc40dc82c904b63f443348895112621bc56385db22f62e12563cac715f2104c5b341a78afe145c2a980e50af61604391871b1c7a14048d881a7081e22520d3c40107e2096c1de8c0d02f2069c0a681f72297147c2cb4ea18b6e15fc28b85690e4616dc34886b10a022dbc24a914b1d42457444a4807a336201c8c78b6f0c262d645818a69170a2b44209826d06c61cd4886914d118e20443b485d30efd463e8c4850706f646ba403c6b106ea463c88291af23722dbc2008501100e11c444a840f07e20b247e8888f10fe41ec1368a68912b2e148c88b76900f100428085950a5e02840f583f705923f4444a8807188629a28dcc7450c4e1c928d7c4010d62125475085950a5e07ac1fb51a78d2216dc7be517f80ae041405d517b8bea2d1a7becb590bde28ba348d19b0b6e469c01980370a2e039c072869107fe0b4c8bd8f7c8d2316dc8d38691235e45fa8dac25b07e146be20080370a2e154c2b480e501ce0dec010919b0d6200ac71e809f235e2a548da866d152e46f412d8662a36b2a7c20080370a2e154c07280e706f638f4297858f0e361c7c8da8a970cd246c412d9186a36b100404f85012322103c2cb81eb1c9d46c638f871b237d46be20080370a2e15a41bd86b1092a3a848dc852ea34f16dc8bf86b10056027c88291a700564174871518f88021ac4015809f06ea441489981c7231e469e6f191a5816a468e24b852ea31f027c82e803908be14bc0f58594a2670fdc1f9832905bd141e200919b0d6200ac24a918922663a848c7852f0a2e0dd405a8506a31f10043588495231244cc750852f0a2e0fdc05a81c71c4d45fe34885b7224728142f78a8c8d23466c348501b86c63a027e9c72904da3c8a348c6910b6e469c7e9901b0d624326845802b21c60b4c8bd501b8cda00ac71e901b092e117c24490e30a2e19ec2a991a3162d406e864866d08021ac40158e3d013e406c2c7871b0e3e1c8c2bf857b0a2e039c07285690aa614bc05a8de3224619a412d82a5230d448e5318b4104da17d433d8707162e13e463982b71a65406e33d901b1625432671e90c90cf6122458f50c98cf62c7c80dc56b09e93f4e80d8fd2a0db1c8c2c0906d224638d280dd1b5091219ec50c4fd39c7a1ac433d91af14311a468d385b70d22406c5088fd315f5406e348901b1fa61ac484583ff005638f404f90c908be1224871851705a6039c07285532349432688c85470a2e11ac2c74fd38d6212547e9501b9c7a14045138a23146246248a58a2922fe46442fa8413143a28342bd90c88d231a448d84ea1a266406c7504fef86ea435a348c401005638f404f85012376125424b845f09122d445b885170e52039c072855321c6469413182c904b61a442c8900f0e362cfc334918e8d2304d40a6869121363fba8d2c37b234a46f631391bd07e21c6c21591bf854a19a28dec03306f61fa41f88745085546ee3588e3d0a0246ec12d858f0e361c7c2bf857b0a2e039c2a98ea10cd22d445b88b3f231f463c5b451bba20a46ea87bc74d0b2a22c409a90f6a3771004358852f0b1e1c8c8dcc3f703d6165a8d8d13b144d469e8d385b7236146de20783f4a0db1c8c2bf858120da0fe28d8c1d31c7a17bc8d891b5091219ec58951b58d62422c015809f236a0b4c8d951b586a21ac484583ff0056027c17f82732367)) (q (ReplayFast.packedGroup 6 0x41f626485a2a0e30d8c8f350438c0640da06fc40102aa0e3c1e9840102aa0e4471f81c3071e232413a82810782037c817c57f0b213cfe13a82811d1a3c866f18ee389061652746c275050200e2723c7450546189425786649b4710ac198832d0cc533be20081c907ee098c1f9842120fa180472391da97cf0f6c2274b7b8e8e47d25b9c6b10a5d2d9e2c2862519192d56746868c96871dc43b74acd9da21572067c30b019d2b1e07f86f106222022532c72f22f9298656891bb22cd21461e685f08f970d742b887068edf1ac47ef476b8e6a1cec5a44691a442299a1eac54b0c0d0f2e1ea91cb0d2240bc200876f243a2d441e58ac913ce2cfc302923502ba2dc42fa8b668d23472c1ea8afb12f625dc200903316da41c45a887cb15920dd446486910af63db47ce905d162a46643398b688d230f548e58b6b16e21afc530833b167e1a442fa8733081e43ec3b547cb87aa472c57d8a61080240cc5b6833b16d62dc43c2c4130d7e45c21eac78507aa10048198b7b0cd642645b9478587aa10048198b7b0f0a3db4563478587aa1004532904315322bfc838903316f62dfc5aa826d16861ccc2fa9227159a1a442078769119620c48d843d587aa487420083d50e7e1dbc72f857b1f3a3b8c8e2905d0b22120c0a2921b237a470c0e1872504c648441f88177074e1d5a2f8c375236a303222cc3631b450f563c2840120660f545a2866b21322d021eac76f0f0a0f2c200903307aa184c5f384590e6615dc2fa85f110a21d9446387cb159e19ac84c8aca90a3426479745f18c261dbc3c283cb08020f545f3903308b217d43028a7d15361afc81792351382057484c864f19dd116630981d3151a296c59c8abf16ae09b439983630d7e17c491c8851111e231c34591fb070217e4408850308b21dfa5f3cb5b1e7e29aa1eac40107aa1e16821876f080222543c24abb83061692559c33b21f523262008033238122563a092028f0b40cc3098ab30f0a290c5358a5b14ae299c52386bf0aee3fb43e588c68f0b184c910833b112a48c435f8f2104da1bd47f68be715751bd630988c5119221f4400888d0f0a41ec178868b24321bd2790ca7d1e422a22918c6131e7f2b4c5a48f3f153d22565468abf246e2252559cb0515e62bc45408b0115661ccc2bb85f524613b362fa8cd11d9a323a91bcabf08262d6a910cacf16ae2a6c5a28f3f84da0d8c2bb873b1e7e45328ddc73b06c63cfa469c0b503ed1dbe20081c9243e428483e85f30c02180c46991bb0ede48da8feca7d153e47ec54d51bba0fa17cc46981c90c02180c3fd90a123fa486c8dd51fd8802160c0e4873f212242840e484010a1a48848de4f2f9e5e47f45c1521d8ede487291cc3630f9648be2ba910c8f970d8c39d87ca87ab0dbc1ea922ea4630d8c91852379c8e03a420f83f510860f742235235a09e05ec019923386fa44ca918d09d23f542661ee9098a05f40bc38d8e5ca45f05541c7521b8e7e10042bd8f9d1dc6054c90d9090a45b0f843ab522b88e218d290cc0a108e2140490c5229838e026c1b781550fd21652913cc8f1cb645328f3c26d23cd4896241858ea4471d6c3a851bb880207c48dd80e30426393a8fcc08d05813a861368ea105dd41c60e48401243e1cfc850907d0b06180c2f985eb11a614348488375237a02d48fc922120e207ca848d091226548860a480b503e9487e2be908b839210042f58ff70a12422c306521d87ba3caa90dc4832379410e200836f02aa410a90cc55b0a511f1e40987c6a42f122438740e18ace0382180c073060148560e48fa6a4273e8c22652118b7216ec2aa860aa41f03543064def9bde1d32906c5590c0d482e096817aa413103c1648baa88df1614256846ea40f161439251cf911e231c82440df88020dbc8ea8039239e037c2158baaa40b016c0fa5203879e1d5a900c3d10ead40de1fb903707e547fe19c8335019547f635e8b78a3f71afc39a8764a3f310ac72751f7853a19928fac3cd1d0944b6259912ca3e70d8c1cf51ed8e8a47b28f8c6af227147be3578642a3db12cc33251eb80aa0b028f4c2850c85479e78e8380a3cb0d8c397839ca117035c84551e38a96142429351e18aa21832851c099013e033406d90a2a3bf026c01291c8a3bb46f41f851db8052099416c80e8a3b308e40f8904f0361473e8e791c2a3af12e433151d5813600bc8994adf8e521cbc3958adea39712548e551d3923a246c8e151cba06a472a8e8c6650cbe0a8437250398b1e1d6c81c51cf81be0b7a8e6c9c10b8a2a228e5c5970b1e1ad4200871f0e4615fc8028e3f03d643828e4c3f307ea02748de51c7813602741fa51c5819a035c123909ea38710048de80392383071c89951bfa37e17142e38b10a37f27342e089d2a37b0dec1be8038a37707c40fa8103048d4386870852ca36f041c2b951b194ca2bfc8d7c33b0861469e18f82dea31f1cb43978abaa3130fc463e8724a2bf1afc88f515d85561d4a844c3e11c21412630b86c720924222739c5750e2a39ca8a0d0fb0ecd44ee20e8375077a30341e4817897cf17d45f350e38cca1984864c5570971422e07182211c9d41b635a8fb4a04f3fb420990fa9fa70b248db4e739ce616527e4c57b1fb51a463a0837508020fc41f9825b0386071c34842ed8802200c4168431086a103c11183f103ee0b2405082ec9e67) (ReplayFast.packedGroup 6 0x1ca42bb85f519a216943b4911f0d0e103c45283f1072a096c31a8ac8874b279c2e28b3e870b2c5490b89e685db222c43f41a7a0ba1cbc8de848321ed037e1e580df0e460dec1be81a716fa261c4c1867b0b22163c3468b18834f037c1be837b06c21c8c1c281a70b22163c09a814d02a611c41768851120224144de80390b8e11fc52842ed81be1c8c0d3859102a605342c7838506de0dec4e091d30b8e11fc54141a788b20e1406f83750e46472c0d382ed074a19dc8cd8a66874b09b473f85f685db184c61082ed148e296c5358a4d14ca104c2ea91910d910bb630982ed20861a420d3c459070a037c1ba83610e4610040e48ff70bd617cc28081a710c204d41d24459870a184c06f837506de0d8453e8a9f0e5e116454686670e9a22c445788a51bd6174c8cd91fc8ccf29f43978a810e9a104c45888af114a37ac2e98e8288b3037c1b7838506ea29f43978a9f0e4610040e48ff70bd617cc2808806870b0f2c06f836f153a1c8c53483610c2609b488688c706ea2b444c6899106fa0dec5c287350cce2d6482e80390906165409a8385102211643bf8b030ba6323a333c3cb01be0dd4568872306c2184c1b78a9d14d22e1439a826d221a223c4c68991080207247fb908b0bd617cc28081a7219e452435d866690c3291c535872f100d2146136913520f5201e3a688b1115e22346f58fd11fa63a0a346c15308fe00e2333c37d06f61c8438e815300720f6e25a865e874b09b41c2881711023afc83d41a78b2a147c0fa40df81be069c1e58b7d2396466c33340df834e0f6c6c283db074a184c06f885105db15ec821867b05d90f6e1d28613034e222c06f88c907b6411c8a282c904b6070c89d87270e8a1a3452b8a5b14d6298c2fa86c716aa1d92346c1a7074a037c44583db208e096c4649145038644ec3a2871b059209b4309919b1e5e1a34389888e87b7184c200880714ae296c523857714ca17144de814d07b64762403d18f0c26459c2fbc67723362b3a1d2c3cb14d2069c44580df074a2e146c28ad10e6a11661368b590c260d8c22c90fb0ba6466c8fd8b80874b037c1e58a6904da069c4458b59168e15dc1d28ad10e7611621d2c3cb034e2324823914504b6070c89d874523362ddc3358b80834f037c1bf83cb2396069c5be83a50af6201c3948b7e874b037c0d383cb16fa21fc1bf91cb0c0a199c437867b07522c620d3c3a5034e21441d2861301be17dc39481a722ce19b433d82ed0af610048ea8f6d20ba44848b88b1690a319ec7b68a508bef069c1d2867b1eda2c7a176cf6d156d069e1d280df0c2621fc4288729034e295c52d85f510f6291c1768de910c21d32176c401116222bc4468deb20923a0c531840f0e8a0a8c77b891a834f0e9430980df10a21ca443f860506fe459c0d38691132619dc33d82ed16223e845a242ed81be19ec3368677239630841bf82ed0b8a2aec7d085f6957746fc58b814d0e8a0a8c2c88a618e3e21f62bf90e28bef27b490b8b1a85db17d42bb826d0e52184c3a68f23116222bc459813510fa22946f5885f05da41ec1b283670bee3a0c2d183350672013420b806b1d39264e33b867b16023e8457546918c0a184c1bf86770cf61a447d08ab6834f18141bf867716ae19ec0d383a9162521ee2bb8a650b8a21862e089bd242e2942428c3a510fe037c1bf86050cee19ec5c18fa1163d0e9606f83cb14d209b44c688c9080247541d2857b0e26223c463905d170a41245bb87c38e861c9437ac6250f850e961e5887f16b2037c534826d1606184c1bf8401168e15dc5308b850c0a45ec39986f51702069c1d283a9163a170c4f7814d0b22165c38d847120f621ec6f58769081e21421d4c6b109123c4a1d2c3cb10fe2d6406f8b470aee184c53086051606037c1e58a6904da2e148bd8b470e6615dc20083a9074a485c1e68b1d0be2103c3b488c5118e21f4430907d20f50e961e5917b168e27bc48d83a51b5d246e464840107e20fcc12d81c321b50ea638d87450e26473c5bb43a58e6615dc20783a507521da46af88c7102220a44308387157610ca37ac6bf06761bd43b247e98c4e47da31ac7451abd037e464840123aa037c54c840102aa0e444c18f3e81bf1fa406f86350cee466c54d488b99de487a3f4c0df123618d4464840123aa222c4c9857b201e163c0a987e91c7d222e06f888b10fe2a0431a88c9080247543948a8d08021d3445888af111a37ac8248a9722e629f464785f515123db48ce517392360a8c3a28d5f151215ec82e912b237200e26afc85f1bd615dc2fa85a50ed2056c6af487f880215f40e4921f21221d1c43f500b886215ac8b94e3f8cda2a5a4c9ca89239a170490b8a8291172a7c464840123aa05541c889931e7d18d61e58a9d07962e142008155072238fc0e48b5904ce2df4309898d23aa222c5a3917b0e66165c2c8847100c218d46f1887b04aa37ac80583f0911710040aa839104ce184c4c6857b0b2a11c4030863510f637ac445904916ee1d0c91447e98e861fa28ccc85d0fc516be39485aea2fb0f1c8bac77122e9116630984589f4315ac35881a71f4145c682b91b92385459e13684590aea410e13683630702205c4408ebf0c6921fe2008c250392410a389c87f1c960e1c1c081350e2648ac2ca4cef880247540e48e3f22660fdc12d8ceea1f72314463922f1149)))) (q (q (q (ReplayFast.packedGroup 6 0xf403c4c99825a05fa4e5c59f13952ebe64c8189175d49ee31b925a86830c2c1a0527987f6112293bc83d0f4549d60848211048d49ce07e822a9f4304a47d04e3980a238e2938c109048d43ae2a7846508991fce32490eb0fe6222433f526f960a28c411289f0a4db13342ae5181a3021b3a935c6af202948ae354922aa4d3019c03483a08ef31efc3bc85791e5d499e090817aa4cb08740be526387f6179c2f5855108be21fc8e45261878e0ed41dc82c508460d647ca433f81ee0cfc03d525f865e094a5f3c239080e2f9a92ec5330abd496e030828ca4b31b5c33052578e7e1d5a92ac71d0e421d4c3ad863ca4a70ff41c852518ebe18f2927c625096a199284ec15520951da684e87689f6b28447da8e13145d3ed69278a291f6a1ac43388a2ca49f3ed43588a111f6a28b484c924f0d6a289a927c677145d4936151874523b7188c3304235846a1094222503f880649327daca111f6a28a481f8a2d0ee20d6c7098a2f0cea493a81fcfb5145219c481f8a2e9f6b42645179103145a19f433b8a191f6a289a225c3fb07ea112c10791daa49f32dc50c4e79879208e422243bf877e39e2926c3bf1f313a2607f85371d11492e0308ca2a4931acc881524780de47240948038a48b1cd46af52438bb233da728c7351ca2399a727c40107ea02747ef86ab0d72393a920cf010a9216d291fc2db059e037a754c20f013604447544eef81fe3bba00cc849003148f60f581d09dd70194775523b8eb21db42b952398416167479750ed8a8243b291ac53b08ae128a918c4ed1f6148be1008d569adf1a646b74dc78d5a18746e3522b8c3a1a7a666c189199911de41c8476a453188c7ec521da43a0ef2910c1c9243f10041f9521d881e16ba888c71b1ce92526244859480e71dc47ba401b80e601b400d911112914186830807aa4371acc3b883550e093f5e1ff8fd6a4333f6416b91a89fb31ab47ec4d5b8a6a356a8fac18323e9372e2f98dcaa14b1a9c852520781723eea2fbc4030bed0a2e35c828aa4071adc6eb51fd8eda32da802c6b520091fd611087f488b70ffc22d4d1d81e23472866c6ab2199338e0778ce284f31adc13c438f87fa0e3a385c1210e1547de0c38ee8a27b019c89e51f583fa3cba7dec4dd008601e2002c1891ab613447158899002a00147de508d812642328f4c0531cd1479e028808ca083102482051df881237ca8edc1111d953a0609d8e80a3b30c948414edd9dba1c0a8ebc0e301ca1b928cec6af233a103405c827f1fe1475604c809f0a59474e04d809f0bd5445e67e9116a26f05cc89b51cf82e6472e2dd8e3f0b71470e3ae870ca38305cc1dc437395520dca0b4c169077146ee1a586d90e0d46d638e9210a3630d2c36a8706a33b1abc06f861d104545ee200809b013a035c06c8f7b23bd45ce3a282a321c53a9e30f8ea68f3f03c43cf51718d5e126e24d91e8a2cf0ecc154863d0e421c641db51498536099289dc6590e4944d63a28664a24b329c0a691c484f3188413c863ca243049c0fa510d81a63ac287dd17b16b143de01c81c72391299e1ba8a66a1b71d1c90350d5a09e06ca867c213206d4296368869e9e1f1d0c7874d9d813602741fb4d9b8eba07da6c3cd871b361d8c6ce4ca3813e328a845c60b0e2241f611083f2a0931d74382504395523ff280cc54b0c19404633187131c453ff62c190d49fa71c4c8eb4fd1863e0c9434f4fa1842e05e27bcc0610c75339e0248ce6871f0dbc1c74f3f842e04a40bb4ca388be00e25dacf131972328c5da4f2f8232058a789cbe3178a063c6654be3830606145f14dcb8a7a372a762c3b9076a3a7610e81788f071e0c1c04e858e3e17aa0d3c0d1034d3a0e8f085ea9c8b0cc43744e3f8aaa12ea703c1c103e208440994def8e6a40426c7c5a1211936162868526917f22fc1d94d799b1e36bc3b18db09abf45347039010838b07142f34cef8e5242947354cd18e8a2aa43924c2187722d5609687249577133c89243738e8e3c3a1b8c37106e600e2554c37706f200e2553c7291bdd0b2e39482ca94eb36b43b18d8c94e71d1c2c383790e490a5e6f18039028a16420dec2970c16181410f81bc94cf1d1c7424a57817214aa4dec7230769264e6c78d79085e345a4c6c9dd130f17d44e947a580d61e924c1c175203125de41088c6923704940938724920b0354072824692030de41da4237842a1832119c2370465232605681f2911f1ab416b840d0172222e13f830490ff107c7bc487b8aaa13f2437c72f22cd1c4e3a1866085d709b4389880305d521b62dd8f8d0b692186394872f15c9201e3368677154d1e0637887808e2f034c068842a8d9329cc1368aa88d23117425e468d8c261a2a343c2c520fe0afa333c66f172d18d63998d5e88b317d422c45f787a6113a1c6ce8d0719174e20984308b4b03d403d44598aee39121e5ca7504da2aaa1cac26d0e6a454491383631036174c38b438588263b147f641a781aa183a06fd1cb0796037c5b781a705db0bb459f8e5f1eda426a176c5c10b8a0e120d3c0df239625dc4bd83cb16de0bb4391836106de0dd454a81a715910bb606f91cb07962dbc4bb897b11920bb42bd8f6d20ba2c5433a87c316d10bb68e580df07962dbc5b8872905da2d442008b3f0e9a17d439488b1115e37ac1ca8ffd0ed10e566f58b6b111a41245b4885f10da) (ReplayFast.packedGroup 6 0x42f42c792bf09e631ca128c25107be0f8400e80cd222202321efc09f01321d643ad852b23aa13cc851425181b2035c06d80cd013e026400e809d01361d5c3a883e105661d6c0468caf0ff61a842f492b6849f093c06c80d7013a026c8c282e3208e0dd47bd8d9d1c6a1d7400e802f051a093c06b80cd0132026c44f88f51eca2f2c5d181d7048a2f62127c251049e036406b84a90bae192c4cc89a9126226ac1ef85b5134a184c25287230bda229c21545ed85c624843fb82fd121225048e9839512d116d604f809d0b690f7e06c80db01ae027404d83de8baf036406d80d7013a026c2eb83df8dd20eac39083de8baf036401782a7013e2fdc04e83a717fa191c4d285b58d561a82254c71d094b036406b809d01360f7e19383f88757036c06c809f013a1a921d3cbf10d122ff2128c0d901ae027404d896b04a21c743a2832684a325ac06c80d7013a026c2da85d704a2197c39083de84a316d42eb84a5074e09440ad896b049e036c06c80d7013e007404e802f1ee2333435684a90e460eac2df85ed1b4512a606c80d7013a12a22ebc0db01b23ee22dac4a5074e09440ad896b049e036406b809d013616d438f87210b7e0c9c8b0809f013625c44ae85a1187a175c5eb45b5894a0e9c128815b12d6093c06b801d005e19942da8723075616fc6d190af0bdb0b8c84c8f65051a25742d08bee8b6b0274332896b01b2035c254c09b07bd12964b580d901ae027c04e809b0bd61c6c38f87230cca0f7e151832684a3094485583a7874e036c06b860f0e863f121d3c96b01b6035c1d390a10c150ebe0eb822a874f036c06b809f005a026c0bf860f075e3a1489a425192d6027c04e809b04a22f3c6028bbd180e17641ef4251930225ac06c80d7005a027404d82510b6a027c1d38c1687bf036406b809f005a027404d84a51b460c9c0bb817f07be1c8c2f68970894b036c06c809f01361d141d383af0cc644d4657871f0bda39bc4b84251849e25ac32284a50ba225ac322824f01b2035c016809d013612a44238e8f04a216d6193817f0e461c742da44a988ae14ec32280d7005a12a42cc817f074e42e460e425187260ebc1288bcd0bb22fea252c4570a76035c0168503109e3acc3f684a9094a1664269817f07260ebc1288bf893031914127809f01362edc5e38bc30bb2150422b8503109e3acc254859b178925ae4c0896a909321247af49818e7a027404d83f50eba1d424b5c09d013646144b589b7049e24d439a809f0132023c04e809b05fa25142098ba718462f4c600853b130224941f183630302268413387831e9e489c6af80ef0616363a4d0c98117d21fdc7b24981813625f24b5c9b712d61d14468496b926a238c17e894491c7104c60848d18546199439083b48fef027404d83ff07e90bf604e809b07f60fd2171c09d01360ff4810424f91c6264404d8bd5013a300c04f8c3101b6036406b873d049e1d4c3ad876d1ede3dc43fd8c39186e17a44b5424f8e7a0274601809921320f841ec824f055e0aac4c08c0b05fa2fac17188d0849f191404d809d180600740178bf50cca453c39087eb0fee093c5f58e350519093e04e8c030132093c5d4498181ae00b41e783e102ee2f0406692c691c7035c066802d1302268496183dd07c20f3c0bb8bc111c64b1e963824717b94b1e0c58c3493432684337866b12a626cc962c09f013215ac358852aa587026c5ea809d1806027c61880db01b2035c96187530eb61db47b887fb0bd230e43508c3712d71a244b552c381b6036401790bd0e821ba415392c1987219245fa52bf81b603643728f270dd14af635990289cab4af43b9860d0e82395295ec73f0ee5468e05883ff0d720c1418382d30226468c01c52bb87fe0bd419183f7043203a295cca110bde2bca95bce75091215fc87052b587fe4acc16991dca56700e40e791c8a563120c2868fba8707027404f8f6086cf102413d82fe82730d9c09c8382a55f142c29352ad8aa63cf283fc10920fd201e4038aa10ce22a8a955c83f10c901f603e8ef99df248d2954c2d7208d3f1e0798fc724694a9e1048f2e9f7b03e47de429f86960a7c16252a58db21c124c6c98d13e14a8e3a283bc901f083c407518987de177c8c442fb85f60e0a2eec46b0bba145a950c2d31c690a2635b828922714a7e13f86b70c794a76084824086e70dcc01c51d98ab24762636c51118d94a6e15f82c101160f8a83ec21b20f90d961b2838286270c5c189830b1a81032e03280f70616032a014c037005e00a4010840123b93c1e2be8375039e3c1a94cc57b0e8e05bc2dd4f8f8af6403c2c7805f1f1d3fe62bd8ff8a52f403c94ac05f0b1d4a4e2ac8ccca14b188c8524eef8a723bba948c6b50c854a3e09181270bcd3e661e08f98a51b1b447e051078b1e26f638d89bca1f31d0c3f4924f00714306076807a9ebf07fc07e87ae9ba3152425f4d61878e0a8c15f4d59a1f2430265cccb91ab2191c6b04cb98c9619246e84caf8dca3d7c3734c4d989a32bc0eb8cb89ecb2684486826d124908c607781dd0f9e3d941184397808e0ba41cb8d1c99af010403c4ccd86621b925f6d107032a062466b4bbb977606546664bbb97da062c5dd528b80660562944c11d02c54a1e48d8158986f30dc2ec8c30a50b1f8c42e855ca50717440e85281861e3a6293fc4ed0f753e3e0908f8ea4fb)) (q (ReplayFast.packedGroup 6 0x253e10f8178929b01044a2429380260a4a4a2c0f900f5250607f8f04926b192c14a45dd8aa21772498c931185e13446e44931898a132c61f43678d660d441b3492584a60b1a490cd1717b6063466349159bca2b62486c18d0326065464d48e587fe23920bac17521a5242629a84cd0ac523de076905e8d1349743448855109a1412254c4a90609059e0b381328abf3b442af48f5839a25f2478c73d11d71b448ed47a98f5244f4474c0150945239671a821907e1238e53e8a4704da2b2246ac60b215603a2321c10d23cd185e1128384886f136c6e94025908e0092128c57b19190096012843704a219ec04f83a91295094621b88d50c860d44128840d0c2d190e21b809d11c64294962864291c723542f780df11e106be0db8fb3035d236615182c491ab42ac4b24643804a190c4a686751331233e04f809d1eb9222e04f809d01360fe439185ea908f1ad424a91d48dd3099c89c44379316009433b867d0ce225ec21b8f33129d10de35a84368dc7101c7ba46a5a15e02741fa80df0e4242941d544a9803a00bc254465f881605546534643804a19ec336894e8c2f17bc478460f9ab2323a2ebc099013a3bb2012c025132112a61a8828c804b009406d8031005a007401784a91d3e3db422644a9895200942eb909901b600c425c8e5f1c3a17b63ae91c48baf1cf491680db0062009425484b90e7a035c01690ab0af61d5c9088f8f02ee0f1470844a9813242ac796875b1ede4ada1fac3fb1b390c9e35c8fdc804b0b8c01241858e3a1c8432f4025804a06144c8425181320274678424f9ee21a820c2c3270952093c1fa83e10bda175c06b80d9019a08fc215801d005a056406b8177013609443078617030a063c660461791ca104c46a460f8136330c84b8185119d094604f8099011e026c1288c47195a32a46558ca501da00f418a81ff09ae14ec77545ed81ae00b412783f507c205dc254832700ea175c46c891501ae0334016801d0136056411f88eb02762ebc65243f5864e0fd2127c3cf049d12a6254832707c20fd606c80d7013a026c127842b07f20fd438e875d0ea512a625485d78bae100484f45d7864e035c066824689530c9c06b80cd047e12a2193c0d901ae027404d8e71114e0bf438e832689530074016815901ae12a42eb889502ed175e03a85ed03263c4a254c01d005a056406c80d70bda175c30788f711d622540bb88e90856104c254460f81ae0264016809b189a06340ca8c4519660f3c0bb45ed81b2035c04c809b119e239444a8e1311aa10ac46c841319e5175e06b802d1ce20f740bb8c9e84a302746248cb104a23272254c099189632d465082518312233a127c7410ea61d741d34025804a093c128889f22c21d6c8518437891647521d3c3751b39094612783a70bda243425489450c1e10dc4d4824f070626b41d3802501b6027404d918506ea39141fb89b70ebe1b1c2eb8251067626ca307c4a9128a093c1d385ed121a10dc4d48383135a036c06c8099013a183c37189b30d7a0cec6b38c7f181e0b9c1568d2c8c1f093c1d38383086e009435785d781b6027404d918506ea391482483f68953009404d9144874f009404d91450bae093c01284a9086e26a41c189ad01b6027c04e809b05520adc8c28e45136e32e436383a70c9630e22ebc24f004a10dc2eb86af092a190a2ebc4a913520364066835f13661adc13f86730c86122c4a944a981b2033404c809d113e45843ad875d11160d7a21bc0251efe093a012c24f0706036c06c8025086e12a415b82b123e2175a254c61b253e183c06c80cd06be12a48f882a90dd1183e30d838301b6036406b809d01360bf4193871d06b647422ebc6e50cc512a606c80cd06be47c415a86a5126a251447189b6886f093c06680d90c2e009421b835f0d5e027404d84a90c1e0fe43b6871d0e4245ba254c0d911ea10de12780250952027404d82fd086e175c1fb4617849e027404d86168953027404d84a90c2f4a7c3908e3489530adc06c80cd09520d7c357863d0e42036406b809d013610ac1fc44a9813a026c17e843707ee1c848024025849e0e0c06d80d901ae027404d8025081e211c48483271c8a1c8c1b0871d24d6229c4d98935135a26dc4d48e1f0e72185c8c888c5114a1754254490981b223d606b842a8baf175c38e88a71351211e012824f0706036c06c80d7013a026c30d842b064e1c748e886af22051ba606c80d7013a026c2528326804b0094307c09d01360fe41fa87230c1d0096127802505fa1ba435285d712811ba612780250706036c06c86a50dd2175c423876d0d5e1c122ebc0d9049e0e0c06d86e9005e0a9c2eb92c0908f036406d86e9134e26ac49889a50d7e104c61446a58706036c06c8f450dca1abc3b686a48baf192c2eb46a58c361cf4332915d22710f7e35a9138804b009404e809b07f20fd438e87210ebe1d743a982b90c79009606c802500620074017809b07be0a9c15691390ebe47221efc383126a1a941ef89a88d4b027404d86a507f20fd439092508d4b0e0c4d68617013a026c1338283124a453440891770aea0fd4307c40123a642a22f6c099013a42c2128cd410c963602127c251049d16d61ff830284a309444c844a9a3a625c2252c71d16590f7e331809d01360fe45d2918a84a309443b68c0904a21db43ac801d019a02341288e6d0e36) (ReplayFast.packedGroup 6 0x4306386852b020a10e285ec2d72455412e1e0904aa1731c8c2bf85811d1a300266ec59b0b3a3372858c71d0e42198221cc52b0872149a857c0b90d724382854c2d50c564522334ccc10cd1427e2c08158a12f3f6c38f90049abf357c21950778bde2a4a7fcc57b0b1e4a6483b8ff8a117289c2f78b50a10b28a42f78b52a10317bc589507788ba38fa82fcaa9007218ac86b50598bde26e25d6c18b175941460b981329fcf09cc13e80389fc310cc415882d102622cc7f3431586320c5469e4999825626622bbc5770bea168a1d7c141029e00e20fdc1fb075d3c167f08f04934f15044d3401181fa0042484c0fd1211032e04a80caa09303dc7565021842a091a3cfc2050f3d3ffe29d910e929b13a44a649ad822626b2245c6b9091526ce29a89b287b71d0c1ed428788120a1a591c113164538e60d08e3884b3096493d4ff781da49f27f8c03d21813f960d292749f8b1d0c9274d6f8aa635ba7dcc18724713ede2cd90ec846b0f2411a4f6580623d92734c6b11cd132860f38ca09f0f1aa47c34fb58d4e4a327d9c57b252d01b603691e89f2f04648fb4f8f8aa2422a7bfc40121ed30861bc8c20837b15640de4ac78a722b1a7b5c0f120a11166399845880ff065403f4871803e21c25f1c18717c53d9600e917a9ebb0ddc8dc4e698eda455a098c5e302611eee71187bb0a55370e1fd91c8924b24941624d5d80ba39a21d7c0ef075d301e1019288852706b432141618f7e1fb4149816080df01bc04e82550242017401c8329043a3f541f48f37180e05e2685c5e11c4130ce19586991fa930ae0c58d5c901703c440580a2964b1c6c59244dd9a16137461584e109b230ca615cdc309ce30aa26ec4dd1b893d4e0a981450de93d167db8ec29e5700ac1ab4f21879e3842789c6b31bed3c166fc80de9dc739d438d8e6c9db312543874ecb892a480a763c82107393a7e2bd85be889f486c2278c389d2b13fc7a484fc9d2715f46014e8f881a4af264ccc991ed21642742c2d307ed374e2ac86e48917122c6eb4d678afe2e764c08ee289bb13746e94b979ace37841f84b95972a2e5c3638b9c972b1afc3608b94973f2e6c5d086bd173d26b62a689ac9cdf22fc0bb41c58c060712731c3ff060d113e2a6840522ea113c0888bcc9cb71a8c34e832b0dcd38d630d8c8c9c3f043c1234e1d8b7604844364dfd8e7e48b26c7c28f1c81360616e826483133414667818917e5359e19682a6949f17bc5274d5f9cc60e725dbc6a9176d3566024847524ee02926a0cbe90e3e401a696c50106ad33ce5ea866097ff39741f08bfe99e310040fb4ccd9b9e3d72002c5350009331e0fe822a998706448344cc19f4612e265cc5410b36128c95585c8996b06449398e9320d132ce29e907699631ea429a9108995f07cc02b81f0995b017402c81f49957033406b82449953049c7ff4a67879a299a561cac31c8a0fc2653c76d1e55329609181d09943048c10781d08f8f04ec0cb87c71cb1299e1518a66919b43ec5c247f98ff22334333867b0cea2e1a333c8cd0cce2e3a64fc6ab2239199e31788cd0ccd32763158be898131db46044c9b9fd218fa63fc6ad05ae31361ff830498971acc13e8ff0989315ec2bf9172988f453472d8fec988b05ac1ba8f52987b1b449144c398ee21acc1aa870c8da71b543694c37892e165261ac6ab0ad614ba618c4b318470a8c33143db8c4a0f6a0d9c05d00a606ca60bc40904f63e624c0c03500460562498c09f0aa24202223c75b0ebe111a038c071182d1126498894880e311240f3807113022482224c981024601c40e8820f124101c660b8123085a01c40e8820f06ea0fec2228449076e1d6c3b8874522ce308c2f78fb480e3305c0a98c170766048c03889310536328c2c74981876630c40f3898098630ecc4c08c29841e4a72611c9df13ca19ac4f04c1792621642607c4890a5d302e24490e092631c6c39183b689bb24c426e8c34980f18a486d4bed82263832490cbed124130161b18e8098070dd45fb4c0188163f925fbc40117ed2ff607d880897f70e7c2ce8e6697f339ac20988b9154e20c435d915508612fde7fb921520fa47825fac6ad05ae1a8a5f8d0cd09062fbe01c862b05ba2fa25f5c157232e2f0a5f4c5111f150a1e143815707212f6e790803897af1aac35c80de820f149c29681070175295e35c8a5697ab1c8438c83b497a71adc13f9138979f14dc106884a979b0cc48424bcb80da0a5a599c12324792c8e19286fd06bd1ff607e8f96877f100c1df47f98ff22c8c3fe8b32978f193c37385530d452f1604c8401016a43da5d4c50b17512f0e1b7925297831e5c42e8f04977b117425c4ad990ae15724a2c04309ba25123d4c4d112890c061928300802314d40fe818b099a167c56c80110f512b660c584cd03fa167c56c4bb78c3a19025d7c6ad060d2d560898b54935726ac0b1465d8caa19743924ba98d563f02329c65322752e9e877825b07f125ae100896a974714d49364b55864a3b2a596c0f5032a01e256cd13d094526de22e90e6936713147b549ad8dfa15ca4d5ce951d5926a631186990cc1269e2d084a6934b03e477549a18aae11324ccc21d02fd262e29984550a092606158844492f71bc4763497182562d524b5c5371db11f0600a801702c61f0414a4969812a0c5475b495d9f4637f24a9c46320b1))) (q (q (ReplayFast.packedGroup 6 0x33ca0b4c37902d10bb620782a586ea0a9490f414ba5762db494e867116d24af45b6867116d2052c8a18afa82972cfc95d8b6d02962dc2152cfa10779052e176867116d2256c457874505464b04207837519d218d45a84143854a44d2013c7450296102c1b680252096009c1e08f990546050c1da83b91f8a3a7295ec02525794b362078ce8a59710940bc52b3891215f47ae859520ba4a7e0a280389917465c7a343c985461d1420382390792022c46c82c3069a0d2438f86271e8e322c0a481f686930f2404588d906920a8c94f92b2a5931d2c963cf6d0ff14b166ae8594a587056c951490185460ecc3a283b5120223440128e4709662aa40bc808501c6034446c82c31fce0d7a95ed2bd23d94b0673588b910622a9c95fc6ef08614af67a9900ea5773e8c94e5143883a0f1c8a1503f9eda3e827d1d03f144d21c67148281182e0ff41ba80250e8a0a8c1dc8871071a1bd47d19134a07f17bc73e8b50877f0db41df903f256b04841dc52b38e8a198489a84b10dc94aae6108ec4a3db0a8c8f6529f804a1d1415188d90cc20d241ac86db253e1094074529f804a0b141d9835902d603a294ecb15253319f45b6503f9d1a40fa90cc3ff24314a5e58a8677163532366548c8ca51b16143e14a4f9bc648924feca4f13f940563689014a5132c4c2fa8b10a4fb103478f527b82ba17d47284fc18a22441232fc65f02aa49ea3eac6db0dba03a22a7c6db0faa153c7e04ba786ea087c10d8ba707791f1e11287c6a4f742e42c8486f8c2621ba93bc57b0f8549d66f18590a4db089439b4133826630dc01c4ab5941617bc55a4e0b868a0d3c0744d0381a60cbc8fc4cc581a6382a5ecc21102f92eee5dd8bd91a0606346624bd997762f62931d0952429494e14e90f0857b097415e5215881a4852872c2c3057e0154085808c98931c7c62446698e3e1c8c3344eff86b23bfa00dc01b21c9314e00d8c5298bb006c62e515d803645722c5c01b0b150dce00d8372a2df006c8b7511d8036447282fc01b20bd357600d8d5ca173006c85c4fe780363f9a1d7c01b075d370e00d8dc2a213006c8844f5380363d4a227c01b089d3bf600d8efc999b006c6664c9b8036326a498c01b126132a600d8ca88deb006c37a47c380361f0a369c01b0da52f1600d8bc49d57006c75549538036254a925c01b24952d5600d8b54979b006c5e64bdb80362f6a928c01b2575493e00d92b499a3006c668524180364aca7f4c01b1fd1468e00d91a29e37006c78d4eff80363bfa8d9c01b236543e600d90f8a3bb006c8ee523d8036498a754c01b1d5148e600d9240a3b3006c8ec444b8036112a7bfc01b1efd08ce00d82329947006c65150438036410a43fc01b10fd0a5e00d829686e3006c1b84aa980362aa2070c01b01c13a3600d8e8ca37b006c8de51c98036472266cc01b19b13c3600d8f0ca187006c86150d180364342421c01b1085420e00d9082a0cf006c8335079803641e2672c01b19c90d1e00d83469f97006c7e54f0180363c020a1c01b02853dce00d8f729eef006c7bb4f0380363c0a074c01b01d100e600d80389bc7006c6f143b79f420eda820c36f07ae4102822c01b0172411488c92071d5207d290ac6b901720c127fdc0b903e9126600d861d0a223e2c16e8ffb0b1612647c34ffb8036144430e8f8b05ba401c90888d507ce126424292b297df125c5f748d58036401c0e68ffb0a221a9c721856f11aa1b4c16d86a0a423006c80381cf1ff6144435383ed199a1a847b9856f015702ac29551a985ae46a45fa4bf180362fc424b90cc97d32fa41f690069ec715643fd4be98d5614445f486a10c463d8a902cffb0e3e14445f483ed0bd12fbe00d9007039e2fba8fbcdcf0e4947a61be836f02b1373e00d8dcea3c308944e6438d80360e32056c0ad1dd9448635590d888d70b4c05c912108c211ac7dd5121803610047bf803907da44828edc20f03ce08fa8e8c01b013200e46f192249e6b07b479a8158a373006c3568eed05ae2fd4350872111ca2d528d5c12102f125c64b88178a3231dc481250638aea1642600c15520c63002674c40119d1462e29a84a29b7700f46b24d559aaa192c6dd4db786a24612670cdb719c1461620680b90d720c1a8bdc59f1a9945de2478f86a2eb327c38f8ffaa27b1a7c06f4cdf9b6e337a464c5c51cd508ee11d88c8a1b70b741fb503980be4812768c57d1bcd386e1f7872497032c7433c8b80844f089c76b80f7033923562b4856f11a931ee24790390ea11e2638d8788804f00d4013904b02863e62260c4c11d71317604d8e1a899344f454640ff8992321407f8c7a899303c40798d76886f132421b45438122025c62e44a78a86129a6dcc5330aba3b440534373a1b60dca6dbcdb90b4216746db4db99b72167c6df4eb580d6150c75a516f875e164a23cc04d08f1459e0e98c90a2bb1c942c5c58b0b1200e28abc213048945565fa85531fb126ae0c689aa9ddb0ffc16b8eeca29f073c2c581329c3338643894c53813a314a757c0931d5d452606880e50ae544f654f85f5151144ee8d58b70a23b18a431583aea21f0fec1f84ded9bca37b47f6497b8a7225ea5cdcb9b174219ac5c95109a37a40da881c47d1b0901de01f80f5031e01da87dc09506163ada87bc1130ae543b62cc8b9fa37e2c725cacb95173d3bce7ff8ef32469) (ReplayFast.packedGroup 6 0xc1a1dcc427085203a21dac48d016e43821bfc0811e190bee38f86250b220b2e0ab8f9884b311748644235837a16442c78483075d06f62bf8de3075e125c2cb41758c1a086c2f540838e3e19542df4081a52a1642013c08310e206bc1bf814b004e299c1518745004a15ec04087132162198c0ba84b70b620ef41108efd0e0e163c1c085230d6215bc12c90670b690206013808302960a8c35d82a5010217cc88f88c5102608d40de836105f508d636b857b05463f1401282cb1cee3d745548c8d0f86195c89b41758546198c25b87130e3e3f143a280250b7205d40b98efd0dea08d480981531aba38e416043818e0e37fc16042cb804a180c8cb90351dfa47aa040c3750af61b6436b82a31f8a1d1401286571da6260c87c80e91dfa020411a92c5058108d603091ea8107052c01382a3004a12cc6188235094a1b6404182cb01d202242b884fc8597180c0de408398621b648f6871f054608d425980251da6260c87c80e91dfa02142b882c100c213e2013c14b0106009a11ac6d70962198a0b4cf950369020e1518745004a0f1c1ad844f1ac22364029808302d20ed483f85f7051905a61e3835b11b2358402982a30e8a00940b4840b046a021c37a842324b203a2041c053078e0a8c3a28e4701160efc1da828c804f020c0138871035f2a0c33d8a9483372a1c33d8aa4804f020c01388711501009e041802710e22a22013c083033606bc013814b0e8a0a8c4758871138228144648225117220c4891843307523cac2078509174e1832013ce470e8a0a8c0128027239a27044649279079222bc35d8635154e4b34546419b810621c454f408383360a7c0cd8af107021ca40cd808306fe052c3a282a311d62bec4e38aff0b8a232445888af111a0b2c508813b1e464ae41368f2b075229342848fa919e50b2e72382a30e8a009493c83c90d7618d4165868d15e60ec62f98d2c87032c140cdc08303360e041d88b3f0cf62c421d8d1bf1cd622dc3c388af0e520dfc0a58745054623ac01283b10cf631241ba912b0c6a163c2c88b1300be336479581210be648721d8d1bf0546279c1d88a2702763a041128fe1032e0d8420792c28763312401285911ea644ac8b9438183360a968d08b708337052c0cd82a5143a17bc73e8b388337020c0cd814b0b8a0a944dc8e7d0bde2772152ce470e8a0a8c475802524f24acc36b85170751066e041814b033639ac45c8831054a103c8058aa6854b39ac45b87870e520a8c1528381143a274c09d8e81044a065c1b092c2870339ac45b8787115e217c3948e470986052c3a282a311d619143758ce907020ec41dc837525461c947d08ba487731ca442f82a30e8a308c858849d254618d40ad8fa10b52169c2f987150fe23a0451143b19cd622c4446814b004a27ac4dc85ef13ba0ea435884890ad614042ca852f1eba1a3402b86bb1fea49021c0c67f13ce289c444822502761e5c791819d044e3762152c2a30e8a0a920cdc0830336103c1c0926f1fc210cc41688b312b6276c09d8a208703052c3a282a311d62dc45a48b7f12b649e445886bb111a1a3428083a88337391c04182a3004a0e0403a808515524a8c0ad83b124de2d244ad88b70f0e066c4f843b1854600947238381010a2aa41d843818106052c3a282a311d60ee49378b4905461d14396895b1dae22c445783331026217c1608ce904ce0e0438a836125461c940ad8fa10b4e12745d28c228773391c151802507920ec65a48745004a1cb44ad88af10be33a43928f531291020e04181af053f2bec33d8aea835f052c20583cd0e8a0a8c4758e4701160a7c46c82c306a20d740d78ebd0d6239f460541b78afa322a041c14b08160f34151874502d200940db8c4906ea0ee47ae83b120ae45bc37a895301060b0a2a7c67b233d06de205840f079a0a8c045829f11b20b0c199835106ba099c21881af1056204c1c38135036d0ed60198377076a4b2c1dc44fb8a923302212c56b0e0d102e1e682a30e8a009477b88d1076642c42ab816b0db203a477e808711b106de8ab81b6835f1d141ba8401188a037c83c86a70a9d052e0a592c9035d052e0a586770cf62c6c27d81ae85db17bc57b426f8e1616420d7c14b0cee19b45ba814b0cee19ec58d814b0cee06bc46082ed168a450c396867713da19ec5808de9044a22dc45c8ed70f0e20c4219840f061e24041e08a9b02763c8c0ce826f04da0cfa1a4c375083a3eb48a241af8e8a00941518e47079a022c0b488d90586102c7f383491c120d7c0688113035e3fcc2c68d5c8693391c0128745079a0a8c0b4808b05863f9c74688d906921c845ea825924c210942588c2316aa13e21e4c723155212447f542ed99e2052c33b83c9145a052c33b82a30e8a49e435d82eca4f30a8c3a280250cc23f0e38f8dd39ea61642176c8c105da2a9a678c14b0cee2e0a460cb450b8a27b21e4c14b0cee28b43a282a3079a05a40128e4701160b0c7f388d908160f244608e09029a33c21e4c74505460f340b480251c8e022c1618e8d079113ee2598747004a0a8c72391ed18621fa431191371f8600e46e98085064a13ec03082c08aef17d43968deb10be447c3238576a09711f42934f99828e00e274ec41d24f133ce1ba83bd1f4243ba674c7450aea1c7c3919135077a12740ad85a688171d142054871878221c2205c323064a)) (q (ReplayFast.packedGroup 6 0x12241d48e7d0b51020e0a580830e961fe4141819a8297066c143814b08290bee20486b306ce09ec1a88de1060e0b0415f83d721d10a1e3588495201a47bc0a385a283370a1c0cd82cd252d066e0cd82871505066e17d819b050e10560418b150cda2c5a17dc41505f619b41438b1485f7009c0418287164e10545298ab910de2c82144c4950e290a1e04186750cfa052c33d82cd170d066e35984951bad052e20a80830295059e13f91848107020c17d816705120dbc14392970d661024012904106a20d9c13d830705a6431c8748de30dea0b0439286591e121c1a041c16705f6066c24d83db252e0d4444986b3081a009405c9185189609cc14b84830dae14bc37c808287b700941ed449b83360bec0b3802524924a5c1edc6b704f2126c14fcea7052d066e17d8bd305f6059c013874b252e2adc924829f162a153c0cd8b9f14320f6c2f7857d1625066e397874d033622c41b18e7f1c9218c409a90631149066e0b392970dd60bec1708a991232245c365819a8a9f0d44013874b004a1d0c2bd80831372389413e895b07c62e7447a43db87fe00942c785910102120c1d791bd05a60fc4472842b1b46039c25c43b1a2be0ec480042fb82ce0bec799929685f73ccc0b3874b004a0f6c2a78b150cba0dbc40a8b9f04a2189c17d465d82ce294458c886f1505153e0138ab687b7059c01380df23362adc1ed829f163e205476091e114310f6e397874d1162204c58a8a51054b454454141af80b6165a0b3cf3302ce19ec94e41a9835216420b3c2a517a60a940b3827b054a059c20486b3004a431c1b78bc3050e49dc0a8854f06a20d9c18382d321d2378c16086530cba1c1c291911682cf0a9401383db0a9e463c0b38267035e3c8c09a8273004a09f493a46d789064ac44ed8fba82cf0a9401388ef07b60ffc1a886b30e960bfc18382cf05a6260c4a986d702ce44bc24185271b0a276e302802a82cf00941d780b71bc646f401c81670ca603a404382c092a70d441ff86b305fe0b4c183870712a615fc7844953804a0ebc05b852300350f6e15288ef004a26e4139808313b6254c1ed84b51f8a13ac26982ab055a30524edc2a504fa09cc1ff83510d66009c3a583e311ea12d47e282ad225e270655d8c1909ae367a47ac57b0e860ffc01291bd0ca6195c34380d10e2e493c9238ec91d3d0f6e0128953096a3f1415582ad1b42135c60d40838e8626e413e827307fe0d44013874b004a0f6c3838fe7237a3c6c4a983e311ea1d0c012856f044e1a1c0b8907d010526e61ff83510d66009c3a5802505fe0c1c169895b13070f8c87482c692b715ec9128953875e403a477d249054b3ccc15241678396059a152c0df11de466c33d8815211e19ec0138ac9144e2bec87a8ec1054923be013867b23362b24477908f144e2a543978c0513cd23be01288ef0a9e1d0c2bd900f0b1e02040a0848319b123be013867b1592191454a872f0cf6406c09a900f054a39fc397901b0e9a22e441888af103a37ac47781df1d822bea4a7c7290ecd1b2e2098ded0d9616ba477c363143e28044778a1304d237b47608c8f0ba639042a280fb0bf622b2365c6cb1bca22e44188ded0a8a3b042e9820117f924067468bc291eb034c150868682b70d8c1369151188e489c92288110d7617cc0ad881d1b1e3862475c6f50cc112de36b84b70cc52346090894e9193087c30348b78c3e22da45fc0d506bd22de242906a80b3016402e81f690e3186c431845d21c51f5e2c384a085070a0c84b4027859a009a395c4951f0d1c5635a900d252205142d146558b0216d231dc58b0bc915de3a380250d522cac7c3857720aa0dd44a945b5850a09dc01c45a99c7a13d22d1cea7004a18ec38f8719258915de30e8a7289f300948618fe90c7505ae0b58429076512863a391ce882f28a411289e8882b1abc24a903a86cb478c30642278ade15a407441b986b646420cec0d501ca09120a5c67b1c29009e0a5802509f2009c33a8b71162a067432a89e70b6a2cfc2e28de9115e15dc7498b50833b13e45b880270cea2c542d48afb12f225d40128a270caa279c1128f6d167e17146f488b1115e22e43eb857710620dd45a88433081e067454a83c1182e0e3c47a8bab12fa04d40a381b9117e079412d80a117e106761128de9117220c42198417082a22dc3c388af10be22c440985c50e5604ec7408139033a089c79183650e2a01048308eeb094217e42d1472d9dfa0b0232ac4f9004e19d432a8b148b6b1d1c2da8fee8bef113c21c402789f2009c5b444f9804e19b45bc872d0bee19b401389e910e213e22dac57b08021dbc3ad900f1f3a02040a2847f1b9e0a5c6ae80df212642542da44f98cda009c2d4872d0bee052c01284f9152e0f04714838f213a09d451482cb0bde2d4c28683a889f32bf44f487290e9a22dc3c388b110023db427c8a290ede1d6c2b583a909124694057852f2232028453180df1886143c28582c9052e0ee401444f9844a04ec0ce856b0752122403a90eb09f1222623f829690e317147b68b408cab19540a5472d829617dc32ac56b0c6b12247f9462586a20b5c86245f7804e16fe336867b162d16d60f583048b53052c2d3c3fb083a45f22b8d13b16a107162c181c489631dc42238704889f034490744238afa1c92205c75f23850f260408038877f0b4c17f43bd80ae) (ReplayFast.packedGroup 6 0xdbc15082e31786051c0ab91110dea108c22788ea85430a8412d8ae687130e245a7d02303a12d360898c8c95cf0fc4215821987e208641fb4389871e0f641b8838918092b8623f82ca94c32c2456b8413172527ee0738c4322f1240614e82c08cd32e2c5c7451d95c205745a6438d969e0e344fd444fa3ae306a1c6c15d15cd07461c783d903a21fe2132c591201e1c6c53041d186e20e3c1ec83d704ca0ae43b983fd06de2f0c028808d01a240dc782812301a207443b0838d089e40d428e835684cb197c13242d985c60b2c480426586de0ff4171838f07b20dc43b9876107a6477c7988bc3218e055c93b86f50cd21634241851d05960a7413282d9058230b41af8c1b089e1792334c38f05c60f4c5e1815706de0ff4863927706e2322c14e858f206a1c6c60d80e523ae19a2658c0550119066e0ab819a8d2718ac3494c8d9fa20d7a645c157236517de80c85f6989706747c2452f8a5e312687f852c8d27373c349809d175531160e485890a2a17aa256c4ad0b79310e0739086987f19243238d529847034c06a86e68d27193c6e786970d2603646114c31864a0d7a5cdc7350ece3b1c4634437a35a10dc6e484cf1b8912ae23284ab1cb50a9e16382a70585153e2a78b9a985f0894581419b9bc6066a527c0831ef90e3e1c782e31c5209d41408a4f059522fe07388be985b038c068835e9837074481b4c058ee63cc25c6c5ef14bd2e2e5c986bf1719153e2a786710cee2e2a5c8cc051721302e3148c1a87571814605437387560dca611c6291756389c3734c1b8a1e3e2a60bc1ed0a59305674185e6981723346d74c058b5219ac2b845a98b522de25fec50f1ec1138e27184eb09be13946164bfba22e33f46ea4bf98c463c3c946803897e3188c1284ba7836243a2271cba709b6138c61f43918e4615fc1658390973f451420e8b359f420eca268c4d117e522ee59a8b9e914322ec4504b35a37e2cd25d9cd4d031a333a265cbb309952f564d28eeb01da32125e5cbcb0c92192c6d24bcb9a8e191c6a844d19a8e13446a54bc7978e1a7a5d5c69f0d42027c6e74ba79b9213a46174ba581de3a62173cd2b18d60b9c69e4ba38a9243da594d289163d22ee45d8b28973b03d41174b998aaa2ef259ac9ef0b862d1a265c4cb1b3127ce33989f296532ca459a4b91968a2e0c2fa8b568a53027c2944b319b4a192c6a844cb9836132c6d048a191422cc25bfcefd20492dae7f48aa921ad2c9e82b86f519a1283650685ef157d282604e8099060912a6359809d013212a41814847a0ee2822208c14d07fe367459383ae82bf10440af839e8c5b033406c835e837b1ad442384951fb618b40de4b2786f60b4c1fb88e519490efe01b83511fce1acc1ff83be964308945164aff9c4200aa578d1191946295a56dc27b1b6d2aee0a28fe695730c3c74449eb88a627aa190c56b17f10a9e19082a6954f05ec0be812b1c0d2a960ef8736951b289c87a8afa951312f4233858e943b39f495b440581ce287211dc405047517fe29b85fe94e703f45d1422d81fa08b2002c0f50009299e1ff91a88223044481045438126150a4ccc3ad13311cce3998bfa8ef30fb48c4411f823e1de2344c5330d11294e06691a28897474c91e42fd85fa112a526c055179525ee188897a944302649284a1d81b648e2502c03f1f2d27ae2688cb08ffb08043fe45ff840217fa4dcc2211ca9222e4459240845b080411647f78fee493a3e1d1c723b91dde933817b0b02165230cd1591409100e1ff84028b8b1ae40588d7c8af3008c05b805f21c112d691282ca880723948c3419b8336163a1e9c27505020e2c93a438da142160c3e1437188060f4c171838d0b1e02042c8814709060dc220acb5b0bde28c21d8c035096a10521d0cead0a663d6a1c6c3d308061c8c2c0857f0719066e248847f059649d209bc29d13d5020e510819b010619dc0138ac88107020c4dc8a21033619dc4f3819b0cee19c451083b1143a0e94397874d115e2a544ba897916d62cfc1b18e7f1c92012c09b83a08763020c7b68083004a2934510819b0cee279c59f85c5033619dc510872f1bca22c4457888d1bd6289c2f78b6b16e22d4481e920907610e8640e815d1ca60e841268319052a1fac3bb86190af21dfa4edc75b0eba0bfa0cdc083033626e690b89b88a9f2e443368b988337066c0138acf1442066c0418a53004e153c4ed4a5381061224397819b11821d34458881314a628845338e7f1ce629943188b6c94cf066c54d4a53804a020c4dc8a4d82aa42e44a44a21851226e250fc6f5084528767b68082942705ec93385810b2128462f78ac486e30dc41c649eb85a609924a9c9531bc5276e5b6866d16e926e60cd8083137219dc1668fa293ab009c56a866d15b526e673e8983945a17bc5ab497d804a1c6c3f48de292a70b4c92949178a9a1b9247ad00f0e9123be10c8e8a914b198c330927f205521be02e8596902b0f8c163465d9a161972259c4b321f11c564be8bab038648fc07446d7839a1b2c2f4872320f91b2e0e685ea8cbb41f481b46598cda27522d4cedf16a5168e358856b1eda12241d4852f21d635ea258c1cf24650cb61be914e84a70d6c16382c504a60cbc19684b08b0b397c2a7c743096615ec70e900e893702d472644158b0a21b2204c221043a16f2143c05d0071066e041814b8ad6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x21fc16b82fc8f972d842f78a3686cb19dc317867b0106466c94b836513051f264198ef0863314445fa8a670e3e0c621a9c2d71fae45541a9887e86cb1444355857d1eda12241ab900704360d923d4ca5b0bde27fa3c4c77122411b7616b92290dba2b9a344c37b0d111e066f5881d0e651de614d8b7a8e93188c668472d8c4647b237dc66d0cee201c4ea916514e11b6635390148d2f29dc8b28ae489330e0c24c46898c5636021dfc02f077d19a601a87d68cbf103482241618732058232ec57f2449194e3c48c7a8c771c4c4524133a05e04ca30bc3e70ef117c609b929a823f019c08f43b580460ed22d1c3251a05161609b8f468a3b015c8e8451581fa25aa25bc4550d1112d695e858488d7027423544ad80ae3cd218cd21117d248120b0c31902c111fe23f8a4c8943041451044938d5a0b5c7ec88e50faa2f1a240c849094511a61888780889f328c31d442581e636e2211cff907ad09ee3a3827a88071644040905a87b30dd41fd841d0be20f6438c90d687b30dd41fd841d208e096c13d43d7a01e3ecc2bd8981094205621e9c2dd11150f0624984811efd0e4616e8296871f14445fa438d8a22327c72d8c230a9a10e21c5cb2b01050e26231832c87033fa48ae436f844e102a1b3d0232146378a1a2c50b01d10cb67128fa485f73e1c04142d9893e2742165c87b1d290ad6066808c855719bc5bb42a1807232a409085b8850301043d4427b966a0fca0e8c1d1119d09d601c8515199904de1718137050209d46f184b50b2104de09b8e288433156472d41d18e3e474a0e5ca11141d04de1e08136833708945174157831610ca0a5c6d10c4644b20a3d23715e504de0a3819b04f62f0c17182cb02960dbc09b838f07b2072c7b681570751072e0a3813702960bea0a3c65f028d055e3a490dc828f052c1b88157028e0dbc1fe8ac301ca27ec2a9855900662e2a0a3c15706de0ff41718137071e0f5c1ec83710daa2b9c16e8697028e072c0e888bb0af64894165900e83970dc41c783d9026e055c36a83fd06de2b9c353869905ba052c6f087610df61be40e5852708720a04241871711163df20a3c37107fa0dbc57382dd02960b8c1c783d9028e2f0c1408de311ea1c920e8c371026e1a9c1fe814b15be1d344578deb116220040ab836f0daa2b9c34c82dd1bc20b2435d87610df61be40e585270a5610e413382810906028438b888b257210541778fed148d072e1608eb90a55055e09b81570296168a0a3c14b06e20e3c1eb83fd06de113c1ec81470959055e1c783d906e2055c1eb83fd06de113c0e5838b04ea40bc16c832d149d072e1c783d906e2055c09b81cb02960dbc1fe82e307ae086415082c106960d745738263006e00cc010844f0556074421186ff0e921ac421c865d0b790aae041844f1836039483e8517097616f41a242a19bc2147210ccb9713f6086439641cb857231cc1498bc282af04dc3538371071e0f5c1fe836f089e0b8c0ab838b04ea0a0415a87070036378c28c869d0d4218a46e782db0266072c113415782ae04da0e8d02d06ae38fc234904c82af1a9c5e183fd05c6431c0ab8bab1b9e0b7434e850f059506664e48c2f142d052e09b814b15b6052c0e880de8297066409b81d102950a0e358856b181d066609b836f05c60e3c1eb8283033209ec1a886b31cc62f0c87480570582254c329419986e20dbc0e883fd054204dc14186d915ce31f41c783d71faa09445e1813523e21aec041844f07b222ec1c686fb05821ac403a90e9052614ac28082ab160627bc0cc8fed15a10aae5468ac9070a2c22141c1d1010604dc1c783fd05c60f64141827b06a21acc1b383070e0e0b3c28d82270dae3df210cc0e305be0862141c37106de07441fe82a105c60e3c15583d3071e0f5c1ec8283026e198c1b881d101060dbc1fe82e31786431c0ab834506ae40d483e85551dfa0e021a2c8bb0486113c60d8605119a03446b18ddb1bba34a469d8ced011a0c6c04b853f11563102155c38f06e204dc1b781d107fa0a841eb844f06de0ff41718743096e3f143898e190e3e189c83e90911dfa182c0e78e8d00722f0c02882c08507198c0e8837107fa0dbc71e901108ca189c32e913105b1074609b82e3071e42943688c3d05ba07443e582ab17860a0c1c781370da2074460082ab856a1092141c15715c202ec61a41d1871e04dc3688fb50c46404485282dd05562f0c1fe82e3218e055c1c88ca30b1d066e1698344826f0a0c1b8838f07b20f5c0e881370712185c1a282d304f62f0c171819a868b09ec1b7837108060d1478c461781062e5430b89f9161e2b8c5d08385044a037c51d46178cd2153c0418b950f92197c33589f715ba185c51c47c981061f2432f8a168f9317bc73e8af88d1b17cc35d9174828f0dc41c783d707fa0dbc22782e3028e2f0c80e832d08fe3a320a3c57d17d60dbc1fe82e3071e0f641b8838b028e373c39287491f3a2b846c082dd0a3b0a6457344ad86de0ff4171814702ae306c6e7907d04320b746f182cb0e4a12b43a4444f9e7e40dc10e83f2826f113c13d836f026e2f0c171819b03a104de3138136871b090c937838d1995113e1c7844f07162d3a0ccc8c5118e22343e4868d0a3a0662227c38901be113a334c0830cd229845c78a6f15ae2e4c5848ab31fd92e2e1ab8c1a889f07441c4837107fa) (ReplayFast.packedGroup 6 0xcc5c48669054216ec5f882a3254608842aa8b7d2166099c1368a6907fe382c2e291f8901f04dc54e857b0b1e11c480781351f922dbc040865d1eda26440ac880f14d2218e4318b80901f09b4407486386a23f9c8c2480f9322417c8598b7c8fab16b42d98e248f97397438d87568e8b14cc45445419d4a20fc2d0854111d202fa32ac90518463ac437344bd976a243425e8be303222ee225ec90d175a2ec21ecc9f1138a104c4e343ab99ba33821cac1f7118207d21a7d0cf21dd0b664828f84816702cc25e4199804e06620cdc211111106660cd819905b20dd41a742d99c220b620ccc19b00e20f641ca88bb03320eac4308c02872b066c3a083950e821f2c42484499302056455492b487b30f6416cc8bb05b10f6643d85908337009c0cd4199917606644c084bd1b410b6673b83aa83370f648b0807111760eac151829b1176218c6d08849033322ec1218d1703322d1c0cd82d9082d0f6615188950ff10d363ae8d9b03ea083c93842198a9a1b9a038c65500e1059e1a6816680e323d403883c707b20ac410c43d987b20f1c5cf43d991ea01c420e829b010a0e441e38445185245121dbc08524ea0a6c1adc8610b2101c647a83c700e21d1415188d9072a0d3416187d5051901c647a8071078e08664308e7480e32524224829b11ea0f1c8a2841d07f60edc7d0871912a60f1c1a683d9083a45141ad880f1d3a1d6c10c80e5039a01c472d421986b63bfc65285130431252647a83c7083a0fec1db871b1291218638d886092a7054c1c84449883a0f1c222896b11ea0f1c222844912a6079c8a249539c623b9474a4449878e254c224496b841e45124a9c3c7088a08440bc812d0e16252247ace712286169c3fc48f386621c12467c5510c1523061078e1e915b1d1c456458786f2161a431d04d21d612f423385e48d5f1abc82a9171116e00e232ac65d212e19547ed475393e6273a2dac7410ea61d6c86591390c360a8c4318c2108ba16d21dbc375076e0fca336c28d24b6464a249c22716e50d3e3a2866c816726044db40ad86ea3f5c80184270166124c1a780ac816718a40e38dcf1fce02cc63f48ad86f24702455c1e90605086610c83568dc70ddc37148a582a640e42ca48899f42305243dc74110c31c7c39192aa90bf417414b48498cba0a5c24b81530b2d1f561518745003e02142488ec505861c8c8c9469786f2048434b47cb803e02043918ec48293101c11c81488f7709b453147839c461eec29646fb984630c21dfc3bf00711b8e13990a88dbf15f460a42ab85562c7234bc2a322d519ee02e828c8cdb45ac0908ec48c2b2eac3518553179916fe37f852a8b0f161c828451b813a0264181402985a600a225acc0b0906143c17b852c895f1074606439580660ddc14d8ec4872322248d942fd9cea427c811413f85fa0e442b7856b029607c4041874b026e009433d866d08022c5c31190a50da23ed409f8395247e0b7436f851b07c6070c0f981f50426190c7bf8e4f195a0b1e38082c684671aac287904a827f188c85286d11f6a04fc91f850b046504fe200813e8723052c0f88083095e1aac8d282fd23620e42257c6ab0906143c293439188023d948de839115cd12ae7b78391214911f605a8e9088df0a3412a8f4a8433086434e43558a1e00e217ec1f10e961dcc04186ab1fbe052a176c40120121c7c1aa413f829204fc1e941f1826e07c2168c50f08fa18a423740af8ada02ba0f8c0830cf600940a5862f03e20bf494b80b90d560d3459790c505a21224903865f0a1e2aea0f8c1f10ee21b8c0a541f183e219ec33b862f252e0bb47b688c085db19ec317929703e219dc0a586fb096a39f454d88610e9a22bc42f869705da459456741f182962f9c0a5867b0c5e485c94b413f838e04fc0f844a1895e12aa246cde323ed1166874852c882b043405743d38dbe419416e8038872b1f541a241498292234a1b2c4070e4236743158629178a3dfc6f8862b0c521c84355910f178a1a6c29643458d56419434e923f06890d562888c9f18da072436b8f6285db26fc5248a5f08b229620e5c7cb1efd056e79f817706fa487a0a5c1370c5e052c1b286770cda0094041874b10c20bb41e981cb082a0d8c0ad83ff05ae116c6058267229a204440e926906aa153c7f3837d0db90d5617083630826460c9228c47244e1e0c0fe86bb0622151407d922912fe20220adc67706aa056c2508a3c82b719b433b8395171a104c1b1915122ca20442f7878102b62cf21cac41306c623cc5128a0322a209b41ca88112306491462392270f06185440e833903fa1514456839c882b0f4c33b814b108d072e1e9814b0cee072a1e9c67b0c5e052c73e929685db19ec317814b252e19dc1b28a151cfa0bb20a5c08307a61b443118fb5187a327c246856b02961c1c19985bf141a212420a918304da1ea2424c4c921fa2a7a2dfc36501060f4c3688623193e4ae2246c3650106188c64f867b20220a3c95c8a0d224610541b18e41103e204c8a88a5087a700941b280830b7e0f4c336908487a715ac35585110632440c721852b087212340698717020a46f420583d315cd12862f78b6488b70ffc16b845b18fe302c04c80b7237a1f0c62184a08d1b3fb43468c8e900f0b5c57347d797de23523e5c2dd0f850d5633b866d0f950bf63b883551872486c2b4856f0daa)) (q (ReplayFast.packedGroup 6 0xbdc6a484571966153a17bc0eb01a61a6468e8d2b1faa0b841f682f701510a1e2578d4b0a6e191c0758ad900ef00f4323879100ed09266a882871a7e042c5f9810f1a0a01ac32384af1a96034423284bb1146215c4298791094e09247fb86cd0bfe06040c4818f0b32107225dc2871a7e043c682810b17e612bc6a585370c8e03ac3618ad9094f191c0688eb30f22129c4d38ff70b32333c0c0818f083911966828091095e352c29b864701d6110e3fe8ef0850f024403584af1a9614dc32380eb06221bc4777851510aa214c682879b179e3abc0848d4319ee2fcc01e84428503041408082c480df2fcc1408d2a800712bc6a58d4f0a6e000c0378d49050e31ac0808bf30d92215c3c8851f0ccd0a1e6a784af1a9614dc14387a310ba1b22143cd4f000601bc6a48465019a1a045f9810b021234fc68283110616354469e86991c7a34743e78d2b19764a3c12a828688371e447f842f783ae33da037c4af1a9614dc32386c910ae21543c8884d0f3601bc69f8105021e042c6358d0517e600f403bcb2d1a9901be32384af1a960c3c188830b1a86354469e806f18d63474695825505ee35140308ff117e6042403b841b1a090bde3d985d90a9d01de06a80cd08ba13bc01c84bb1c5e194448d406f9a7a191c2578d4b0202040c5f98d052092253403b8181031234ac65d82f700dd199e4a28d44800712bc6a58d4f0a6e199c635810102061b245f98d05095e352c32380eb088e000a364c647095e352c075855c8007019442b88530f221ff400180788ccf12bc6a58d4f0a6e191c3338d05021236ec5f9468397e61a0601e84af1a9614dc3238d648ccf353c1008091095e352c29b864701d63814323806517e602244a34647895e352c2f1c4e51a99169e65d85a581ba35222bbc4eb1a99153e1f68cf681bb074c0eb8cf702460372257c10d02260b12223c1951a99110e05382e507da34f220ed1ab1975106e3e78cba87f734145f98189031e3cdc65d43cb8e72104c360914085db0bb406f43c784e6444a1ddc21f20310eae133838a871b0cec8c1436f9dfa0dba1b9c86313d90d9655483ba8517223c14543599f924b1a1a4c2cf0605038635c80e109362bc21a2c0e114ad09d60e7827485a3193c1978de1178d0aa61d58cde84732a6c3358a9484672a0454d833b14850866010928a833712740cd82b11795066e3238c1e82931a14282407b9fd241aa02cc5d10c090106020837507ea450c2d38137208e0b6c16e9145083a39c402c81c30d5601ec038823902920d947bf869d116e086411987f880f71aac2bb87f901c20b445e2852a80b30f1c20e807b088e111402083c706ea0fd48a185a7208e0b6c954819b0d3a0164780852b020605aa0cdc219184605aa03dce71004e066c03d8f7c83374aa41ac83fb06ea0fd4020904705b641f4781816b8d5610e203dc041078e450c2d3838d00b31c7c38c85e5069101061e391430b4e411c9549145083a39c42168d6f095e1c4402c819b08860d1403d8041165634d469787630a9d01ee0cd82a9078e0dd41fa9145083a05aa020c13705622cac0138b8506e6346c60f804101ea199c03d8795110e106c1e5868288372dbc33586c886e715143b18d1118220804333804101ea01ec3ca888706e63bac4cf89b10cd625fa1b9c6c50d9a1a021a2c3931b2236cc6998d1903fe0c7420d88250f221fb465f8d4f05622cac60e80270cce01042d2419b855245141ba83f5078e04dc82382db083a066a154c37507ea411c34d8137083a0aa473c90d700e10aa68a281c306ea0fd482385a71ade1a6c1ac834480b312bc82382dd255245141fd82a9038e492c1b9844300b23e1c4034373a08e0b748a282a90d361a541e3837507ea450c09b82db083a39e422280711d5211f41b942a9a28a0dd41fa83c7026e411c16d841d0552066e222819b202e01c411e850b18b9066e823869b06ea0b6c8a28f931ffa178c289819b047a3172154c3c706ea0fd48a2841d055205ae13d83b302d63e4c2898efe895f411c34a90d884f710741fd837504f612ba1a9c1531bc50a2e30e828b07fe0c6416b8fd917ea2ff43e191bd255a400c1a988e50dba379c3a448838e6a0e744bb8e66856b007415a487ba37a0fe2437c7251c4a04bc9254417882e2bf2431cb211601087610e91aa90a3009c09f4815a33a201c030886e901f138c7cf8bfa900f095409b828c871f120c24b8296871b1aac1c7838c8ef3400c3908bf48b8b0ffc30e90bd05ae0a2c60587c3237a0cc440344ab84da3e02155c2ab0ef228ba155c5c5026e2a742bd858f08e2403c09a8fc916de020432e8f6d1cba203c5688363026e2a7440a8a6910a22e041558b7d0d6212aa40ac99110c51de632e89910af602042e28039026e403c09a81d302b22054441881b10f62b44554877890f704dc72c8a9c902b19744c8857b0102171401c8137153a163c2388fc916de3db440a8a6904da2e04155907b0e860a745be86d111d520562bd80810b8a19744c88fc916de3db41df8b808b8b04dc54e857b0b1e11c480781351f922dbc0408f6d0066049440a826704da17145344815932242cc5be8bf90555171680781410af602047b683ff0b8a023435c880f1f922dbc3b0813717020d443b88814901f04dc54e857b0b1e11c480781351f922dbc040865d1eda26443a38aa9101e) (ReplayFast.packedGroup 6 0x10bc187822d0fb624f45e74075825608044cc83ad0b3205dc2fe818110ee1f8c115406f8206341408080eb199e062466387df0f2201fa003c06f034e40d46a6807517e60404635810b1a7e000c03780c91a0a07ec32384af1a9603ac068812503ae037467b8d49018e14cc21283ef0002001c0678d3c824b04bc03a8bf3000601bc0648d0503f612bc6a592730fc62174124812508ba29cc6a34249895e352c09780c91a0a000c03781fb24e61f743cd807517e6040463580eb014907ee0ff81fd1a8626646674125820231ac001871d0e46033402380451a5632ec092806c825f0324682806f00061c8438e80d10302062c4b88cce80eb032468280d100ea04bc0fd8ccf03fa353403f87930f2e1f8442e8d570492352406e82f718d503760ee80dc849312bc6a585330d9100162cf800483f7000c03780d102560dd40bf412f819201bc00187210e3a03440c089710311032603780030e421c74068810917e604bc0648d45019a035406990831a7e03447e58c6b02122fcc3238ff70f1e1e6c001871d0e46033447b8d1d05c234ac0308585090e46f2064c0cd01aa034c8418d3f01a23f2c635810917e6000c38e87230c8e12bc6a580eb019233dc0fd8c9311ee076c17082e9197634ac092805d1aba1614228862f221507ee068810917e601bc00187210e3a04be0c089711765032606880d301aa3f2c63580cd210634fc0848bf30006191c06388f705022eca063c0030e421c7439182e5049101be00184af1a9616640378d45018e03245f98fbd0f1a1e4c3cb883f1d4a20cc3f0885d1366351c2d88d4d199e07ec6038d4319ee4a9c104812f19760cfc6828ca10ba217843d98d48867f355c3a281d319223522064c0c700de35142cc8647095e352c08581010212032469f8c6b1a0a351c04885b11a9a333c03381fd12f6354419f879d10ce172219fc0030e3a12bc6a58ce71f5e074c0eb82e105ca33dc30b8d3c818f031c0848d050192351c2d8823d9a9a062c66740c980de35140808c6b009212bc6a5859913662104426879b0839031e2cc806f1a8a12bc6a58bf3018e351c02189ea818f16c45d9406f8b3212bc6a5806f0192031c29a85331a8e35242d88d4d199e0cfc5f98bb304790cfe22e8003019a01548de423d80061c8438e87230c8e12bc6a580eb01aa034406980cd17e608f46828fcb210631ac69f803d0de626ac19f811d05ca33dc124ce1b1a7908f65f9807f0f1a1e4c75287e11132301c6ab811722ce33da03fcbf30c8e3b82037cd4d00de000c11e8bf300fe06545d981931a0a0eb43f78cba847b000c38e8723019a015411e85bb08ba46f211ec1091a0a040463580550b32000c38e87230c8e12bc6a580cd075a04ac2d8886d1a8e068465d81dd008a3f1c6a4845f237901fe03785990c8e12bc6a58bf300fe333c2d88d471ab621a42e4407f80fe341432381fb1c5608163c98ee083f716640fd800280ff1664001864701aa03440698fcb18d63fdc3c68ea500fe333c0fdcc0707d633da03fc003075a04ac7c6823d0e2d01be2cc80030e421c743918647095e352c06a80d3019a350c03f8c6b03f63414084908317e634fc1878249040a082467b8ccf0b62351c1408ff70f1a20fc91a8d4910de01ba140c18106ea3cfa124cbf3007a024432380eb1dd507ee6a1822303f62fcc0858055088a35340fd8bf3021634fc217830f03fe01fc63580910b32000c32384af1a9603440668249030206440c58cbb199e16c479b8d47155201ac22884808493024449d8ba483f707fc03f8c6b0122000c32380eb00ca00f46a68195165a1e343c9884b0fc20c540fd83ef19ed01fe2578d4b020204140818bf31a7e341421781ff00fe3532004c85d1281000e001828118d5000e0048bf31a9a000c2578d4b01a209246a2846503022ecc0c983e51976351c2d891aa88cb09246a280cd01aa000c06984651a0a420c69f800917e6353432384af1a963fdc47b878d0f2e0b8417482e5106621746958d3d1d463f546a886850d32262c6a44249819a035400180d308ca34148418d3f00122fcc6a68647095e352c2538ff711ee1e5c17082e905ca21746958d3d1d463f546a88699049212ee2998d48894f033406a800301a61194682908300122fcc6a684af1a9603440c08bb3032632ec8d581210b6616c42d684631aba01bc6a3446580122fcc01e8d4d0006191c596878f0f2e1e6c42e8647095e352c07580d10f9e02942ae8cbb0a66169206ec0dd197500260018647095e352c07580d1020204246358d050012351423281d303ba075c65d8cf701ba32946a485d10a661f243d94465820231ac2578d4b001235140858d3f0c8e03ac67387a310ba22d2004c0091a8e042c69f80030c8e12bc6a580d508ba13bc71f84b90b56195c3798707163500262578d4b0a6a0424682810118d63534001864701a229cc42b88551d6621343cd87cf1976107400484a30b32167c66781a1235510760808c6b021234143e78cbb01d60344052841d03a6075c2e88443994a33da037cd3f1a5601bc76a8d1c883b03ac06887cf014a3ffc2d342f7820a0b12124c647095e352c0758bc11fe1000e6a780031a8e0a0463582491a0a0a1e08486828493024403584af1a9614dc32380eb088609242578d4b0a6e0a1c5f9810b1a7e0c3c1858d431a7a1b2442a884d0f36))) (q (q (ReplayFast.packedGroup 6 0x84465d870b0fde1d1c03a8247220215ec202801880eb000c682801717e62ecc6a6819319763db4385407385c20b941748d3d102a34aa00cc0731f09005e0038d4b030237fc03a8cbb0c86014427881371a8e009403f80031a0a079c67b8d4508a601ac6a6801718d6012404880071a960e447ce90350496385c3858d4f199e3edc08e801880ff0564093858e80eb001c6a581811bfe236a00bc0031a0a060400b81ed00ea2fcc03bd02321d101d600180771a09005e0018d0500ea005a03bcd4d1766064c03f8cba80eb0604874804f026e0bf2003c077014e351c0358007000634140c080010482090c0fc820f042a084c2168cf71a9e350c04980751d723e0c1708ab91a7d01de00380031a0a07b465d8077000e000c68281ed197602a466781871a9902a600380031a0a07b48078007030243a40018d05042207b404c83b702f9029e00380031a0a060403a90e909de04dc256859680ff015c0f6878b06e238ea03ac0070006341400bc077197607b40c08001002e0844120400999ca0b12003c009000e005e5d98bf2800f001c6a28181000201547cd4009801206040018d05042205f4430826e8013005c00480031a0a08440c08f3f02ee00d400f800100ea056c6e1823e80eb08440bb802d0876310c67240178012000c68281811a72009463580071a8a002400b807503a632ec02288ad0b32000c6828211030239bc1bb807f08ba0d946a6805503262fca03fc0250002351c2678fc71a92328c02a8bf307462f2c19285531e1501de03f8bf280eb000c68282110302000413d823e802f001c6a28009000634140c08001004a120c02f88ad0e8e084401c8365064610ec11f91db0b1a42547bd40099a7e001c6a28c6b01e602440018d050302000409b8009058a01546a68687057e1bcc2778d4700d614d400b8ccf030e32ec2c6807502b200cc091848f19ee19b410182e110120c3c6a18213048101d60038d451a9a13bc6a3859f0a6a1bcc63581d3113a014a00bc0071a8a0b1400081810d0e13bc6a385351a7e1bcc01282bf0006341402a8009026e31ac00b8cbb008a01d431c827709f204a467b81db00a501d60018d050422001c6a282c50002060434384ef1a8e14d469f86f3057e01540048c6b01e601d411f842d1282216c3be8341068634f4170880680eb31ac0c080031a0a001c6a28137058a000434382bf004a005c65d804509de351c29a8d3f0de600240e9805381e6157c052401789de01543858e3b0b1a2f443ea847e8013060400084c30d0d001e26d8c6b08e2156c00380090a522fcc02480031a0a01bc6b24009800e2fcc69f8c6b08361e744278857110a347477782e105ca34ac6a88d3d04aa30cc19582df1a921a144c5400798d60124003801d00a634ac31980091a7e34741cb879d002e11da004c049000634140378008800f000c6828025000e01bc63582b71a5618cc0248009801203cc56c406f8a7214dc6a891d91a9d002641c847a800f31ac69f82bf0de603cc2b2804901e6215c42a88390f36029c17082e51a7a201c317847a800708f40018cbb03223532001c181088e2fcc0008051011a122409081811f3a0874883817a8003033406880030e3a01dc682800118d604045f9800903a6001c0c0818f07f632ec1b680570891001e0008c6b02022fcc0828d3f000e353c03b8d05095e352c32380eb00ea01bc69e407580ca080429b90fb0f223b82037c00118d604045f98065020a34fc0038d4f00ee341410084af1a9614dc00187210e3a1c8c0758e1b07d233dc6a18093085e4a02004c00118d6041469f80071a9e12bc6a585370c8e01bc00487e280df0004635806f020a34fc08080071a9e01dc6828201095e352c00180eb01a208b4115842f0302350c1d683fa8003001c6a780771a0a12bc6a585370c8e03ac048855d10aa214c42c879b0fc201d411680a50002011c01e87fd1a562fcc15b8d3f066a02a203ac0c7197601dc682807501a2074c0eb8442818f12bc6a580071a9e01dc68285370c8e03ac02281dd159a029203bc0071a9e035406880d31f96043c6358d3f00ee32ec06487d10196031c67b820703b6046c0dd40cb81921e7406880d301aa3f2c635810917e600f407580a6819301dc65d80d101a603547e58c6b02122fcc32387911fee01fe0c98d4c80ef01d40038d4f194233dc103800301a2034c06a8fcb18d602440848bf3007a043c69f84af1a96001c6a785370c8e2f54187830b1a860fa469e4075800e000c39185d10bce12bc6a580071a9e14dc00180d107d6350c1f78375041a34f403a8c6b020204140818bf31a7e3414065842f0fc22e740c083fa80eb000c1f58d4307de34f40038d4f041a12bc6a5853701d601d469f810f021634145f9806500ee25a203ac00300ea074c1f78d3d012a0fac6a18315000e353c10680eb00fe2fcc0848d05019210bc0ee822f1976060402891e880ff12bc6a580071a9e14dc323803d134901d603a8d0500fe31ac00382871a9d01d62578d4b000e353c29b800301d6034410080cf1a8601d466780dd0bfa21dc3f1822b0316353206ec0071a9e16746a640cf800e353c2578d4b019208b42178d3f02162fcc9178d4c8193001c6a784af1a9614dc32380eb250901fe2578d4b000e353c29b800301d60344080810502062fcc69f8d0500ca01bc03a8d43088a) (ReplayFast.packedGroup 6 0x46c67b8119199e004c00a8053000e352c07980450006028c3ce8eb30fce219c13881051a9a139458d86770b9d041626184ef0116351c7d085992315040e5f980051976352c079804500063d5a076cd4b01e6001465d8045000641ba029cd4b1a8a014c06ec4d91a99014e6a58d450006001465d8ce70f3a1ed40799069002a3562003cd4b01e6001465d8045000635340038d4509b2339c6ac879d002a3ba2003cd4d0dd6352c0028cbb008a001c6a4853309ca014a003c1030dd6352c0028cbb008a03b40038d4f0a6e014a003c10301da352c0028001020a34140038bf300aa13bc04680dd0361041608180ed000224c400c8bf309de46ec8164019800a32ec02280030031040e6a686eb1a96001465d80451a8e133429a805281db130c71180eb800a403a06ec5b11c45033e3e78c6a819b03ec77d40cb8b363532064cf5b00f1031e01280010ac625043768d3f06023542054c0051976000c10f82150436333c6828cf703aa331a053c1d3098101ee7de8ee70e8901d62698d4c8023000c26184ef17e603e400840438a3e00f625d855c802f07f4663859f002e1f6a00ccff701da22f200bc83f1d4a128c00a81628023147c1d08d48800f03f4001803d1f21001609a8003000e352c6a68017000a351c0088ccf09ca010c5f980f9003211744e68151029a06d45418a19044601b42e4886510d23a943c98c071fee335c6e081e480db16642ce84b90aaa353a00cc04317e6001c6a58d4d002e00146a384e51a8a000c7de879710ba1e4c43485c90e8a166400c4043800e352c6a6801709ca0004028808d028205340218d4b00da0adc69f86f31636230c58e80270296020c7c38b1480db35144a58d2b193618cc58a4043800e352c6a68017000a351c272894b00a20004046814d0282163422e8043056e01b46a886ed1636230c58e802702960e2c58a406d88ba252c2ab8f431c5e3362021cd4b1a7e0afc379806d163638bc2ab8706802335340038d4b09ca005c0028d4700ea000c4e6814d0342010c5f980111c4501d67d890351c65010e6a48d4f06ae2c4c7c99242802335340038d4b09ce005c0018599139a17240cf8869040a3412002c07500f6010c2bd85991a9a001c6a584cd093a005c0008ccf0b7a16ec2f98747000a2fcc7168051011a34140a8801115062c7c55b841906c6220a002c0031ab600147158d05180e328467b407b808616646a680071a96133429a849d002e000c00090ab00ea333c2de86030c0203a418480111a0a38b45f980f90f4a42341048cf71a86079c20f8d7e80eb010c2cc8d4d000e352c2668017000627342e481a110d2356c5f940439a9a001c6a584cd002e0004588859b0b3e010c6a78ccf029e05040a6821f1ed2252c50c90810afa0dd45938b170c1a2c7c2a885591aa21b1c58c831902d5005e00b80070c69010e2cd859f1a9e234466740179eda39f400b40199c46352200bc0030c0a26346a74007800e197400b8d470a920064244805f0b1a148424a86091c5e1d841ff8585058637fc0a082bf135a01ea00cc5490cba00046a2858f206a1c6c38f87230af61d5427d895d089a2fcc836863b004a010c7198f251a9e26f400c40438e361d542bd8ccf164a010c03a8d048087385c6a78019919a04fc2b840178cba353400180171a8a163c81a84c708a615ec65c80191a9e159c30381f90442086c10f83b319ee333c08e859f02c61ef43e2883710d611cc09f85ca802f353400185230a3231ac6a484570086029c5f984d5002e32e42cc83bb1a9d029e0d08dfe802f135400b40438a3235246a68ccf09a6167c22b8003197248d47798d4f108a17442a5860b1c56086c6038cf6802f3be47fb4007800e05343ad80030002353432e80171a8a3e748ea858f206a1c6c38f87230032130c2b380a709e2484c5f9863b008602a40cf8f251a0a26f4596878f0f2620dc434847b0296173a054cbf3008635340018ccf164a06d470b8ca11a9e33dc2ce8c070f7a1f1441b886b018e11ea053cd4d0cba005c6a280071f3a40d400c85670986163c0a680031a8e114c0538ccf164a167c0548d4f0a8220d44328473018f052c2e540a99c2e42da053c003197223246a740199ea2351c2638b110b3e166c6678d4f043e0f5200bc65d1a9a001c0a0814f0a4612242c685191a92005c0d080190a9237ec3048e2f0df201ee01288ea803335343ae8d4709a6333c6a68d470b3e115c0018cb916223bcc6a785bb0ba2152c38e907d0c15005e635800300022fcc00b8d4709aa115c29d8ff70f1a20fc41984a31ffe16642cd85d10031005e3ae80a6800f1d743ad8001000e34146a680171bfe148c244851917e631ac6a4803d00f6351c053c549224e15ca03dc0030002135422b853b165a32e43c68d4f107e3834251876d21d9005e6a680031a8a47542c790350e361c7c391857b024e21840bd8ccf002e01d45f9805109e201ec3ab8d470cca167c4eb865913b101d62618d4d00862cb43c6878f1d4a20dc23a80151132167400cc6051a9d005e6a680030c8613ec6a384cb1395001e0038f6d0e16333c0018d4d1cfa385c6a7859d13a5001e00180070a32352400b858d0bca353c6508cf70bb2277200bc1110ee23ca2003c6430eba1d6c00391271f09001e2a38c171c61000e0008181000634140038d4b002e2fcc6a68bb30326)) (q (ReplayFast.packedGroup 6 0xc5c69f8d3d00c610fc37581d30ac246641154017802a352c6a38017099a353200bc0531a92115c75980151a96005c8c5404f88ba403c864404d802a03c463580431a8a016c04c800b1a9603f410085f300a635240028cbb000600043ef8857045608bc70781d303aa0cdc05d8cf71a7e0bd417c81291f26113c87885e4808b00540058d4b01fa08040028cbb0006011469f804f0dd6018c6a8804d0f7e1f7c0b2404d800a32ec08c80431a8a004400580030099018e184801501e231ac0218d4500020c7418b8d431a7a0bd4292843d06bd013e0028cbb002a002c6a580fd00a6352429e856110ae1efc7dc8d4c808b001465d811900863514008800b002a352c07e80531a9214f41008097000611a46a880450ac2215c3df804da3ea02fc2cc82591a8d011600a86f31a95010e00a80f118d6002c6a580531a9214f4100800300f62fcc06e847101fa157442c87e1014e08aa008c00b002a352c07e80531a9214f40028cbb098600446a2804d08aa018a008c0431a8e00540788c6b0022352a021c4c300a6352422b800b002a352c07e853d0aba215c00b8eb32315005e065800a802b03cc00a800b0402000c00b822b01de028a00bc7dd0f36148c00280cf197500560028cbb03ba028a005c22300a635240028cbb1a9e3534005853b0a66351c6a58017002a2fcc01f8b2d0f1a3a940508d4509da3ec422e8ccf00da47d200ac2231a9e014c6a4800b0a76351c2998d4b000a13c400a80430b6201da021c0051976088c0018ccf036204648748dcd18d5005e6a68005098613ac5f9801509be351200ac1031bfd002e6a68d4f0446002c2758bf3002a352c078810518d500566a6800b09d62fcc2618d4f0446001405081171a89002e0218d51002a350c0ff8d4d1a9e014c6a48097000a32ec000800b17e600fc07a8b2d00ca1e4c18a87e10152314a005c0431aa200546a18d4d1a9e088c0298d49000a32ec000804f0016011418783151a7e314c15b821b043e34ac67b81b10236075400b8dff1a8a18cc22a8cc308f220f43dc4017800a32ec6a780431aa2000400a8d43009e002c022831518a6086c67b81d50236087c66781ff1a9a088c0018d4b01e232d463580171a8a04446a3400b9a9e088c0028067001601ac6678d47024203c4635811102163512090c06b1a8e019c66785b1000a48c42788077a1ce3d42027cd4f0446001407e80ef01f6352c6358d3f01322d5410f81b100ed01166a780431aa2156400a8d4303fe014c6a48097000a32ec00087a70f5a212c3cd877d0fb601146358099009e04840e981d5017633dc170821b01d20c9419e8d3e824307fc0298d49012e000c74d404583fe001465d800303ba03c467180cd04520b8469f842d1645010e00a8d4303fe35346a7822300a6352404b80051976000c35d831d014235140218c6b008a03bc0ee80f1024a01945f98dff036248c46a3806b08ae3ad47e6819b0fb6033469f406580ca0482092c0051976010c63581dd01de02846a280151a860c740ff8d4d1a9e014c6a48097098604945f9806509aa3adc6a38a051f62333a092c4c3008631ac0788005014235146a68d4f0446045e0008055011a06c491884d31a8d010e0508d451a9a353c1118043024a2fcc0828116824b139c08b4043802a350c18e81ff1a9a014c6a48097000a32ec0218bf300ca00fc07a81219d0e2cb2021c0a11a8a00546a1831d1a9e088c00281111a8e01ac02181178a46352a021c0531a92025c07e80431ebd04462778fb1174d042e0298d4908aa001465d804d000611d441a883b10661edc281813d0ba2074c0ea8f9319ed005600a80f3800a165a00acd4f04420004079854b20ce34f46a6822300a63524002801517e637fc0d892311a8e115c01284d31ee63ddc6a890bf06262f2c69f90530dde4602051c52318d500566a684eb01ea001465d803f1a9e088400080f30a96419c6a68b2d0f1e1e6c2918c6b03ba028c00a82e681e735340298d49000a32ec0018d4b01e203f463580f317e600fc03d84e7165a35143cb804390ba010a079cd4d1a9600046a780f118d602647b98d510446041407e80f31a8e014c6a484570dda414c7598857121103ce00080991ee6354411080531a92155407980e920ce0c241918d3d1a7e3bbc378885b096e21d46a286cf08ba13bc7b341059a9a001426184d9099a43a46a28d4702073ec40d840f380a600043fa822120ce42fa078c0051976077400340ed82ea1812052c5d10a2d01be0718d4b17e603e403280010012350c10482c500de210c4b48d3c81430014283405380a631ac002914a80e700140008211034a023400f8055202605e2029c00500a6001465d81e3000d014e28c859680330ba418886ef1015005600380051976011400c8bf309e60adc69f80151aa20c44377880b163601cc50c4015800e00645f980150a9a13cc002900f24fe2c446a380cb1a9e086c89f4015800a32ec67b801917e60adc69f80f1008a000c052879d0f6a34da003c103002a001465d80ed0232333c08d8cf7022e001c6a58003056e34fc37980530bc62c6a029c21701163e840bb9257004e27e200ac005197603b408c8ccf023633dc0298007014200046958103002a0b8417382e91a7e0c7c1af842d01e6022c81f40f3800a32ec00190e5034a08c46824015820634ac0028cbb01da) (ReplayFast.packedGroup 6 0x16c01e80230d6239ec02180091a16142401f8761009a06da01fc255007d016e0358023008600f43588e7b04ce016c2b4857d232e041c0db847101da1cfc041806d8b2204d45be8a9d21662dba035c6b11cf63caa021c043217644c435740438d62008c01e8277007e15f445b803d050a42d435891d3237a1abc0e785eb07f214241108efd11e60dba01ec0230d6200f424c87b1252245c438f87210e32188401f91d30702073c89885eb07f2142428c822116fd00f601e80630085019643f910e80c71ac428881d11a8232743508275039a1b5436982270155016e35890c08087010c01186b1007a037c855805b06ba0d2c21c82270ad2073403185e90fa63ea202dc6b1007a010c8558cb70e0a1c3402d8063044e0cbc15f82c1052639da031c1cd22b61b2a02dc56f1ee60cc42f481cd044d013e32e83c8808700f43588e7b013e1424286802b0bc21d84026804f00420dec889887b0086088477e87090a323e7480c404d8056027c358871d07f2088477e805b00860132027c6b1007a39ec01585e10ec23f7c2868509013e008c027805b04420fe443d8063092e180c0328b7322fe4072032c56b1ea226b40c240639f82102a02dc6b106de3bf4952404f88da1ac473d802b0bba143404f8725237a125c81a404da20a1c2201ec023007a1444358850d009e177401f85090a02013438687031dba1aec73a833304c60984011825b0592016c128860c80b7008c2f9907d0c060ff487180830e4e1cf402d8765118a2df4446868e80b729e455682eb1725013601e85110d62013c28c804c809f39ec015404d8bba163a01fc2df234e36d201ec6b10ec20f9c7d34023826e0ffc026803f215600f436b8023009e0d1c78b80b9016e01142ef80ed039e3f9c05c83ff068e3c5c139805392b6359a027c3510d620ffc855803f007a02dc0228023009a3c5c8f181cf09063f9a026c03f215600f405b8045039e0ffc36b86b105a60b3c01c822709063612022c3ff0bd61c8c742858a807f0ffc358876106a200fc286809f0d623f9c1ff830713b602dc1698038807f00fc28880230bba143428485e1013e0ffc3588033003e0df4445907d07ee419c1a382cf016215bc18384931eea1dc488480451f52410c3a38173022a18dc19682b9055a45b2022c37d20fa007c3b891091e0e090a01fc0230a1a14242f0809f07fe332478f8215068e461412b8cad253d008e85d8023226242ec2f28589007a02dc1df403d87fe1b5c358852b0b7e0d241134023863204dc0154017a4ce482c5534015802a005a00ec49505f5005e423857d1cfa3f6c5428aa2802b009c144813f1545004602b812303d60562005c02f013a007404f828d0d5a1a8a004c03700460a32003c4132281000e00a864916610006001801517e600042618005197600fc00380a11a8a13b46a580f900f21e5c42e80530079000600480050002404a004c007001212e42338001000a1652004c0011a8a00545f9800700a63524001854900f6352a000c01517e6001c22e80010b3249fc25c8d4b0a6235342738010800300545f980171a960004667852318d615dc0028cbb0232009400a8bf300063fdc3c68ea502c64a9c1058d431a9e3ddc1624001800e182493f8549004a11740028cbb002a2fcc01f800b1a0a014c6a48097000600041088fb10aee3c2c6a79257061214f40048d43041a01145aa8d3f01ee3a5a022cd431a9e35447e987630c46020c59b4009800e15240128015001600246824017800a32ec00a8bf3007e001c0058d0500a63524001853301f213a403c879710ba005c6678211018d005e001801517e613a40028cbb007e03e403c878d1d4a1e442ad8025000e002c68280011e5e301c1058cf71a9e15540378c5c802b00546a58d4d09ca001c07984ef1a9a11740058d050002015404681a5199e01b40758b10802b001c00280f3201e49fa003c00b1a0a001400b8045000e06947a640079a8e2fcc00a8005197600fc00380531a92351c001807c808b014c6a480071a8e011491a884510d2210442684570a76000c6a685cd0292020a022c00b1a0a005c261807309a1001e0058d051a8e00142cc8d4d0b36353c0038d4b1cee385a003cd471a9a005c0058d05000e21cc5f984d500a6352429d8011800a32ec001803f01f20322003c04517e6074c2cc8d471a9a13542cd8d4f009a002c68280170422351c003901918d6352c02d80111a8901366a38d4d0b36353c0228bf30b32351c6a684d5009a005c0968005197600fc0e9800b1a0a08440298d491a8e115c03580970006001c635809903d2406467b8d4b023603e400880791a8a1e342308775049600e2026c0050b21001e0058d05002e084480c8006808b16640058d05002e084400281a506b605f200bcd47199e45ec66780531a92351c00b80752469010e2ac8e44802f001465d811900a6352422b853b000600044208845109a38ac28280bf180e4a9c6a78cf71a86026c7b983ed217d005626a8d4c8023002c682821500a6352429d80031f7a03e43c687971f7e20cc42e898b0f66497435e85d1241a3542005c0150022352c0058d4d09ca251a005c00b002a352c07e80531a9214f41008097000a32ec001801703be3a6a00bc01501e231ac0218d450022002c6a580fd00a6352429e8201000a000c0228ccf009a005c0278d510622)))) (q (q (q (ReplayFast.packedGroup 6 0x31ba090c2d70d5a299c3bc88ef0d41046e200857d188a07245fb88a52379036e8de91f681b3190c6ff85948017027404f80d901b6093a002c3ff000a3fec2bd858f028a0ffc00288a51cbe002c08d823b089619748e4802d1e7210848da8d9c82370ffc7b2802d08ba21b438e921f081240da05fc0b9017d04567ce8e5f201e002c2bd873f1c3a11740a28e131cca0ffc00288a5064e17b408a8d5d24c5001672f800b0af6026c79f900f02a605140f580050e7e3e742dd845d064e00e46ae875b02410016002809b201e054c0a286f50016094404d81530e86397c1d891bc81df044c35c8c48800b00141ac40bf98924462002c351201e0514359815503d6054c1ff8117000a1c4405f802a800b403c35981eb07fe045c1819249001637dc7b682e105ae397c3b680eb07da054c0a2809b0072079c0f58f3f07de2d9c5cb800501de1e8434340ef810603ac37580ef0236336c1cc8ad08237020c3248b7681df01a46698c811b1635cc6888d9303fa0244077830d0a7e202208bcedb060d00b601c91bd2541002e7b68125005a045c08d837500161d1c2bd90d71c4a0e242369206824b00b409b8422805b045c13e8375024e00b480781251f39049e1ff86b906ea49dc77a851b0dfe428a08bc11702de15ec7b686b91f3a164424b8126822f3db480786b91f66045c7ce812787fe28241ba87470af616ec869845d1c7e04962bd90d7164e3d4c088411787fe28241ba87470af605cc7ce805f08c600e484a9215026e045a090d0951899046e2458fb306ea15ec71a90d70c3e0ffc35b827f141219a45b5411782220562051d1251955002e09b80a30e420ddc1bc800b1f661ab405f86a3013a00e44ad89810906481a05fc09f06a9002e2bd8c3701460ddc1bc83ff0d5a002c5048bda8017028c3908137017e0e0c00540bf81460ddc1bc80bf0071028e051900e822b00e48e2815881471d1c09b90d70c5618a408b81150d5a0d44051857b252904561ff857b0bae0ebc8fb81530229045e2bd81450222163a08ac6ad0bae26046ae83bd02b104462448111026e0f5c34b83cf004e0aaa088c033005a00d41d7410b9aea36242178d12819f00a406f40518b2e014406741058bbe100a081c89b0d22138a07ec30d1ed503e60ae89cc81ef467c58a40f58af63872030c0610b0903ce019802d046903c6768859081db071c6058dcf0d561f0c477869e81d704dc1f140dd9c960eac8a640cf80fe165a066c267200901b630d806c819719ac58d40c98e5e47ca063c1ff019901961fa8064817f1ae425a40bb8c4e050a00ac015155502c636d8ba88157495c7a240a986ce1642053c6290941028e311869281431cec0af409985c61c5203ec80124560b246ef407b8756460a03cc2cd162901d65658b7908262bf2037c077153601d454b806f123a1ae45e98a950cf22a0c03c80b91cea212450e872305aa0f1a03cc077153601d454b806f17a62a5433c8a831cfa448a03bc07700c62a7203bc0751e4e2a5a03ac06f00d62a7403a8a95047219bc1a891fd150501d6765806f953e016c54d8075150208cc0378a9700ee0f2c53e407780c6225454e407580c6384c54e405b80b601d430e8063153a1a9c3b6807700f211043ac40799f0e1a9c28c870c80ef018c54e916114fa01dc540805b00ea2cac30e8a9f0d4e3d8434e88150d7601e41f08619070901e603188c3153901de3c4805a80eb01bc54b8075150619bc54a407580c62a747098063153a30248b08a7d153e016c353876d15023f7c0318a9d0c320e1435d8e6880df016c0318a9d00ea01bc39e876d11e21a9c8a3406f80de2a0454f807500b6188c0318a9d249a29f420987350e7a1984147823321fa10c44168821073a327c1b08bf1099101d6037805b0da208cc35d8a81153e018c54e8895204e29f2037c06321322a72036c73d10e218fa02dc05b15362a640318a9d00de29f40369099150208cc3c28a9e80db01b402d8239152d01be02d806f152e01b411c406f80c63c8454e406d80c62a7448e806d00de29f4039c3cf0b6901be54f8a9900b62a6c0318a9d00da42641198785150101b654b805b1536018c54e86730ca62a0a02dc0df00b5018e0318a9700d701ac3388a9a80d7016c013919d027e2a52031cf3310a22a5202dc0092245015e02b826d06760bc402d81e3070d016e409882b03c21cda02bc26d10062014725882f154a0e1a022c045016214241dc404d80122bfa021c48f05f501063b68f04807f43342be901d0022401a01ec04103e1008e7bc863c801304dc0218375001242ac01f857d11aa40743ae80230d623cac01e802100ae44cc2f0852c808704dc004803f203a1dc43b6803d00ae053c028919716e60f8c163403da15600fc2be88d500460bb4358803d020d00fe01180090eba42ac241857d0fae00fc24b91bd05da1ac409b8f2b007a41f402192770bed010e2be80092156120c24a84890fae125c09b803d237a1d74795907d004600fc01c84710eda010c380822720320a6402682c1057e0a4c807404d8106099c036404380460bb435884390f42010a01fc033096100f600487710eba008c01590ab0a2214242868d0b007e00f2021c6b10ade458c295403f8b06180c288850d1a1646f48488747206d00f67d491bd07e500263588fdf007a008c00480630932465c403400980d6) (ReplayFast.packedGroup 6 0x3e2a077c37b21b5038604d81c71b9e1004354864101da121416e83ed1efd036e408914c819b0aa45a08c3f1aa903161ff8cc5033a3174122834f08520fca04bcfed191e151420983631062206c12f84310866453472080fb0402025a061c4010395018671280610cf6164a006c00d0ef503060068e9a817f003408f40b7801a2b1a04cc00d23fd025e0069114812b003486f4093801a1eba048c00d1095023e0068eb680ff00343d6407787fe08d46f982d304e6276a035cc431f51018e4ee822515e501167c491e48053043c421401f865202748688168801f1d04900400d803e009c006807700d600a46e3890e801b007c022800f00c601dc1c5826700d60034462802908263fb435d86ef217a3d3c04b407780d6003400f8045001e018c338897f0cee231401489072452454c4d1406b801a007c022800f00c619dc415833b0ba6268c00f8045001e003409b8091012a3f8c401867d005203748bb8918801f0034031882b0052007c022808f026e244404c892f0d52371c47d833b0862103c1c582fb0cfa4154133892900ee0f04473400d925a018c462881f003e01144ca84131fda323c006864923ca007c09b806a801b018c4588045003e3794415881f00521a14007800d018a030406186cf112e1efc3f68295073616740ab816280c704dc00f802700fe099c0318029008a10b422d407f80fe024c031881300520114216801f011e17140a580be80ff024c01480631026223c05b4063805204dc00f885112f21874802826710262004031914d004e01fa05bc01f027e02fa031c063003d01fe05b88fa808b01fc8cd80cd003e01fc022899d004e07c2022c0cd01b604dc491801f004e0e2c499826704fe011448540db80fe007c0dc926b01b6020c01382fb0db21464304852312fe497c09240db8716007a066c01f00fe009c0f880cd12f1011604880950089033603f801f004e07c433e8079003e19c4836897e817f24bc8a6891e817b0a2c32740b781220254177407f803e009c0948927003e020c0488095016e23f403f893f0c3a037440180cd05dd02de00f8083011e02642e2893e813304fc00f4093804e007a014c083003f024c093809911ae04dc00f88fd12260254048802902763a84166893e8133024c0148127013217bc49c4099824e024c4c78c09128639f40de89370cf224fa04bc13711f1024e049801f1205024e4c78091012a024c04b8fe30ffe37ac844897f132a30ec44a892c812f263c0498c091311024e04b88e1026e01bc0148225131e024c048813b03ca1f6472590ad1312458449640978052024404a8fe3100a20bc93688e080ff024404a907080ef0cec04880951fc6201441784351006392c0ef8386808b3c748a6401f803e00a42f78962805300a4476401f932a02f400f4035826e01da00fc57d017e025c4c7802907fe049c0478093012200cc00f803506fa073c445907d206e3054022858718ae04441e883c500fd025e05f898f064e0ffc8198127011e025c04a865d131202dc01687f70bc20fb494989b91ae2036c04c897e817f0ffc4c79033226217942868989011e02fc393873112fe036e05b91bd143d02fe2f29131130a14344c783ff2066025c04a8e37081e1fdc05bc0b70d7228748cb849714a614ba05ec08f063100a64c7812701de02fc05e893d0052037c047896301c21cfc1f0857b1f3a403c0408e1d028a117406d40ef817e02f449e802901de23fc49589731c22230c4bf896f06760f2a077c0bf127a00a4048809501de329c4ca8903125a2624209833b1b063f8a077c0bf127a03860498097132a24b47668958817f00a406f80bf05ba0dd43a0808f01c20a5c01a848c81c303bc07081ae81df038405f923f0052037c2008097012207dc0fa83cf19061a5475491a481c302f407083cf0126025c0488cf91906070c59940e18052037c05f82dd011e1a6c1a9918c817f02f41e7837508020fdc04b8091012a35a46388f8f03d635b44ca89630bea403c4ac40bd8052037c05f8741079e02f205fc02901be023c0e48c45080215f408d88a5038a442205ec3750802023c0498097012248840e48429084e33e462b83f70a263f2c16e869b195e457204cc6c10d7a26ba014c12b01721034819812f0132233c0144099881a40cc0978bd70126024404a80d101ca070c62a82d70a2e117c50e80be805302e4095840d206604bc5eb8093012202540148c5518be49f40fa82d7059e35bc71e857918c2316c2358099085640dc3f78c591826313c3b185a112bd02660498091231a315c7e781ab120900a605c81d3017a0034048809500520fb48628c7920e604b46388e1f0dc2318c6288c2b18ed00a601481c7017204ac2069033025e0f6c5eb80e101a6039c91f8099242a431492588df064a02fc90c83b481c3071c05c812b081a40cc0978bd7011e0384077911915e211f402f8055242a461463f8d6f072a38f41f08091211227044508c8681df023c0e380e1081a40cc0978f0517ae14642a38eab082a197c0779185218a3bb402e83ef215e3f3c09890dd231a1cf43a78924825f0f6c5eb808f012e024404a852b18ea150c8dc82cf03860fb448b83451912325c7018c950ec626d44aa8679134504b6048809507a231c2095c0b90392103408a81f30fe2085436f4129826e244a093ce13131d049604b80911eaa)) (q (ReplayFast.packedGroup 6 0x8e01a8b59004600f457b402396b2008c02180271589010e5ac803d8cfa45dc01c402396b60e4c5ac86a90c3a008c00183db026e00d40e98413007a25b45498a5f01ba01ec41688c7067210cc7f68c8f0446080435d854501320f0c3f084010086099c5db80e10a3e07ca021d2451cfe062c663403d88262d64397800307b604dc338803d00f6290454891af000e0f7c41586bb04ce01f201ecb5900060f6c09b833b1482037446386ef1fd900d601a8003080e2d6401e8967074e04fa01ec03d1092000a01ec035026e2d645ad8003004200cc01b803d22860a740f88ac1151e0d8c04182dd01864294344840f16be099c73f914d0cfa204401c878109662cea01ec035007a020c5ac403d96b2000c01e8b5d0ce22d0c5af4035800600d4354861d00460e0c82a829e806b000c0b380de805b10041ba83b907e2487c16d81c301d100762b392ae802b19e401c4013846a00cc010865d08220b4c01688e501e1000e09b91230026000c8b08a23157e00d400a806316b6007400980030b6e183c8b4898c806b004c6048002803b005495c40139efa00740138042800701dc5a88069002a2bcc09b806f16ae2d6c0018a5b06760e341e5826707be2d4a001c035002601a403b8b51026e01bc511801515e62d6c2db89dd1bfa0f844b283ff04fe2f4c05e920304f249545a982a7172e016c0014077806a004c0348b57002a2bcc09b806f12ca288c5ad81470b6e25444ee87a9211201dc5a98333079501a601a8a0c8027293c00a803500262b145b1872b0019004e00a806915f22ac4009800c80d32d6c55f8b59002a04dc006806f00f6371c19d8a5a80bf19ac5a94035804e22545ac40159c263df40138014802719f40094015802a00d4021c14b16a100d67098f7c802b384c00e8f7c8027010c01c400d8726052c57d800d0726052c5b8400d8726052c09b80a101061a143a5800d00260ccc00a803500be0a3c03486bb0da2311c133807f0be200e2034c39302961c1c5b486230c75017e1b186eb08261cbc6af80fb12ea017a01ac393029600343758034802b104c188830d066a2e6c1b18aa1187a2912009c6eb08261a141c9814b0e5e43f400385d3105a22cc4108de500260c6c1ce839b23ca0d842ce8aa117e22a2a009c54508261cbc36788970f7e1fb443c867f0b8e170400a820b02c6004c1b582951c8100561cd839f06d20a52006c393029604dc050841301061cbc03490fd000e174c415882d1052204c45988211bd6379400a86c501260324105800c8127281c2f7868d151d0036209872f06c6460c72c91e5019249a43c0824d030e012c08c800c802b0e4c0a5813700d2174c41688b31bca2084415881310521cbc00386bb21fa028420980830e9628cc4cd8b87002a48a41b185b7230604e48f280c914da1e0413582690636082c006c7c1001901a6050841301061a140498de51bda16bc76088af0dde0c44100854501f6207403486ce81270e4c0a5813708261cbc049809500da1bbc19d894f140229144658e591062077c2194095812600941c9814b026e028420980830d0a1cbc3a5899b170e0054536862306c60cd419c805f051e025435d8713169617043c087f301b502561c9814b026e020c342872f0826266c19a80a10e9600541b1833900be0a3c51985b713ea311c13386890469024e04186ad0e961dcc7ee4069904e21d4049809500d20e6a050c3930c8a052c33a80a1007100d601a8b6c814319c4050832116d902867b684890cba0e940458f3a80ff0e2c0a58e1480f3116c041406d9022204c6f5882b257e1d9a02fcb9b1abe220c2a286cf040221d403f405b89de1a4202bc4d90073016c58b80391e42043a01cc10f00f242645758b1f00f2043c55b8039143204dc03785b72112273201cc94b156e104c08780790e7a015c09b806f00da04548078f9d1e4e397c528814501ea017c22e8b1b0072254482a8b1480db2adc09b806f06c601b40e9894700f2015c58880a11026032c8a686e916290286209881f105623147208e53014210c46478fed063603ec2fc80c081972adc209813700de0d8c03c8813019639442f98c25165101b655b841300f2043c219882b105a204c410813700de0d8c72c914d1bde390409a8267051e032c807806d1629032e087915114a2001484480f9162101e658b805b963e016c03c8057021e1db44499029080200244fe405b80b601e658d866b00f1016e02d8057021e4584814840100122ad202dc05b059a2c540658611026e1cc48cd8a7f22a20d8c40b88110efe22042ba8ebf0955016e1668b15026e0b843358b1b02363fb4462881322a2016a08dc137021e0b3458a866b16361db420980570d761c1419984311056204c15241118e32208a02bc10f00ae2c6c3af903280af04dc02b875b0249015e02b811b00ae29ec088805714fe2a1c3c2833b0d7228fa08dc6ab1531015e08d86b9024e29540888aef0eb604a458d80571e0a286a094c75f2066043a093c1110eb6049c0948125155d04a608881270d622c6c3558aed0d7e184c35c8a4b06c61cd48a88817102222446f5877f0d1647ec2ba85d50a0217cc2f28ae8824f043c3af812720662c6a093c6b914a21d6c1368057071a04947828a0a824b227c087411f879e066208dc6b516290446709810f859a2c5458e813f004e2c7204ec09d013e) (ReplayFast.packedGroup 6 0xdca02fc05b1e4e006a02dc05f0026125402d800680bf002424b80250036017c14e80ad89060a5a02fc0af0036017c38d871f0af621f202fc025059a02bc00d805f0a92117493f8e2f000a397c6ff8035058226b477e8fd3216223ac3138f5302e20704099405f815e006c33186f90dee1d846fa801b094a00947e182651cba44d4128814503de017c6ff817b015902be00d802509e61244276897d00120e4472e829d0176198c37e86f90dee0b146fa80ea815b03ac490401b8036004c056401b815e15ac057876d1e2a0b3400d8393026e30246ff80bd016a279c0378b3f02ba020c05c8b0b0f8e1dbc51a40b995f616dc3b78a26816b012c5a08b7915fa01bc4f485b702ba28a49228f130f7502be70980132292125400d8393015e182406080b7016a406464c82a9017103060578495002602fc00d8413203d02fe586804b160d02e65a0804b169502de38b8c430ae5006e05780b9112a125456a801b016d02e68b080b8817b0f7412940b9859a2b2405b856b009502de44a8aca816b37f4807873f01e902be0098023002a12545b440ad892a0132021c043007d00e626280388157133c01c40a1899a00e204ec4e90071026626b8038812f138401c409589ca00e2049c4d30071023e27380388107170c01c407f893e00e203ec5d10c15000e2f5800280f714440014079839e000a029c1c9000500660238018806300c40294077887641d2007c00f015501c61ff834e80bb02741e9404d8072017433780068013002488d804c80130134003800900db004c02d406989ea10dc01c4065820600e200dc66f003500ae0328137005501960048625009900ae01580090099014e01b805280570b34359840d000a12a405c80090c0a00ac90385bf022e0e3a031cc250005001e0038b6e80bf001c4f7405d800e2dda02dc007170101360038f7c809719bc01c40458bce000a021c57d000501064078038807f1794001403d9cee000a016c7f10005009e7c48e52803f212416982732429007626e84f70071001e0098027000d006e01c8013826e004c00d902302a6384c73a857f1cfa00b47b282968027006c73a871b0eae006c1f0801b1cea1c6c911801b204639d438d871f250e01742c082190a3a12240288e1300263db43bb8ee30afe15d409a8e7d0006194c50e8c0f0a5a3cec796875d1c2200741578baf20b2090c5dd806f11c60d8c72c88110ed61dfc318908a803b26a416083051699006e73e801f007a12245eb80af23aa10040098595205e1c7c2c0803f0036010405c80df003a030c07783d310fe23ba020d1d5080207dc87080c305ba185201fc4890b2a1c8c8178bd7015e1004387849b016a234c2b390e103ea070c62e824705b6019201ec489003e2f5c8ea8e7d109200b60a9848917ae02bc8ea8401002600dc01690e1003a030c16e80ef10fe03b2016c401017207ac07780de803f39f47be84891cfa004c09f80831f0e422a009c0270026122400f804123aa0074057802c803f004c09b8489003e00fc021401f891201048ea808b079a408c88e814f046a163c01e829b0dc626f459285db020e303c2858f25003e1a7a021c8951ef9004e244804123aa225409b8f6d06ea01147ee801300e2010c05c82830ee5010e09b8f6d091201048ea8375008a004c03888951fba359c02187728027122438790350025011644a8e7d01be3df2021c04d0751010673e8041112a1d6c7828f7c80831d6c42886b51cfa3c14845403d891202242b684fe801b1e0c2a491b6800f0b3409f8007001a2bea01ad1950b0900365b88ac9026e104c0378363001a426c01a8ec11c92319445788b9030600f2006c007026e2b24037800d0302397c07b8035115e22e401ecdeb103a392473f804b06c61cbc93488311d8237b420985af19de025c2e98e410a8a0c44100864d052203ec04780bf14c900d67358914800f07c401c919b2531000e0038e1315e604dc0378007007a00d45ff8002807b001c0208b5b007a104c39a8363006a000c02d80430089016e0038b5b007a104c1b1803521fa489c441833304ce0a3c1f082be808b000c72f8007211216a2021c6110c8a18bc3b68e5f1cba15d45c88768807b00d401e800707a21f2c001403d808200d400383e11812384401e404196a2000c76c8035806a0b345a8403d8c5e1eaa01ac03504da2d6c01e8b57071a2afc00383cf1c22017a01ec0070082000a01aca5b00060014003889512c22ce40018a5b081a2d6c01a842d157e051c1b1815d1ca6394440f825f1042005c2fd8813119620b472c8fed086210cc09a80b7044606442cb84bd1bfe33aa01acb5b006a000c01e868501bd00f64f1803d0e56277a01ec035137609b40038003080240cc4f2838d0cd619e44e189e100721d041ba83cf0546188c39692aa806b2374003800316b602e4747803513c63bb463f833304ce460c05689c2806b001c0018e8f13ca1ae41ed89df01721a1433c8a1d0071008e3398038800f000c003919d16a22d6409f802716b1001e5ac808316b2008c003885116bd001e5ac8023026e00d401386770ce22bd45608a8f16b62d7439783630826188c01e8a5d067646bc0228007105a20a414786bb116620846f587130e9a1ccc59d403d96b2009c01a8079004604dc01a8b5904ce19dc57a8b5b16b21ca4013867715822a3c209806d2299))) (q (q (ReplayFast.packedGroup 6 0x3440698033011a02cc94182dd01bd032e065803700820014067c02500c9032e00280d5006e12e403c87e880db01b48ab40b780da02da057c06d015d02fe03680be818b01b406240c980da105a035c06d00d5031e036910c814701b405140c380da048203ac06d00e9030603682d8800f495c00340bd80da0f62038c06d00e102ee036834c817301b437d40b580da310a059c06d15cd02c64618006815b01b454640a980da3822053c895000d027e0369270813b48ec003409b80da1c5a04bc06d120902465df8006811b01b481b408b8eb2001a042c751000d020e3a7800681031d0400340798e7a001a039c76d000d019e0368afc80bf01b457d405b80da0d7a024c06d0485011e3ab8006808b01b45804015808e0ba43f587ed0fca203413880151d7500fe03688be805b0f84003401f8186033a00cc06d1f55003e00388c324ae01b40038e110116395c74a90eb01ce03540728925001e295c1af4003808a000c2a88fa88003001c036804924ae016c00f803f01120004482910d18ba08dc0164001800e0004024803f010a495c02d801f026e014c01e807902b10006003800124ae016c00f802c8003001c68a805f007e495c02d801f00323ea43068d8d03f2086c10f8cfb19aa04740df87d10f9a05843ed8001056235dc0ec80c680bf001c44a806d00b6006462183d91b1900fe003804924ae016c00f800724ae38443ab84fd05961c6c875803e80b7001c0249257245a022c7088e57112a1c6c74a82cb21d60354072803f1d86003c02d81e721a901463ad8782809336a402480931b3d012603f803b9c22001a00fc019009a007a00cc007003230640c092570076012466a818d1b510126003889517b100ee00c8c1900a2345200cc007003234540c08da90316064466a8cbd000a22549334019800e2254036818104863f9466a801903da32f40c38da8803301b4003818124e208546d58fe519aa0424642801900760124023808d1b2e34c492b84ef055a36a47088d9f000216743258b40803301b46428fe519aa019c0c092710426363410a8dab120a04248868c5d19f607e412181d300e6000415682b11a6235dc07f805f1e220064187879f10161e646d68d6b0dd6024432a865b1ade372a039c06d000e060493882131b1a08546d58fe519aa0e644618da91c22167432a8a7524ae2af2028c1951b5100ae0028b99005500c600280250061010e00380431812001c0368043000a2d2409b806f160a27c4028916115a605743e39033080228c2021c13717060204144806d14622c145c1804300e6001a021c06d0486010a040c01516e101fe0028691151101ce844802316f1010e036800700de0014937804300a227c409d8b4916f22e0c4cb80731032204c3c3882b032e1cdc0ae8a6b15a62f4c08f4073800e265c8568ad300e6047a028c9f101062d22021c00500fe01b4002926f0c8a020404d8051012e2f740478d230a32452480c85ef0085025e6ff80951a4501460288d1f012e2f7204dc07f1a49020600280b280ff01fc5a4407d879e001a03dcdff021a3122036ce13000d018600a875280b3479c2ca404f99b636cc2ce8db0809b261c4f840358c9e029c4d04031800e1d4439e80648057388c021401f80b236aa005c0e31cc10026711800d0a4d001e0058008800b001400480051f92001a002d00f0af6020432e858f003e1cfc01880f5026e39b40098fc91c2600ac2dc8b891e6e056406b80e301a20394002829706be02347a08035120100ae32e857b0102163c00f873f006203d473680131f92155471f802b0ea21d6c3ae804d000a0a5c7a98035053a42547e985a31ee21b94388851f00f607cc10a807c809b1cfc3a8875d0cba007c01880f50aaa00ac2bd8081026e384c082804d04424422026c75d239100c639f8e6d211201341ff8141029e15ec72e8013026e1cfc709801f00621ae48e590a302da013c139909505fe41cc3e1404d809a15ec09b8fc90e7e429c030875b211239b41f081411cba004c01890a32396013c0d082bc809b429c39f875d1cda15ec72e81371c2605040a7801f185a18b48398031009e42543e1402b8136027c06b87fa803f3f2444a80070011002e16680078026001c7828bd70ee6007c00580df009a02c48528fb505ba143c42f871b0e4615ec66090f2800f001c5a1806c80173d94352800b01bd007e015801e80b7016c6d3402b9bf21db4015401f80261ae4851801e81330274691809917c10276055809d17b9017e6428d7705d234c202dcdab0bb233ea012c495015a016c02f84970152006c39e80bb004a49fc2768f271cca00144248ba300c22402056c05f092e02a400d80251ba6016c02f84970152006c39e80250cca097405640a98036016c39e80250af6378c93f87e880bf004c02f854b092e016c00d873d004a3c9c8a485190c1a01f424187fb0af602d202fc49700b6006c39e802500be117493f92570af63c9c80782a11c0245247ae81a31e6d017e02d801b00be384c7938c4a80bf02a402d801b0e7a017c02d90890035017e453805f015d02a602d8a2b0152016c00d873d017600b428c80b8817748b46ff40b9817602e404c8d210bb233d205ccbc90bb22f7a054c05f0a42452424b80b9250600cc09180a881772f9404c8d268173017c8a48ed10a32406401f40b580f23362057ca8d002a) (ReplayFast.packedGroup 5 0x1d6c8a4800d21461fa442480250b1e1c8c768808c801f0014032865d00360102003c073000a003c00580c1000e0192000c2b30001008e0d680008043020c000401f8576000200cc2b90001005e002800f1c5a033a007c00100fa01e4042800b003201243ae80a3003e2122005c02d0001001e02490e91c5a02ea001c75b1d9d000600980a7000200ec0338023001500060588007000602dc0004007800a000c000803b1ba200a4003810b0126264a003c0030002044c058800f0562022c04e875b135a2fb42a380170162000c000914900763744079817f000d005e6ff8458801f000c000800b0052008401d80b122923b0c4ab892100c1002e00180010162452405b800b0076001403f8c99159e000c00080b12292406400784130085003e05882a91689002e010803b016202fa001c005004202c4005800300be19ac0224003814e00bc2ad800f006e04dc0588021008e002c38d803500de022c3ae800315922cfc5b683630de6009a001c0b10cd62e0c567813700de02c4010803506c616dc3358b45145a057493d801719a6014c001403593ce19ac4f6400b806e00bc045875d0162029c2ad800f005200ec5ba8039006a01ac00586ed1b2500e600b92650192344201ac0b1007600bc0538b75168200dc045875b0dda013c01a82a9016a3cf201bc0a7007601d401b840f005e011c38e808b0eba029c01d80b107e2378401c84ef1e920b14179803e8073029c01d8de101161d6c2ad8021016204dc89484fd011200e45e5864f0656030c237805b057d00e66f08d6f179500de81580468017002c818402f812a00ec017869101563682017c0a7007600bc6cc80391b4212fc8268557016a35e4021402f814e00ec02b80a11b2a12fc05a80a11b2a155c2aa8d870085006604d80188053029c045875b0eba011c38e8029005e1c6c01d90ef07e2083c6f082f30352027a003c0a7000e00ec0668bcb00e900be04d80b521a201dc03888ab018900a6023871901161d6c05380370052026c05a90d1227a01b2014c02f008e1c74045875d014e001c010803b01620fc41f98de1209e083c01e82bf007e00a201ec1b3100d00de01780470e321c6c045875b014e00ec05880b905a206a4162402f812e00ec06380a7016202a4023871d00922494084801918ba487a010c08b0eb60444023401f806e00bc010801e8067032c09b8033007a021c019800501aa03443068062806700cc35c875f0eb6021404080b280670354065810d006e040429580a500660ae415986888067035401b80cb021a040429580a5004200bc0198dcf01aa034c01d86e700b9021e0438218816700dc010802f237a)) (q (ReplayFast.packedGroup 3 0x3f468340159a120c3412680151269004602582cd0159002e009800f001203540058cb100b1003e0098009000600c42c7400d8012163c2c88013002d00260018090800f3c14001c01300e61d6c005800321d2002403d80068013002c00190e9000a0142003c003001643a415a80a700e601a46588055013600cc6f1875d0eb61974295837f2391000e00680a7000a002c5098007026e1d743ad865d0012125c0018bbd00563d643c180b5001e12f400891c8801f013405e8dbf184e023c6de4003801a01cc3ad90a3001e000c0058007004202643f48849015d0026039875b00120072006c0a7001e00143ae802100e6) (ReplayFast.packedGroup 2 0xc000807901090006004800f0002008c2c840018026003c002801f0001001600480d88003004c003800100220322000c00f002600648748005001612fc00680171a02343c6918c690002005200bc00f002600648748005001612fc00680ab18ce33fc68686f30002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28938 : (runProg 6 (evenMask 217) (s28938,get4 s28938 0) p28938).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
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
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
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
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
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
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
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
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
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
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h48 h52 h64 h84 h93 h102 h106 h108 h112 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u46 Z2348 46)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s28938 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3528,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u7 Z714 7),Z4931,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u126 (R u93 Z1536 93) 126),Z6820,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,Z2438⟩,⟨⟨(R u84 Z179 84),Z3780,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u84 Z904 84),(R (R Z5345 u48 48) u112 112),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1741,(R Z6992 u28 28),Z1741,Z1741⟩,(R u52 (R Z2691 u20 20) 52)⟩,⟨⟨(R u71 Z361 71),(R (R Z4226 u48 48) u112 112),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1125,(R (R Z5635 u48 48) u112 112),Z1125,Z1125⟩,⟨Z1871,Z7406,Z1871,Z1871⟩,Z2924⟩,⟨⟨Z546,(R (R Z4656 u48 48) u112 112),Z546,Z546⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5850 u48 48) u112 112),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z7717,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,Z3328⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3575,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u71 Z751 71),(R Z5028 u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u93 Z1582 93),Z6849,(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u121 Z2542 121)⟩,⟨⟨Z247,Z3830,Z247,Z247⟩,⟨(R u84 Z950 84),Z5403,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1779,Z7044,Z1779,Z1779⟩,(R Z2769 u125 125)⟩,⟨⟨(R u65 Z415 65),Z4296,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1161 71),Z5693,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u102 Z1962 102),Z7468,(R u102 Z1962 102),(R u102 Z1962 102)⟩,(R u121 Z2962 121)⟩,⟨⟨Z574,Z4688,Z574,Z574⟩,⟨(R Z1365 u28 28),(R Z5872 u127 127),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2207,(R (R Z7750 u28 28) u108 108),Z2207,Z2207⟩,Z3378⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3644,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z806 u112 112),Z5200,(R Z806 u112 112),(R Z806 u112 112)⟩,⟨Z1649,(R Z6878 u108 108),Z1649,Z1649⟩,(R Z2611 u122 122)⟩,⟨⟨(R u7 Z308 7),Z3880,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5482,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1817,Z7173,Z1817,Z1817⟩,Z2830⟩,⟨⟨(R u106 Z470 106),Z4452,(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R Z1207 u20 20),(R (R Z5797 u48 48) u112 112),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u7 Z1995 7),Z7587,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u121 Z3048 121)⟩,⟨⟨Z626,(R (R Z4792 u48 48) u112 112),Z626,Z626⟩,⟨(R u84 Z1422 84),Z6757,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2250,Z7797,Z2250,Z2250⟩,Z3427⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3719,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u65 Z854 65),(R (R Z5292 u48 48) u112 112),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1694 65),Z6931,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R Z2661 u116 116)⟩,⟨⟨(R u71 Z329 71),(R (R Z4023 u48 48) u112 112),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1076,Z5504,Z1076,Z1076⟩,⟨Z1833,Z7262,Z1833,Z1833⟩,(R Z2873 u127 127)⟩,⟨⟨Z514,(R (R Z4621 u48 48) u112 112),Z514,Z514⟩,⟨Z1235,Z5829,Z1235,Z1235⟩,⟨(R (R Z2054 u38 38) u48 48),Z7622,(R (R Z2054 u38 38) u48 48),(R (R Z2054 u38 38) u48 48)⟩,(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126)⟩,⟨⟨(R u46 Z667 46),Z4878,(R u46 Z667 46),(R u46 Z667 46)⟩,⟨(R u84 Z1440 84),Z6788,(R u84 Z1440 84),(R u84 Z1440 84)⟩,Z2336,Z3472⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3545,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u7 Z722 7),Z4949,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u126 Z1544 126),(R Z6829 u28 28),(R u126 Z1544 126),(R u126 Z1544 126)⟩,(R (R Z2450 u112 112) u127 127)⟩,⟨⟨(R u84 Z186 84),Z3800,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z908,(R (R Z5383 u48 48) u112 112),Z908,Z908⟩,⟨(R u106 (R u102 Z1749 102) 106),Z7003,(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,Z2735⟩,⟨⟨(R u71 Z365 71),Z4236,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1129,Z5641,Z1129,Z1129⟩,⟨(R u102 Z1899 102),Z7418,(R u102 Z1899 102),(R u102 Z1899 102)⟩,Z2928⟩,⟨⟨Z551,(R (R Z4663 u48 48) u112 112),Z551,Z551⟩,⟨Z1326,Z5855,Z1326,Z1326⟩,⟨(R u121 Z2126 121),(R Z7734 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3614,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z779,(R (R Z5037 u48 48) u112 112),Z779,Z779⟩,⟨(R u93 Z1591 93),Z6855,(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u121 Z2550 121)⟩,⟨⟨(R Z271 u38 38),Z3840,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R u84 Z997 84),Z5410,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1791,Z7059,Z1791,Z1791⟩,(R u126 Z2803 126)⟩,⟨⟨(R u65 Z424 65),Z4323,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1169 71),Z5699,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R u102 Z1972 102) u110 110),(R Z7483 u108 108),(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,(R u57 Z3019 57)⟩,⟨⟨Z583,Z4704,Z583,Z583⟩,⟨Z1374,Z6724,Z1374,Z1374⟩,⟨Z2214,(R (R Z7759 u28 28) u108 108),Z2214,Z2214⟩,Z3385⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3651,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z810 u112 112),Z5219,(R Z810 u112 112),(R Z810 u112 112)⟩,⟨Z1655,Z6889,Z1655,Z1655⟩,(R u52 Z2620 52)⟩,⟨⟨(R u7 Z316 7),Z3884,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1023,(R (R Z5488 u48 48) u112 112),Z1023,Z1023⟩,⟨(R u52 Z1821 52),Z7195,(R u52 Z1821 52),(R u52 Z1821 52)⟩,Z2839⟩,⟨⟨Z477,(R (R Z4486 u48 48) u112 112),Z477,Z477⟩,⟨(R u84 Z1213 84),(R (R (R Z5801 u48 48) u112 112) u127 127),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u71 Z2010 71),(R Z7591 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R Z3069 u127 127)⟩,⟨⟨(R u93 Z635 93),Z4836,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨Z1426,Z6764,Z1426,Z1426⟩,⟨(R (R Z2264 u42 42) u48 48),(R Z7808 u108 108),(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,Z3434⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3729,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z869,(R (R Z5296 u48 48) u112 112),Z869,Z869⟩,⟨(R u65 Z1701 65),Z6941,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2665⟩,⟨⟨(R u71 Z333 71),Z4064,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1088,Z5590,Z1088,Z1088⟩,⟨(R u52 Z1837 52),Z7275,(R u52 Z1837 52),(R u52 Z1837 52)⟩,(R Z2877 u127 127)⟩,⟨⟨Z522,Z4632,Z522,Z522⟩,⟨(R u57 Z1250 57),(R (R Z5838 u48 48) u112 112),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u102 Z2059 102),(R Z7646 u28 28),(R u102 Z2059 102),(R u102 Z2059 102)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨Z680,(R (R Z4884 u48 48) u112 112),Z680,Z680⟩,⟨(R u93 Z1484 93),Z6797,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R (R Z2345 u110 110) u125 125),Z3498⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3563,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u71 Z736 71),(R (R Z4984 u48 48) u112 112),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1559,(R Z6839 u28 28),Z1559,Z1559⟩,(R u57 Z2509 57)⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3806,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z932,Z5392,Z932,Z932⟩,⟨(R u106 Z1753 106),(R Z7018 u108 108),(R u106 Z1753 106),(R u106 Z1753 106)⟩,(R (R Z2744 u54 54) u61 61)⟩,⟨⟨(R u71 Z369 71),Z4255,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u7 Z1139 7),(R (R Z5673 u48 48) u112 112),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u102 Z1905 102),(R Z7444 u28 28),(R u102 Z1905 102),(R u102 Z1905 102)⟩,(R u57 Z2941 57)⟩,⟨⟨Z559,(R (R Z4668 u48 48) u112 112),Z559,Z559⟩,⟨(R Z1339 u122 122),(R Z5861 u127 127),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),(R Z7738 u28 28),(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122)⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3619,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z784 u48 48),(R (R (R Z5041 u48 48) u112 112) u127 127),(R Z784 u48 48),(R Z784 u48 48)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6863,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R u52 Z2564 52)⟩,⟨⟨(R u102 Z289 102),Z3859,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u84 Z1002 84),Z5435,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1797,Z7070,Z1797,Z1797⟩,(R u126 (R u102 Z2812 102) 126)⟩,⟨⟨(R u65 Z431 65),Z4352,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1175 71),(R Z5704 u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1977,(R Z7526 u28 28),Z1977,Z1977⟩,(R u57 Z3029 57)⟩,⟨⟨(R Z595 u108 108),Z4723,(R Z595 u108 108),(R Z595 u108 108)⟩,⟨Z1386,Z6733,Z1386,Z1386⟩,⟨Z2233,(R (R Z7765 u28 28) u108 108),Z2233,Z2233⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3666,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u1 Z823 1),(R (R Z5251 u48 48) u112 112),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1659,Z6905,Z1659,Z1659⟩,Z2651⟩,⟨⟨(R u71 Z320 71),Z3984,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1053,(R (R Z5492 u48 48) u112 112),Z1053,Z1053⟩,⟨Z1825,Z7220,Z1825,Z1825⟩,Z2852⟩,⟨⟨(R u106 Z482 106),Z4498,(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R u84 Z1221 84),(R (R Z5817 u48 48) u112 112),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u71 Z2018 71),(R Z7596 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R (R (R Z3118 u108 108) u116 116) u122 122)⟩,⟨⟨Z647,Z4847,Z647,Z647⟩,⟨Z1430,(R Z6769 u28 28),Z1430,Z1430⟩,⟨Z2295,Z7822,Z2295,Z2295⟩,Z3445⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3746,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z887 u20 20),Z5304,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1712,(R Z6972 u28 28),Z1712,Z1712⟩,(R u52 Z2671 52)⟩,⟨⟨(R u7 Z337 7),Z4100,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z5618 u48 48) u112 112),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1851,Z7295,Z1851,Z1851⟩,Z2888⟩,⟨⟨Z532,Z4644,Z532,Z532⟩,⟨(R u121 Z1270 121),(R (R (R Z5842 u48 48) u112 112) u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2075,Z7677,Z2075,Z2075⟩,(R u126 Z3305 126)⟩,⟨⟨(R Z701 u110 110),(R (R (R Z4888 u48 48) u112 112) u127 127),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R (R u93 Z1495 93) u125 125),Z6806,(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,(R (R u46 (R (R Z2370 u38 38) u42 42) 46) u48 48),Z3505⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3569,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u71 Z745 71),(R (R Z4995 u48 48) u112 112),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1571,(R Z6843 u28 28),Z1571,Z1571⟩,(R u57 Z2524 57)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3823,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z944 84),(R (R Z5399 u48 48) u112 112),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u102 Z1757 102),Z7037,(R u102 Z1757 102),(R u102 Z1757 102)⟩,Z2761⟩,⟨⟨(R u1 Z389 1),Z4267,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1146 7),(R (R Z5689 u48 48) u112 112),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u102 Z1951 102),(R Z7450 u28 28),(R u102 Z1951 102),(R u102 Z1951 102)⟩,(R u121 Z2955 121)⟩,⟨⟨(R Z570 u28 28),Z4676,(R Z570 u28 28),(R Z570 u28 28)⟩,⟨Z1358,(R Z5867 u127 127),Z1358,Z1358⟩,⟨Z2189,(R (R Z7744 u28 28) u108 108),Z2189,Z2189⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3635,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z796,Z5049,Z796,Z796⟩,⟨Z1638,Z6868,Z1638,Z1638⟩,Z2605⟩,⟨⟨(R u102 Z293 102),Z3864,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u84 Z1010 84),Z5449,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1813,(R Z7078 u108 108),Z1813,Z1813⟩,(R u126 (R u102 Z2818 102) 126)⟩,⟨⟨Z446,Z4439,Z446,Z446⟩,⟨Z1196,(R (R Z5789 u48 48) u112 112),Z1196,Z1196⟩,⟨(R u7 Z1987 7),(R Z7548 u108 108),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u57 Z3033 57)⟩,⟨⟨Z599,(R (R Z4744 u48 48) u112 112),Z599,Z599⟩,⟨Z1391,Z6749,Z1391,Z1391⟩,⟨(R Z2238 u108 108),Z7779,(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3420⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3692,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u65 Z847 65),Z5282,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u1 Z1677 1),Z6923,(R u1 Z1677 1),(R u1 Z1677 1)⟩,Z2657⟩,⟨⟨(R u71 Z325 71),Z4000,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u93 Z1060 93),(R Z5498 u127 127),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨Z1829,(R Z7254 u28 28),Z1829,Z1829⟩,Z2858⟩,⟨⟨Z487,(R (R Z4595 u48 48) u112 112),Z487,Z487⟩,⟨(R u84 Z1225 84),(R (R Z5821 u48 48) u112 112),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u71 Z2023 71),Z7612,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R (R (R Z3123 u108 108) u116 116) u122 122)⟩,⟨⟨(R u46 Z656 46),Z4874,(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R u84 Z1435 84),Z6779,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2310,Z7834,Z2310,Z2310⟩,Z3454⟩⟩,⟨⟨⟨Z163,Z3763,Z163,Z163⟩,⟨Z897,(R Z5312 u127 127),Z897,Z897⟩,⟨(R Z1736 u42 42),Z6979,(R Z1736 u42 42),(R Z1736 u42 42)⟩,(R u52 Z2678 52)⟩,⟨⟨(R u7 Z341 7),Z4191,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1114,Z5630,Z1114,Z1114⟩,⟨(R Z1867 u116 116),(R Z7356 u28 28),(R Z1867 u116 116),(R Z1867 u116 116)⟩,Z2912⟩,⟨⟨Z541,(R (R Z4651 u48 48) u112 112),Z541,Z541⟩,⟨(R u121 Z1277 121),(R (R (R Z5846 u48 48) u112 112) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 Z2097 57),(R (R Z7693 u28 28) u108 108),(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3321⟩,⟨⟨Z705,Z4901,Z705,Z705⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z6814 u108 108),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,Z2418,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3530,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u7 Z716 7),Z4934,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u126 Z1539 126),Z6822,(R u126 Z1539 126),(R u126 Z1539 126)⟩,Z2440⟩,⟨⟨(R u84 Z181 84),Z3783,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z905 84),(R (R Z5356 u48 48) u112 112),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u106 (R u102 Z1743 102) 106),(R Z6995 u28 28),(R u106 (R u102 Z1743 102) 106),(R u106 (R u102 Z1743 102) 106)⟩,(R u52 (R Z2692 u20 20) 52)⟩,⟨⟨(R u71 Z362 71),(R (R Z4227 u48 48) u112 112),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1126,(R (R Z5636 u48 48) u112 112),Z1126,Z1126⟩,⟨(R Z1893 u38 38),(R Z7407 u108 108),(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R Z2925 u116 116)⟩,⟨⟨Z547,(R (R Z4658 u48 48) u112 112),Z547,Z547⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z5851 u48 48) u112 112) u127 127),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2121 121),Z7724,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3333⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3579,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z758,(R (R Z5029 u48 48) u112 112),Z758,Z758⟩,⟨Z1584,Z6850,Z1584,Z1584⟩,(R u121 Z2544 121)⟩,⟨⟨Z268,Z3833,Z268,Z268⟩,⟨(R u84 Z952 84),Z5405,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1787,(R Z7049 u108 108),Z1787,Z1787⟩,(R Z2770 u125 125)⟩,⟨⟨(R u65 Z418 65),Z4303,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1163 71),Z5695,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u102 Z1963 102),Z7469,(R u102 Z1963 102),(R u102 Z1963 102)⟩,(R u121 Z2963 121)⟩,⟨⟨Z575,(R Z4691 u127 127),Z575,Z575⟩,⟨(R Z1366 u28 28),Z6717,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2210,(R Z7751 u28 28),Z2210,Z2210⟩,Z3380⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3645,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z807 u112 112),(R (R Z5201 u48 48) u112 112),(R Z807 u112 112),(R Z807 u112 112)⟩,⟨Z1652,(R Z6880 u108 108),Z1652,Z1652⟩,(R (R Z2612 u116 116) u122 122)⟩,⟨⟨(R u7 Z309 7),Z3881,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5483,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1818,Z7179,Z1818,Z1818⟩,Z2832⟩,⟨⟨Z472,Z4459,Z472,Z472⟩,⟨(R Z1208 u20 20),(R (R Z5798 u48 48) u112 112),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R u7 Z1996 7),(R Z7588 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u121 Z3058 121)⟩,⟨⟨(R u93 Z628 93),Z4805,(R u93 Z628 93),(R u93 Z628 93)⟩,⟨Z1423,Z6758,Z1423,Z1423⟩,⟨Z2251,Z7798,Z2251,Z2251⟩,Z3428⟩⟩,⟨⟨⟨Z88,Z3722,Z88,Z88⟩,⟨(R u65 Z856 65),(R (R Z5293 u48 48) u112 112),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1695 65),Z6934,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R Z2662 u116 116)⟩,⟨⟨(R u71 Z330 71),(R (R Z4024 u48 48) u112 112),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1077,Z5506,Z1077,Z1077⟩,⟨(R u52 Z1834 52),Z7265,(R u52 Z1834 52),(R u52 Z1834 52)⟩,Z2874⟩,⟨⟨Z515,(R (R Z4623 u48 48) u112 112),Z515,Z515⟩,⟨(R u57 Z1239 57),Z5835,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2055 u48 48),(R Z7627 u108 108),(R Z2055 u48 48),(R Z2055 u48 48)⟩,Z3231⟩,⟨⟨(R u46 Z670 46),Z4879,(R u46 Z670 46),(R u46 Z670 46)⟩,⟨Z1443,(R Z6789 u108 108),Z1443,Z1443⟩,Z2339,Z3475⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3546,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u7 Z723 7),Z4954,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u126 Z1545 126),Z6832,(R u126 Z1545 126),(R u126 Z1545 126)⟩,(R (R Z2451 u112 112) u127 127)⟩,⟨⟨(R u84 Z187 84),Z3801,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z909,Z5384,Z909,Z909⟩,⟨(R u102 Z1750 102),Z7009,(R u102 Z1750 102),(R u102 Z1750 102)⟩,(R (R Z2740 u54 54) u61 61)⟩,⟨⟨(R u71 Z366 71),Z4243,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1132 7),(R Z5642 u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u102 Z1900 102),Z7427,(R u102 Z1900 102),(R u102 Z1900 102)⟩,(R Z2929 u116 116)⟩,⟨⟨Z553,(R (R Z4664 u48 48) u112 112),Z553,Z553⟩,⟨Z1328,(R Z5856 u127 127),Z1328,Z1328⟩,⟨(R u121 Z2128 121),(R Z7735 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3341⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3615,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z780 u48 48),(R (R Z5038 u48 48) u112 112),(R Z780 u48 48),(R Z780 u48 48)⟩,⟨(R Z1604 u127 127),Z6856,(R Z1604 u127 127),(R Z1604 u127 127)⟩,(R u121 Z2551 121)⟩,⟨⟨(R u102 Z286 102),Z3841,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u84 Z998 84),Z5415,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1792,Z7061,Z1792,Z1792⟩,(R u126 (R u102 Z2806 102) 126)⟩,⟨⟨(R u65 Z427 65),Z4339,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1171 71),Z5700,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R u102 Z1974 102) u110 110),(R Z7491 u28 28),(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,(R u57 Z3020 57)⟩,⟨⟨Z584,(R Z4708 u127 127),Z584,Z584⟩,⟨Z1378,(R Z6727 u108 108),Z1378,Z1378⟩,⟨Z2226,(R Z7760 u28 28),Z2226,Z2226⟩,Z3386⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3661,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z811,Z5235,Z811,Z811⟩,⟨Z1656,Z6892,Z1656,Z1656⟩,(R u52 Z2623 52)⟩,⟨⟨(R u7 Z317 7),Z3886,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1044 u29 29),(R (R Z5489 u48 48) u112 112),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1822,(R Z7198 u108 108),Z1822,Z1822⟩,Z2840⟩,⟨⟨Z478,(R (R Z4488 u48 48) u112 112),Z478,Z478⟩,⟨(R u84 Z1215 84),Z5804,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u71 Z2012 71),(R Z7592 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3071⟩,⟨⟨(R u93 Z637 93),Z4840,(R u93 Z637 93),(R u93 Z637 93)⟩,⟨Z1427,Z6765,Z1427,Z1427⟩,⟨(R Z2266 u42 42),Z7818,(R Z2266 u42 42),(R Z2266 u42 42)⟩,Z3437⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3732,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z881,(R (R (R Z5297 u48 48) u112 112) u127 127),Z881,Z881⟩,⟨(R u65 Z1703 65),(R Z6961 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u52 Z2667 52)⟩,⟨⟨Z334,Z4072,Z334,Z334⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5591 u48 48) u112 112),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u52 Z1838 52),(R Z7283 u108 108),(R u52 Z1838 52),(R u52 Z1838 52)⟩,Z2878⟩,⟨⟨Z525,Z4636,Z525,Z525⟩,⟨(R u57 Z1251 57),(R (R Z5839 u48 48) u112 112),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u102 Z2068 102),(R Z7647 u28 28),(R u102 Z2068 102),(R u102 Z2068 102)⟩,(R Z3237 u61 61)⟩,⟨⟨Z683,(R (R Z4885 u48 48) u112 112),Z683,Z683⟩,⟨(R u93 Z1485 93),Z6799,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R (R Z2346 u110 110) u125 125),Z3500⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3564,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u71 Z739 71),Z4985,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1560,(R Z6840 u28 28),Z1560,Z1560⟩,(R u57 Z2512 57)⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3808,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z938 u20 20),Z5394,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1754,Z7021,Z1754,Z1754⟩,Z2746⟩,⟨⟨(R u71 Z370 71),Z4263,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u7 Z1141 7),(R (R Z5680 u48 48) u112 112),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1911,(R Z7446 u28 28),Z1911,Z1911⟩,(R u57 Z2946 57)⟩,⟨⟨Z561,(R (R (R Z4670 u48 48) u112 112) u127 127),Z561,Z561⟩,⟨Z1341,(R Z5862 u127 127),Z1341,Z1341⟩,⟨(R (R (R u106 Z2186 106) u108 108) u122 122),(R Z7740 u28 28),(R (R (R u106 Z2186 106) u108 108) u122 122),(R (R (R u106 Z2186 106) u108 108) u122 122)⟩,Z3355⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3620,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z785,Z5044,Z785,Z785⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6864,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R u52 Z2576 52)⟩,⟨⟨Z290,Z3860,Z290,Z290⟩,⟨(R u84 Z1004 84),(R (R Z5436 u48 48) u112 112),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1799,(R Z7072 u28 28),Z1799,Z1799⟩,(R u126 Z2813 126)⟩,⟨⟨Z436,Z4359,Z436,Z436⟩,⟨Z1182,Z5705,Z1182,Z1182⟩,⟨(R u7 Z1981 7),(R Z7528 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u57 Z3030 57)⟩,⟨⟨(R Z596 u108 108),Z4724,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1388,Z6741,Z1388,Z1388⟩,⟨Z2234,(R Z7767 u28 28),Z2234,Z2234⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3689,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u65 Z840 65),Z5253,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u1 Z1663 1),Z6910,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2652⟩,⟨⟨(R u71 Z321 71),Z3990,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u93 Z1054 93),(R (R (R Z5493 u48 48) u112 112) u127 127),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u52 Z1826 52),(R Z7248 u28 28),(R u52 Z1826 52),(R u52 Z1826 52)⟩,Z2854⟩,⟨⟨(R u106 Z484 106),Z4508,(R u106 Z484 106),(R u106 Z484 106)⟩,⟨Z1222,(R (R Z5818 u48 48) u112 112),Z1222,Z1222⟩,⟨(R u71 Z2019 71),Z7598,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R (R Z3119 u116 116) u122 122)⟩,⟨⟨Z652,(R (R Z4869 u48 48) u112 112),Z652,Z652⟩,⟨(R u84 Z1431 84),Z6770,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u46 Z2296 46),(R Z7823 u108 108),(R u46 Z2296 46),(R u46 Z2296 46)⟩,Z3446⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3750,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z891 84),Z5305,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R (R Z1733 u38 38) u42 42),Z6975,(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,(R u52 Z2672 52)⟩,⟨⟨(R u7 Z338 7),Z4111,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1103,(R (R Z5625 u48 48) u112 112),Z1103,Z1103⟩,⟨Z1857,Z7298,Z1857,Z1857⟩,(R u52 Z2897 52)⟩,⟨⟨Z535,(R Z4647 u127 127),Z535,Z535⟩,⟨(R u121 Z1271 121),(R (R Z5843 u48 48) u112 112),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2081 u112 112),(R Z7688 u28 28),(R Z2081 u112 112),(R Z2081 u112 112)⟩,(R (R Z3315 u112 112) u127 127)⟩,⟨⟨(R Z702 u110 110),Z4889,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R (R u93 Z1496 93) u125 125),(R Z6808 u28 28),(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,Z2401,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3570,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u71 Z746 71),(R Z5001 u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1574 u29 29),(R (R Z6844 u28 28) u108 108),(R Z1574 u29 29),(R Z1574 u29 29)⟩,(R u121 Z2535 121)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3824,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z945 84),(R (R Z5400 u48 48) u112 112),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u106 Z1758 106),Z7038,(R u106 Z1758 106),(R u106 Z1758 106)⟩,Z2764⟩,⟨⟨(R u1 Z392 1),(R (R Z4286 u48 48) u112 112),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1148 7),(R (R Z5690 u48 48) u112 112),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u102 Z1954 102),(R Z7452 u28 28),(R u102 Z1954 102),(R u102 Z1954 102)⟩,(R u121 Z2956 121)⟩,⟨⟨(R Z571 u28 28),Z4681,(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R Z1362 u28 28),(R Z5868 u127 127),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2194,(R Z7745 u28 28),Z2194,Z2194⟩,Z3373⟩⟩,⟨⟨⟨Z35,Z3637,Z35,Z35⟩,⟨Z798,Z5054,Z798,Z798⟩,⟨Z1640,(R Z6870 u108 108),Z1640,Z1640⟩,(R (R Z2607 u116 116) u122 122)⟩,⟨⟨Z294,Z3866,Z294,Z294⟩,⟨(R u84 Z1013 84),(R (R Z5474 u48 48) u112 112),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1814,(R Z7097 u28 28),Z1814,Z1814⟩,Z2825⟩,⟨⟨Z452,(R (R Z4441 u48 48) u112 112),Z452,Z452⟩,⟨Z1197,Z5790,Z1197,Z1197⟩,⟨(R u7 Z1990 7),(R Z7561 u108 108),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u57 Z3034 57)⟩,⟨⟨(R Z620 u29 29),Z4776,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1392,Z6750,Z1392,Z1392⟩,⟨(R Z2239 u108 108),Z7781,(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3422⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3694,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u65 Z849 65),(R (R Z5285 u48 48) u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u1 Z1678 1),Z6925,(R u1 Z1678 1),(R u1 Z1678 1)⟩,Z2658⟩,⟨⟨(R u71 Z326 71),Z4014,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u93 Z1064 93),Z5500,(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u52 Z1830 52),(R Z7256 u28 28),(R u52 Z1830 52),(R u52 Z1830 52)⟩,Z2863⟩,⟨⟨Z493,Z4602,Z493,Z493⟩,⟨(R u84 Z1226 84),(R (R (R Z5822 u48 48) u112 112) u127 127),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2030,Z7613,Z2030,Z2030⟩,(R u126 Z3201 126)⟩,⟨⟨Z657,(R Z4875 u127 127),Z657,Z657⟩,⟨(R u84 Z1437 84),(R Z6783 u28 28),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R Z2321 u61 61),(R Z7837 u108 108),(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3469⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3775,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z901 84),Z5315,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R (R Z1738 u38 38) u42 42),(R Z6982 u28 28),(R (R Z1738 u38 38) u42 42),(R (R Z1738 u38 38) u42 42)⟩,(R u52 Z2680 52)⟩,⟨⟨(R u7 Z342 7),Z4195,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1119,(R (R Z5632 u48 48) u112 112),Z1119,Z1119⟩,⟨(R (R Z1868 u108 108) u116 116),(R Z7357 u28 28),(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,Z2913⟩,⟨⟨Z543,(R (R Z4652 u48 48) u112 112),Z543,Z543⟩,⟨(R u121 (R u93 Z1279 93) 121),(R (R Z5847 u48 48) u112 112),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z7698,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,Z3323⟩,⟨⟨(R u7 Z707 7),(R Z4903 u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u126 (R u93 Z1530 93) 126),Z6815,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,Z2420,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3531,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u7 Z719 7),(R (R Z4945 u48 48) u112 112),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u126 Z1541 126),Z6823,(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R (R Z2448 u112 112) u127 127)⟩,⟨⟨(R u84 Z183 84),Z3795,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u84 Z906 84),Z5360,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u102 Z1744 102),(R Z6996 u28 28),(R u102 Z1744 102),(R u102 Z1744 102)⟩,Z2719⟩,⟨⟨(R u71 Z363 71),(R (R Z4228 u48 48) u112 112),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1127,(R (R (R Z5637 u48 48) u112 112) u127 127),Z1127,Z1127⟩,⟨(R Z1894 u38 38),(R Z7413 u28 28),(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R Z2926 u116 116)⟩,⟨⟨Z548,(R (R Z4659 u48 48) u112 112),Z548,Z548⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R (R Z5852 u48 48) u112 112) u127 127),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u121 Z2123 121),Z7731,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3335⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3609,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z770,Z5033,Z770,Z770⟩,⟨Z1585,(R Z6852 u108 108),Z1585,Z1585⟩,(R u121 Z2547 121)⟩,⟨⟨(R Z269 u38 38),Z3835,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z958,(R Z5407 u127 127),Z958,Z958⟩,⟨Z1788,Z7053,Z1788,Z1788⟩,(R Z2771 u125 125)⟩,⟨⟨(R u65 Z421 65),Z4308,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1165 71),Z5696,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u102 Z1969 102),(R Z7470 u108 108),(R u102 Z1969 102),(R u102 Z1969 102)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨Z577,Z4696,Z577,Z577⟩,⟨Z1372,(R Z6721 u28 28),Z1372,Z1372⟩,⟨Z2212,(R Z7753 u28 28),Z2212,Z2212⟩,Z3382⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3647,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z808 u112 112),Z5202,(R Z808 u112 112),(R Z808 u112 112)⟩,⟨Z1653,Z6884,Z1653,Z1653⟩,Z2613⟩,⟨⟨(R u7 Z310 7),Z3882,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5485,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1819,Z7188,Z1819,Z1819⟩,Z2834⟩,⟨⟨(R u106 Z473 106),Z4464,(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R u84 Z1209 84),(R (R Z5799 u48 48) u112 112),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u7 Z1997 7),(R Z7589 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u121 Z3059 121)⟩,⟨⟨Z629,(R (R Z4806 u48 48) u112 112),Z629,Z629⟩,⟨Z1424,(R Z6760 u108 108),Z1424,Z1424⟩,⟨Z2252,(R Z7799 u108 108),Z2252,Z2252⟩,Z3430⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3725,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z859,(R (R Z5294 u48 48) u112 112),Z859,Z859⟩,⟨(R u65 Z1698 65),Z6937,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R Z2663 u116 116)⟩,⟨⟨(R u71 Z331 71),(R Z4048 u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1079,(R Z5507 u127 127),Z1079,Z1079⟩,⟨(R u52 Z1835 52),Z7273,(R u52 Z1835 52),(R u52 Z1835 52)⟩,(R Z2875 u127 127)⟩,⟨⟨Z517,(R (R Z4624 u48 48) u112 112),Z517,Z517⟩,⟨(R u57 Z1244 57),(R Z5836 u127 127),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R Z2056 u38 38) u48 48),Z7636,(R (R Z2056 u38 38) u48 48),(R (R Z2056 u38 38) u48 48)⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R Z673 u30 30),Z4880,(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u93 Z1476 93),Z6790,(R u93 Z1476 93),(R u93 Z1476 93)⟩,(R (R Z2342 u110 110) u125 125),Z3489⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3547,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u7 Z725 7),(R (R Z4959 u48 48) u112 112),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u126 Z1546 126),(R Z6835 u108 108),(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R (R Z2452 u112 112) u127 127)⟩,⟨⟨Z189,Z3803,Z189,Z189⟩,⟨Z915,(R (R Z5390 u48 48) u112 112),Z915,Z915⟩,⟨(R u102 Z1751 102),Z7016,(R u102 Z1751 102),(R u102 Z1751 102)⟩,(R (R Z2741 u54 54) u61 61)⟩,⟨⟨(R u71 Z367 71),Z4248,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1135 7),Z5644,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u102 Z1902 102),Z7437,(R u102 Z1902 102),(R u102 Z1902 102)⟩,(R Z2930 u116 116)⟩,⟨⟨Z555,(R (R Z4666 u48 48) u112 112),Z555,Z555⟩,⟨(R Z1336 u122 122),Z5858,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R u106 Z2171 106),(R Z7736 u28 28),(R u106 Z2171 106),(R u106 Z2171 106)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3616,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z782 u48 48),(R (R Z5039 u48 48) u112 112),(R Z782 u48 48),(R Z782 u48 48)⟩,⟨Z1606,Z6858,Z1606,Z1606⟩,Z2556⟩,⟨⟨Z287,Z3854,Z287,Z287⟩,⟨(R u84 Z999 84),(R Z5417 u127 127),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1793,Z7062,Z1793,Z1793⟩,(R u126 Z2807 126)⟩,⟨⟨(R u65 Z428 65),(R (R Z4343 u48 48) u112 112),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1172 71),(R Z5701 u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R u102 Z1975 102) u110 110),Z7521,(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,(R u57 Z3021 57)⟩,⟨⟨Z586,Z4716,Z586,Z586⟩,⟨Z1379,Z6731,Z1379,Z1379⟩,⟨Z2228,(R Z7762 u28 28),Z2228,Z2228⟩,Z3388⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3663,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u1 Z814 1),(R (R Z5240 u48 48) u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1657,(R Z6897 u108 108),Z1657,Z1657⟩,Z2626⟩,⟨⟨(R u71 Z318 71),Z3974,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1049 u29 29),(R (R Z5490 u48 48) u112 112),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z1823,(R Z7211 u108 108),Z1823,Z1823⟩,Z2843⟩,⟨⟨(R u106 Z479 106),Z4492,(R u106 Z479 106),(R u106 Z479 106)⟩,⟨(R u84 Z1219 84),Z5812,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u71 Z2013 71),(R (R Z7593 u28 28) u108 108),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨(R u93 Z641 93),(R (R Z4842 u48 48) u112 112),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u84 Z1428 84),Z6766,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R Z2267 u48 48),(R Z7819 u108 108),(R Z2267 u48 48),(R Z2267 u48 48)⟩,Z3441⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3735,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z882,Z5300,Z882,Z882⟩,⟨(R u65 Z1704 65),Z6964,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u52 Z2668 52)⟩,⟨⟨(R u7 Z335 7),(R (R Z4095 u48 48) u112 112),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5594,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1845,(R Z7287 u108 108),Z1845,Z1845⟩,(R u52 Z2884 52)⟩,⟨⟨Z526,Z4637,Z526,Z526⟩,⟨(R u121 Z1265 121),(R (R Z5840 u48 48) u112 112),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u102 Z2069 102),(R Z7649 u28 28),(R u102 Z2069 102),(R u102 Z2069 102)⟩,(R u126 Z3301 126)⟩,⟨⟨Z689,(R (R Z4886 u48 48) u112 112),Z689,Z689⟩,⟨(R u93 Z1487 93),(R Z6802 u108 108),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R Z2347 u125 125),Z3501⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3566,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u71 Z740 71),Z4988,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1562,(R Z6841 u28 28),Z1562,Z1562⟩,(R u57 Z2516 57)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3809,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z940 u20 20),(R (R Z5397 u48 48) u112 112),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u106 (R u102 Z1755 102) 106),Z7024,(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,Z2755⟩,⟨⟨Z386,Z4264,Z386,Z386⟩,⟨(R u7 Z1143 7),(R (R Z5687 u48 48) u112 112),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1914,(R Z7448 u28 28),Z1914,Z1914⟩,(R u57 Z2947 57)⟩,⟨⟨Z564,(R (R (R Z4671 u48 48) u112 112) u127 127),Z564,Z564⟩,⟨Z1353,Z5864,Z1353,Z1353⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),(R Z7741 u28 28),(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3632,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z790,(R Z5046 u127 127),Z790,Z790⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z6865 u108 108),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R (R Z2585 u54 54) u58 58)⟩,⟨⟨(R u102 Z291 102),Z3861,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u84 Z1007 84),Z5446,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1805,Z7073,Z1805,Z1805⟩,(R u126 (R u102 Z2815 102) 126)⟩,⟨⟨Z440,Z4364,Z440,Z440⟩,⟨Z1184,(R Z5706 u127 127),Z1184,Z1184⟩,⟨(R u7 Z1984 7),(R Z7530 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u57 Z3031 57)⟩,⟨⟨(R Z597 u108 108),(R Z4727 u127 127),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1389,(R Z6744 u108 108),Z1389,Z1389⟩,⟨(R Z2236 u108 108),Z7777,(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3415⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3690,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u65 Z843 65),(R Z5257 u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u1 Z1666 1),Z6920,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2655⟩,⟨⟨(R u71 Z322 71),Z3992,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1056,Z5496,Z1056,Z1056⟩,⟨Z1827,(R Z7252 u28 28),Z1827,Z1827⟩,Z2855⟩,⟨⟨(R u106 Z485 106),(R Z4511 u127 127),(R u106 Z485 106),(R u106 Z485 106)⟩,⟨Z1223,(R (R Z5819 u48 48) u112 112),Z1223,Z1223⟩,⟨(R u71 Z2021 71),Z7604,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R (R Z3120 u108 108) u122 122)⟩,⟨⟨Z653,Z4870,Z653,Z653⟩,⟨Z1433,Z6772,Z1433,Z1433⟩,⟨(R u46 Z2300 46),(R Z7827 u108 108),(R u46 Z2300 46),(R u46 Z2300 46)⟩,Z3447⟩⟩,⟨⟨⟨Z141,Z3756,Z141,Z141⟩,⟨(R u84 Z892 84),Z5310,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R (R Z1734 u38 38) u42 42),Z6976,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,(R u52 Z2674 52)⟩,⟨⟨(R u7 Z339 7),Z4116,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1105,Z5626,Z1105,Z1105⟩,⟨(R (R Z1865 u108 108) u116 116),Z7300,(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,(R (R Z2902 u54 54) u64 64)⟩,⟨⟨Z538,(R (R Z4649 u48 48) u112 112),Z538,Z538⟩,⟨(R u121 (R u93 Z1274 93) 121),(R (R Z5844 u48 48) u112 112),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2083,(R Z7690 u28 28),Z2083,Z2083⟩,Z3317⟩,⟨⟨(R Z703 u110 110),Z4891,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R (R u93 Z1497 93) u125 125),Z6811,(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,Z2413,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3572,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u71 Z748 71),(R (R Z5022 u48 48) u112 112),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u93 Z1580 93),(R Z6845 u28 28),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u121 Z2538 121)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3825,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z947 84),(R (R Z5401 u48 48) u112 112),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1765,Z7041,Z1765,Z1765⟩,(R Z2766 u125 125)⟩,⟨⟨(R u1 Z398 1),(R (R Z4288 u48 48) u112 112),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1149 7),(R (R Z5691 u48 48) u112 112),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u102 Z1956 102),Z7454,(R u102 Z1956 102),(R u102 Z1956 102)⟩,(R u121 Z2957 121)⟩,⟨⟨(R Z572 u28 28),Z4683,(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R Z1363 u28 28),Z5869,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2196,(R Z7747 u28 28),Z2196,Z2196⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3641,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z801,(R Z5055 u127 127),Z801,Z801⟩,⟨Z1641,Z6871,Z1641,Z1641⟩,(R (R Z2608 u116 116) u122 122)⟩,⟨⟨(R u7 Z302 7),Z3868,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u84 Z1017 84),(R Z5480 u127 127),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1815,(R Z7132 u28 28),Z1815,Z1815⟩,Z2826⟩,⟨⟨(R Z462 u42 42),(R (R Z4443 u48 48) u112 112),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R Z1203 u20 20),Z5793,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u7 Z1992 7),(R Z7568 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u121 Z3046 121)⟩,⟨⟨Z621,(R (R Z4777 u48 48) u112 112),Z621,Z621⟩,⟨Z1393,Z6752,Z1393,Z1393⟩,⟨(R Z2240 u108 108),Z7788,(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3424⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3696,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u65 Z851 65),Z5286,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1689 65),Z6926,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2659⟩,⟨⟨(R u71 Z327 71),Z4020,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u93 Z1067 93),Z5501,(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨Z1831,Z7258,Z1831,Z1831⟩,Z2864⟩,⟨⟨Z503,Z4616,Z503,Z503⟩,⟨(R u84 Z1227 84),Z5823,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R (R Z2052 u38 38) u48 48),(R Z7614 u108 108),(R (R Z2052 u38 38) u48 48),(R (R Z2052 u38 38) u48 48)⟩,(R u126 Z3203 126)⟩,⟨⟨Z663,(R (R Z4876 u48 48) u112 112),Z663,Z663⟩,⟨(R u84 Z1438 84),Z6786,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2332,(R Z7850 u108 108),Z2332,Z2332⟩,Z3470⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3776,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u84 Z902 84),(R (R Z5320 u48 48) u112 112),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u102 Z1739 102),Z6985,(R u102 Z1739 102),(R u102 Z1739 102)⟩,(R u52 Z2683 52)⟩,⟨⟨(R u7 Z343 7),Z4203,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1123,(R (R Z5633 u48 48) u112 112),Z1123,Z1123⟩,⟨(R (R Z1869 u108 108) u116 116),Z7378,(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,Z2914⟩,⟨⟨Z544,(R (R Z4654 u48 48) u112 112),Z544,Z544⟩,⟨(R u121 (R u93 Z1280 93) 121),(R (R Z5848 u48 48) u112 112),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z7713,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,Z3326⟩,⟨⟨(R u7 Z710 7),Z4925,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u126 (R u93 Z1533 93) 126),Z6817,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,(R Z2423 u48 48),Z3524⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3534,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u7 Z720 7),Z4946,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u126 Z1542 126),Z6826,(R u126 Z1542 126),(R u126 Z1542 126)⟩,(R Z2449 u112 112)⟩,⟨⟨(R u84 Z184 84),Z3799,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z907,(R Z5362 u127 127),Z907,Z907⟩,⟨(R u106 Z1746 106),(R Z7000 u28 28),(R u106 Z1746 106),(R u106 Z1746 106)⟩,Z2731⟩,⟨⟨(R u71 Z364 71),Z4231,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1128,Z5640,Z1128,Z1128⟩,⟨(R u102 Z1898 102),Z7416,(R u102 Z1898 102),(R u102 Z1898 102)⟩,(R Z2927 u116 116)⟩,⟨⟨Z550,(R (R Z4660 u48 48) u112 112),Z550,Z550⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5854,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2125 121),(R Z7733 u28 28),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3613,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z775,(R (R Z5036 u48 48) u112 112),Z775,Z775⟩,⟨(R u93 Z1590 93),Z6853,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u121 Z2548 121)⟩,⟨⟨(R Z270 u38 38),Z3837,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z969,Z5409,Z969,Z969⟩,⟨Z1790,Z7056,Z1790,Z1790⟩,(R u126 Z2800 126)⟩,⟨⟨(R u65 Z422 65),Z4319,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1167 71),Z5698,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R u102 Z1971 102) u110 110),Z7471,(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,Z3018⟩,⟨⟨Z578,Z4700,Z578,Z578⟩,⟨Z1373,Z6722,Z1373,Z1373⟩,⟨Z2213,(R Z7754 u28 28),Z2213,Z2213⟩,Z3384⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3649,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z809 u112 112),(R (R Z5215 u48 48) u112 112),(R Z809 u112 112),(R Z809 u112 112)⟩,⟨Z1654,Z6885,Z1654,Z1654⟩,(R u52 Z2619 52)⟩,⟨⟨(R u7 Z315 7),Z3883,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R u84 Z1022 84) u116 116),Z5486,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1820,(R Z7192 u28 28),Z1820,Z1820⟩,Z2836⟩,⟨⟨(R u106 Z476 106),(R (R Z4485 u48 48) u112 112),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1212,(R (R Z5800 u48 48) u112 112),Z1212,Z1212⟩,⟨(R u71 Z2007 71),(R Z7590 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u121 Z3060 121)⟩,⟨⟨(R u93 Z631 93),(R (R Z4831 u48 48) u112 112),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u84 Z1425 84),Z6761,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2262,Z7802,Z2262,Z2262⟩,Z3433⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3727,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z864,(R (R Z5295 u48 48) u112 112),Z864,Z864⟩,⟨(R u65 Z1700 65),Z6939,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R Z2664 u116 116)⟩,⟨⟨(R u71 Z332 71),Z4063,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1082,(R Z5508 u127 127),Z1082,Z1082⟩,⟨Z1836,(R Z7274 u108 108),Z1836,Z1836⟩,(R Z2876 u127 127)⟩,⟨⟨Z520,Z4628,Z520,Z520⟩,⟨(R u57 Z1245 57),(R Z5837 u127 127),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u102 Z2057 102),Z7642,(R u102 Z2057 102),(R u102 Z2057 102)⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨Z679,(R (R Z4883 u48 48) u112 112),Z679,Z679⟩,⟨(R u93 Z1481 93),(R Z6796 u28 28),(R u93 Z1481 93),(R u93 Z1481 93)⟩,(R (R Z2344 u110 110) u125 125),Z3491⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3550,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u71 Z733 71),Z4963,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1553,Z6838,Z1553,Z1553⟩,(R Z2453 u127 127)⟩,⟨⟨Z194,Z3805,Z194,Z194⟩,⟨Z917,Z5391,Z917,Z917⟩,⟨(R u106 Z1752 106),Z7017,(R u106 Z1752 106),(R u106 Z1752 106)⟩,(R (R Z2743 u54 54) u61 61)⟩,⟨⟨(R u71 Z368 71),(R Z4251 u127 127),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1137 7),Z5650,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u102 Z1903 102),Z7439,(R u102 Z1903 102),(R u102 Z1903 102)⟩,(R u57 Z2939 57)⟩,⟨⟨Z557,(R (R Z4667 u48 48) u112 112),Z557,Z557⟩,⟨(R Z1337 u122 122),Z5860,(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),(R (R Z7737 u28 28) u108 108),(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3617,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z783 u48 48),(R (R Z5040 u48 48) u112 112),(R Z783 u48 48),(R Z783 u48 48)⟩,⟨Z1614,(R Z6859 u108 108),Z1614,Z1614⟩,Z2560⟩,⟨⟨(R u102 Z288 102),Z3858,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u84 Z1001 84),Z5431,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1794,(R Z7064 u108 108),Z1794,Z1794⟩,(R u126 Z2809 126)⟩,⟨⟨(R u65 Z430 65),Z4347,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1174 71),Z5702,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R u102 Z1976 102) u110 110),(R Z7522 u28 28),(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,(R u57 Z3022 57)⟩,⟨⟨(R Z594 u108 108),(R Z4719 u127 127),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1384,Z6732,Z1384,Z1384⟩,⟨Z2232,(R (R Z7763 u28 28) u108 108),Z2232,Z2232⟩,Z3390⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3665,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u1 Z817 1),Z5250,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1658,Z6901,Z1658,Z1658⟩,Z2632⟩,⟨⟨(R u71 Z319 71),Z3976,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u93 Z1051 93),(R (R Z5491 u48 48) u112 112),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u52 Z1824 52),(R Z7217 u28 28),(R u52 Z1824 52),(R u52 Z1824 52)⟩,Z2848⟩,⟨⟨(R u106 Z481 106),Z4496,(R u106 Z481 106),(R u106 Z481 106)⟩,⟨(R u84 Z1220 84),(R Z5816 u127 127),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u71 Z2016 71),(R Z7594 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3104⟩,⟨⟨(R u93 Z644 93),Z4843,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u84 Z1429 84),Z6767,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R (R Z2268 u42 42) u48 48),Z7820,(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,Z3443⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3739,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z884,Z5301,Z884,Z884⟩,⟨Z1706,Z6965,Z1706,Z1706⟩,(R u52 Z2669 52)⟩,⟨⟨(R u7 Z336 7),Z4099,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5597 u127 127),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1848,Z7291,Z1848,Z1848⟩,(R u52 Z2885 52)⟩,⟨⟨Z529,Z4639,Z529,Z529⟩,⟨(R u121 (R u93 Z1268 93) 121),(R (R Z5841 u48 48) u112 112),(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨(R u102 Z2072 102),Z7668,(R u102 Z2072 102),(R u102 Z2072 102)⟩,(R u126 Z3303 126)⟩,⟨⟨Z690,(R (R Z4887 u48 48) u112 112),Z690,Z690⟩,⟨(R u93 Z1490 93),Z6803,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u62 (R u46 Z2358 46) 62),Z3503⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3568,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u71 Z742 71),Z4989,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1563,(R Z6842 u28 28),Z1563,Z1563⟩,(R u57 Z2518 57)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3821,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z943,(R (R Z5398 u48 48) u112 112),Z943,Z943⟩,⟨(R u106 (R u102 Z1756 102) 106),Z7026,(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,Z2758⟩,⟨⟨Z387,Z4265,Z387,Z387⟩,⟨(R u7 Z1145 7),(R (R Z5688 u48 48) u112 112),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1923,(R (R Z7449 u28 28) u108 108),Z1923,Z1923⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R Z569 u28 28),(R (R (R Z4672 u48 48) u112 112) u127 127),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1355,Z5866,Z1355,Z1355⟩,⟨(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),(R Z7743 u28 28),(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3633,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z795,Z5048,Z795,Z795⟩,⟨Z1634,Z6866,Z1634,Z1634⟩,Z2596⟩,⟨⟨(R u102 Z292 102),Z3863,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u84 Z1008 84),(R (R Z5447 u48 48) u112 112),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1808,Z7075,Z1808,Z1808⟩,(R u126 Z2816 126)⟩,⟨⟨Z443,Z4423,Z443,Z443⟩,⟨Z1191,(R Z5707 u127 127),Z1191,Z1191⟩,⟨(R u7 Z1986 7),Z7547,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u57 Z3032 57)⟩,⟨⟨(R Z598 u108 108),(R Z4732 u127 127),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1390,Z6748,Z1390,Z1390⟩,⟨(R Z2237 u108 108),(R Z7778 u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3691,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u65 Z845 65),(R (R Z5278 u48 48) u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u1 Z1672 1),(R Z6922 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2656⟩,⟨⟨(R u71 Z324 71),Z3999,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u93 Z1058 93),Z5497,(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u52 Z1828 52),(R (R Z7253 u28 28) u108 108),(R u52 Z1828 52),(R u52 Z1828 52)⟩,Z2857⟩,⟨⟨(R u106 Z486 106),(R (R Z4594 u48 48) u112 112),(R u106 Z486 106),(R u106 Z486 106)⟩,⟨Z1224,(R (R Z5820 u48 48) u112 112),Z1224,Z1224⟩,⟨(R u71 Z2022 71),Z7605,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R (R (R Z3121 u108 108) u116 116) u122 122)⟩,⟨⟨Z654,Z4871,Z654,Z654⟩,⟨(R u84 Z1434 84),Z6776,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u46 Z2304 46),(R Z7829 u108 108),(R u46 Z2304 46),(R u46 Z2304 46)⟩,Z3452⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3757,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z894 84),(R Z5311 u127 127),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R Z1735 u38 38),(R Z6978 u108 108),(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R u52 Z2677 52)⟩,⟨⟨(R u7 Z340 7),(R Z4120 u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1108,Z5629,Z1108,Z1108⟩,⟨(R Z1866 u108 108),(R Z7322 u28 28),(R Z1866 u108 108),(R Z1866 u108 108)⟩,Z2907⟩,⟨⟨Z540,(R (R Z4650 u48 48) u112 112),Z540,Z540⟩,⟨(R u121 Z1276 121),(R (R Z5845 u48 48) u112 112),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u57 Z2095 57),(R Z7692 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3319⟩,⟨⟨(R Z704 u110 110),Z4896,(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R (R u93 Z1498 93) u125 125),Z6812,(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,Z2415,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3574,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u71 Z749 71),Z5023,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u93 Z1581 93),(R Z6847 u28 28),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u121 Z2541 121)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3829,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z948 84),(R (R (R Z5402 u48 48) u112 112) u127 127),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1773,(R Z7043 u28 28),Z1773,Z1773⟩,(R Z2767 u125 125)⟩,⟨⟨(R u1 Z402 1),Z4291,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u71 Z1158 71),(R (R (R Z5692 u48 48) u112 112) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u102 Z1957 102),Z7461,(R u102 Z1957 102),(R u102 Z1957 102)⟩,(R u121 Z2961 121)⟩,⟨⟨Z573,Z4687,Z573,Z573⟩,⟨(R Z1364 u28 28),(R Z5871 u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2198,(R Z7749 u28 28),Z2198,Z2198⟩,Z3376⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3642,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z805,Z5196,Z805,Z805⟩,⟨Z1644,(R Z6874 u108 108),Z1644,Z1644⟩,(R (R Z2610 u116 116) u122 122)⟩,⟨⟨(R u7 Z304 7),Z3875,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R u84 Z1018 84) u116 116),(R (R Z5481 u48 48) u112 112),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1816,(R Z7154 u108 108),Z1816,Z1816⟩,Z2827⟩,⟨⟨Z467,Z4447,Z467,Z467⟩,⟨(R Z1205 u20 20),(R (R Z5796 u48 48) u112 112),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u7 Z1993 7),(R Z7578 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u121 Z3047 121)⟩,⟨⟨(R Z625 u29 29),Z4781,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1421,(R Z6754 u28 28),Z1421,Z1421⟩,⟨Z2241,(R Z7791 u108 108),Z2241,Z2241⟩,Z3425⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3716,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u65 Z853 65),Z5289,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1692 65),Z6929,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R Z2660 u116 116)⟩,⟨⟨(R u71 Z328 71),(R (R Z4022 u48 48) u112 112),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1072,(R Z5502 u127 127),Z1072,Z1072⟩,⟨(R u52 Z1832 52),(R Z7261 u108 108),(R u52 Z1832 52),(R u52 Z1832 52)⟩,(R Z2872 u127 127)⟩,⟨⟨Z512,(R Z4619 u127 127),Z512,Z512⟩,⟨Z1232,Z5825,Z1232,Z1232⟩,⟨(R Z2053 u38 38),Z7615,(R Z2053 u38 38),(R Z2053 u38 38)⟩,(R u126 Z3208 126)⟩,⟨⟨(R u46 Z665 46),Z4877,(R u46 Z665 46),(R u46 Z665 46)⟩,⟨Z1439,Z6787,Z1439,Z1439⟩,Z2334,Z3471⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3778,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u84 Z903 84),Z5340,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u106 Z1740 106),Z6991,(R u106 Z1740 106),(R u106 Z1740 106)⟩,(R u52 (R Z2689 u20 20) 52)⟩,⟨⟨(R u7 Z344 7),Z4223,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1124,(R (R Z5634 u48 48) u112 112),Z1124,Z1124⟩,⟨(R (R Z1870 u108 108) u116 116),Z7404,(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,Z2920⟩,⟨⟨Z545,(R (R Z4655 u48 48) u112 112),Z545,Z545⟩,⟨Z1288,(R (R (R Z5849 u48 48) u112 112) u127 127),Z1288,Z1288⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z7714 u108 108),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,Z3327⟩,⟨⟨(R u7 Z713 7),(R (R Z4930 u48 48) u112 112),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u126 (R u93 Z1535 93) 126),(R Z6819 u28 28),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,(R Z2426 u48 48),Z3527⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28938 ok28938)
