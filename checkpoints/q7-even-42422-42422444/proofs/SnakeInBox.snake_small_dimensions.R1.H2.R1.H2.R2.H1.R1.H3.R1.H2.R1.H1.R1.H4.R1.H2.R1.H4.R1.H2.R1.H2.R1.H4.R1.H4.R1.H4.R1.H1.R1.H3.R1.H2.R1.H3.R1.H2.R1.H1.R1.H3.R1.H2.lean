import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s21157 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7896026217641687826484) (lf 57349) (lf 57349)) (node (lf 31339370061863) (lf 1103512763743715396) (lf 31339370061863) (lf 31339370061863)) (lf 12396644407632502292496) (lf 3260743)) (node (node (lf 1155085) (lf 918839883811356736) (lf 1155085) (lf 1155085)) (node (lf 12953460911) (lf 7674737324360576057356) (lf 12953460911) (lf 12953460911)) (lf 8120901719) (lf 3416479)) (node (node (lf 46732801187861) (lf 117656200724566) (lf 46732801187861) (lf 46732801187861)) (lf 66524816023593) (lf 61029808136231) (lf 6641602571436743295004)) (node (node (lf 10537353364) (lf 1103496267847827476) (lf 10537353364) (lf 10537353364)) (lf 14564335815) (lf 991329) (lf 105561572507688))) (node (node (node (lf 1597575) (lf 8265096207105371308084) (lf 1597575) (lf 1597575)) (node (lf 26941055131661) (lf 6789068426640514777096) (lf 26941055131661) (lf 26941055131661)) (lf 1728595) (lf 3375445)) (node (node (lf 385035) (lf 1008911878103760960) (lf 385035) (lf 385035)) (node (lf 1466515) (lf 7674674278363839266836) (lf 1466515) (lf 1466515)) (lf 122610245066955) (lf 94567060717612)) (node (node (lf 5838921751) (lf 123153356210272) (lf 5838921751) (lf 5838921751)) (lf 1564735) (lf 16040960177) (lf 7822284264148849655836)) (node (node (lf 14966579355) (lf 1103478676735262756) (lf 14966579355) (lf 14966579355)) (lf 99740291233317385788735498) (lf 3326221) (lf 123153758814248))) (node (node (node (lf 9463472261) (lf 98964503035956) (lf 9463472261) (lf 9463472261)) (node (lf 1433647) (lf 5682263784414951669772) (lf 1433647) (lf 1433647)) (lf 1531272257522515988) (lf 3514795)) (node (node (lf 2214731789) (lf 112158239916108) (lf 2214731789) (lf 2214731789)) (node (lf 101717107957927) (lf 7674755344256643710998) (lf 101717107957927) (lf 101717107957927)) (lf 123710025162911) (lf 112159246712908)) (node (node (lf 3825393673) (lf 1103466580228128776) (lf 3825393673) (lf 3825393673)) (lf 12953567416) (lf 2007251) (lf 1008892086894460956)) (node (node (lf 11476983971) (lf 1103492970520854566) (lf 11476983971) (lf 11476983971)) (lf 1495237412451287052) (lf 3522845) (lf 810742499382820908))) (node (node (node (lf 1122439) (lf 954863185017077814) (lf 1122439) (lf 1122439)) (node (lf 12819226795) (lf 6493929530858903093260) (lf 12819226795) (lf 12819226795)) (lf 122610110881943) (lf 3309935)) (node (node (lf 1204243) (lf 116556286427220) (lf 1204243) (lf 1204243)) (node (lf 31339772813353) (lf 7010591501604692099110) (lf 31339772813353) (lf 31339772813353)) (lf 6510223393) (lf 8053882891)) (node (node (lf 10404368998033136959498) (lf 1103464381473275916) (lf 10404368998033136959498) (lf 10404368998033136959498)) (lf 55531042021443) (lf 8523800631) (lf 981883680853491752)) (node (node (lf 94569074278532) (lf 1103512762401538096) (lf 94569074278532) (lf 94569074278532)) (lf 5302214727) (lf 3326257) (lf 963864884968865836)))) (node (node (node (node (lf 286731) (lf 7822284277342989189172) (lf 286731) (lf 286731)) (node (lf 26940786647049) (lf 1103500669518282826) (lf 26940786647049) (lf 26940786647049)) (lf 14027448525) (lf 3195211)) (node (node (lf 81000834017446539126980612) (lf 8265096213702441074752) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12953460881) (lf 6789095454835348815892) (lf 12953460881) (lf 12953460881)) (lf 8120967257) (lf 810733704162213916)) (node (node (lf 99516339626117) (lf 1008926170010091610) (lf 99516339626117) (lf 99516339626117)) (lf 105565532897460) (lf 1630363545429098538) (lf 774704905868115996)) (node (node (lf 1302559) (lf 1103472078725873686) (lf 1302559) (lf 1302559)) (lf 1712325) (lf 3187075) (lf 963886874261880872))) (node (node (node (lf 1597587) (lf 954862085505450036) (lf 1597587) (lf 1597587)) (node (lf 11068262641749675245580) (lf 6789077433839769534472) (lf 11068262641749675245580) (lf 11068262641749675245580)) (lf 6107619411) (lf 3490133)) (node (node (lf 1302673) (lf 105561572819008) (lf 1302673) (lf 1302673)) (node (lf 11363446580124630417428) (lf 738672804677025814) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 122060489179290) (lf 954862086377865268)) (node (node (lf 819742003734659206) (lf 123153759010912) (lf 819742003734659206) (lf 819742003734659206)) (lf 12953575599) (lf 1941681) (lf 864776898818342940)) (node (node (lf 2214846493) (lf 1103490771363348516) (lf 2214846493) (lf 2214846493)) (lf 8043708269824413548682) (lf 3260687) (lf 8053932072))) (node (node (node (lf 10000375941) (lf 98964503085108) (lf 10000375941) (lf 10000375941)) (node (lf 7449485359) (lf 6272559594774731063308) (lf 7449485359) (lf 7449485359)) (lf 119311307415701) (lf 3457381)) (node (node (lf 3288473609) (lf 112158239965260) (lf 3288473609) (lf 3288473609)) (node (lf 101717107859607) (lf 6494001601647080685604) (lf 101717107859607) (lf 101717107859607)) (lf 1008928926708908190) (lf 116556286296075)) (node (node (lf 3825475605) (lf 1103475376321282056) (lf 3825475605) (lf 3825475605)) (lf 1597507) (lf 1859763) (lf 85769960898588)) (node (node (lf 15235113123) (lf 1103512761730449446) (lf 15235113123) (lf 15235113123)) (lf 112713566560397) (lf 3162407) (lf 8043645201829859950636))) (node (node (node (lf 1122313) (lf 981884782378696758) (lf 1122313) (lf 1122313)) (node (lf 16040583343) (lf 7674521151578461880332) (lf 16040583343) (lf 16040583343)) (lf 9076798002144061571270) (lf 3424627)) (node (node (lf 12013707411) (lf 116556286476372) (lf 12013707411) (lf 12013707411)) (node (lf 4362543159) (lf 7674674288259443916838) (lf 4362543159) (lf 4362543159)) (lf 123709958062288) (lf 9060728934)) (node (node (lf 14698143899) (lf 1103486371706159116) (lf 14698143899) (lf 14698143899)) (lf 14295867589) (lf 16577650871) (lf 98964502642728)) (node (node (lf 56628540153895) (lf 1103500668310323256) (lf 56628540153895) (lf 56628540153895)) (lf 7449731143) (lf 3473717) (lf 1008900881242652716)))) (node (node (node (node (lf 77978150488493595035746308) (lf 864790091213045812) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1400875) (lf 1103503968992739416) (lf 1400875) (lf 1400875)) (lf 1712333) (lf 3457357)) (node (node (lf 112711552868493) (lf 8265105220901695832128) (lf 112711552868493) (lf 112711552868493)) (node (lf 12282405043) (lf 6493992585651732906004) (lf 12282405043) (lf 12282405043)) (lf 15101272277) (lf 85769960259595)) (node (node (lf 954848892909928580) (lf 119855223963738) (lf 954848892909928580) (lf 954848892909928580)) (lf 12819259547) (lf 1941677) (lf 810733701544968220)) (node (node (lf 6375612447) (lf 1103496267982045206) (lf 6375612447) (lf 6375612447)) (lf 1777873) (lf 3178761) (lf 116556688949288))) (node (node (node (lf 872488965) (lf 981883681524891700) (lf 872488965) (lf 872488965)) (node (lf 97318390292621) (lf 972852292208558088) (lf 97318390292621) (lf 97318390292621)) (lf 14295916691) (lf 3424599)) (node (node (lf 1302663) (lf 954875279242330188) (lf 1302663) (lf 1302663)) (node (lf 1098979476296319140) (lf 7231862349700968775702) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 69825498701915) (lf 98964502642699)) (node (node (lf 7896026205551422750854) (lf 8456700004) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 12819292335) (lf 974947) (lf 954848889621086236)) (node (node (lf 1335331) (lf 1103503965503078436) (lf 1335331) (lf 1335331)) (lf 981897982089117834) (lf 3195163) (lf 7527082324569524437036))) (node (node (node (lf 13221666949) (lf 864791190724673590) (lf 13221666949) (lf 13221666949)) (node (lf 4228243495) (lf 7231790286609372577804) (lf 4228243495) (lf 4228243495)) (lf 1098997070629994644) (lf 3408231)) (node (node (lf 5436219409) (lf 963886875201421396) (lf 5436219409) (lf 5436219409)) (node (lf 135801968320663) (lf 7674638258362913259556) (lf 135801968320663) (lf 135801968320663)) (lf 53332690018385) (lf 117656804900950)) (node (node (lf 5973155861) (lf 1103489669972656136) (lf 5973155861) (lf 5973155861)) (lf 13356277955) (lf 2007221) (lf 1008900880973791272)) (node (node (lf 29140078370853) (lf 1103483075587145776) (lf 29140078370853) (lf 29140078370853)) (lf 1062963875027697804) (lf 3408169) (lf 864785694508711980))) (node (node (node (lf 106507) (lf 100063612010550) (lf 106507) (lf 106507)) (node (lf 35737416622125) (lf 738667307118886924) (lf 35737416622125) (lf 35737416622125)) (lf 9076798002144061472918) (lf 3375481)) (node (node (lf 14161207443) (lf 981902374564741206) (lf 14161207443) (lf 14161207443)) (node (lf 8120639543) (lf 8781532985775163473976) (lf 8120639543) (lf 8120639543)) (lf 7181475939) (lf 9060728952)) (node (node (lf 18143888236565) (lf 134700106776596) (lf 18143888236565) (lf 18143888236565)) (lf 12027736546106338197510) (lf 1999084) (lf 1008906378532012072)) (node (node (lf 88859811120685952352403462) (lf 1103490773108179006) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 16040730831) (lf 3277119) (lf 94566053871660)))) (node (node (node (node (lf 1335429) (lf 918833286875807796) (lf 1335429) (lf 1335429)) (node (lf 11745452195) (lf 666607513789169672) (lf 11745452195) (lf 11745452195)) (lf 1843409) (lf 3211601)) (node (node (lf 7526974222789667537028) (lf 981890279936835648) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1499315) (lf 8781388850795878055956) (lf 1499315) (lf 1499315)) (lf 1558297154224275530) (lf 8053391371)) (node (node (lf 954862087519248516) (lf 119855224012890) (lf 954862087519248516) (lf 954862087519248516)) (lf 12752142490) (lf 69826438291503) (lf 7084369465202851627036)) (node (node (lf 6375596055) (lf 134702522892320) (lf 6375596055) (lf 6375596055)) (lf 972891882010476680) (lf 3178765) (lf 119854821228584))) (node (node (node (lf 2483134469) (lf 1008905279289163828) (lf 2483134469) (lf 2483134469)) (node (lf 1062946280693907620) (lf 6494001586253917896712) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 1744981) (lf 3473755)) (node (node (lf 1695919) (lf 981896877006602316) (lf 1695919) (lf 1695919)) (node (lf 1499191) (lf 6789149499130388987926) (lf 1499191) (lf 1499191)) (lf 105785658228184424395685918) (lf 105561169854475)) (node (node (lf 5972877333) (lf 8456700010) (lf 5972877333) (lf 5972877333)) (lf 35738356162593) (lf 811059) (lf 963856090218020892)) (node (node (lf 11208532131) (lf 1103483074916057126) (lf 11208532131) (lf 11208532131)) (lf 42336231399437) (lf 3375389) (lf 8264952087519248678956))) (node (node (node (lf 73735) (lf 918834387595395126) (lf 73735) (lf 73735)) (node (lf 11879702695) (lf 7969660049559096819724) (lf 11879702695) (lf 11879702695)) (lf 52232641372183) (lf 3457387)) (node (node (lf 11879456905) (lf 981901275455766612) (lf 11879456905) (lf 11879456905)) (node (lf 9076626847213796245654) (lf 8191237164420267802660) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 53332689952801) (lf 123153356161035)) (node (node (lf 5973155849) (lf 1103500665089097736) (lf 5973155849) (lf 5973155849)) (lf 13624729795) (lf 8121147479) (lf 864790088797028392)) (node (node (lf 99517413499043) (lf 1103492971191943216) (lf 99517413499043) (lf 99517413499043)) (lf 5436465227) (lf 3457325) (lf 8265096202707324796972))) (node (node (node (lf 1155211) (lf 100063612059702) (lf 1155211) (lf 1155211)) (node (lf 11215908654132681342992) (lf 7674584201973245181964) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 66526426882133) (lf 3506553)) (node (node (lf 1220629) (lf 1008923972731666518) (lf 1220629) (lf 1220629)) (lf 3825639465) (lf 195719848542244) (lf 810733698323644444)) (node (node (lf 1279039888305635348) (lf 1103483073708097556) (lf 1279039888305635348) (lf 1279039888305635348)) (lf 963883583311200390) (lf 69826438225983) (lf 954868679756480552)) (node (node (lf 100067236438150) (lf 1103492972534120516) (lf 100067236438150) (lf 100067236438150)) (lf 14966972615) (lf 3227973) (lf 94566456573996))))) (node (node (node (node (node (lf 90117) (lf 819754096281436212) (lf 90117) (lf 90117)) (node (lf 26940786663433) (lf 1103496271203270726) (lf 26940786663433) (lf 26940786663433)) (lf 1513254010252525584) (lf 3293511)) (node (node (lf 42334217805837) (lf 918839885153534016) (lf 42334217805837) (lf 42334217805837)) (node (lf 106114751766673) (lf 675621310113693716) (lf 106114751766673) (lf 106114751766673)) (lf 66526963769429) (lf 3383707)) (node (node (lf 99516339626131) (lf 117655798104150) (lf 99516339626131) (lf 99516339626131)) (lf 8120705081) (lf 13208400242012121219110) (lf 7822194192156302082076)) (node (node (lf 10537353356) (lf 1103500665894404116) (lf 10537353356) (lf 10537353356)) (lf 1712327) (lf 991297) (lf 1008918473160097832))) (node (node (node (lf 1204363) (lf 954862083760619572) (lf 1204363) (lf 1204363)) (node (lf 24741897609229) (lf 7969660047360073564168) (lf 24741897609229) (lf 24741897609229)) (lf 5839167571) (lf 3391829)) (node (node (lf 385031) (lf 105561170149440) (lf 385031) (lf 385031)) (node (lf 1482805) (lf 7969822183543728963604) (lf 1482805) (lf 1482805)) (lf 122610245001371) (lf 94566456066059)) (node (node (lf 100615985488019) (lf 123153758863456) (lf 100615985488019) (lf 100615985488019)) (lf 11732417495893667069982) (lf 1958097) (lf 7896071240443822080028)) (node (node (lf 12819095703) (lf 1103483074781839396) (lf 12819095703) (lf 12819095703)) (lf 113813212455107) (lf 3162383) (lf 8053882920))) (node (node (node (lf 10000343173) (lf 98964100399156) (lf 10000343173) (lf 10000343173)) (node (lf 3288719403) (lf 666609712812425228) (lf 3288719403) (lf 3288719403)) (lf 12544182333624451366932) (lf 3375461)) (node (node (lf 3288473613) (lf 112158642569292) (lf 3288473613) (lf 3288473613)) (node (lf 105015777091751) (lf 828746997589868570) (lf 105015777091751) (lf 105015777091751)) (lf 122610245099727) (lf 112158239719435)) (node (node (lf 5972877321) (lf 134699301470216) (lf 5972877321) (lf 5972877321)) (lf 12953567408) (lf 2007219) (lf 85769960849436)) (node (node (lf 12013854883) (lf 1103496269055787046) (lf 12013854883) (lf 12013854883)) (lf 1495239061920055308) (lf 3178785) (lf 7084369473998944649260))) (node (node (node (lf 1237127) (lf 8265105215404137693238) (lf 1237127) (lf 1237127)) (node (lf 16040452267) (lf 6789077436038792790028) (lf 16040452267) (lf 16040452267)) (lf 119311441649815) (lf 3482023)) (node (node (lf 1812127763) (lf 116556689080404) (lf 1812127763) (lf 1812127763)) (node (lf 3825655861) (lf 7231952430489609371686) (lf 3825655861) (lf 3825655861)) (lf 123709958062288) (lf 9060728932)) (node (node (lf 10671595675) (lf 1103473177566429196) (lf 10671595675) (lf 10671595675)) (lf 55531042086981) (lf 7986798679) (lf 1008905279020367912)) (node (node (lf 98967120789636) (lf 1103489673193881656) (lf 98967120789636) (lf 98967120789636)) (lf 6375989323) (lf 3375413) (lf 963864886311043116)))) (node (node (node (node (lf 548875) (lf 7896071253637961613364) (lf 548875) (lf 548875)) (node (lf 31338833158153) (lf 1103512764146368586) (lf 31338833158153) (lf 31338833158153)) (lf 15101206735) (lf 3342667)) (node (node (lf 81000834017453136398098442) (lf 954868680830386240) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 864788446912544912) (lf 828743699054985236) (lf 864788446912544912) (lf 864788446912544912)) (lf 123709622509781) (lf 819740903148535836)) (node (node (lf 117110136348821) (lf 1008926171352268890) (lf 117110136348821) (lf 117110136348821)) (lf 12416630964) (lf 1630363545428901930) (lf 774704906270769180)) (node (node (lf 2214846491) (lf 1103483073842315286) (lf 2214846491) (lf 2214846491)) (lf 1777861) (lf 3195139) (lf 1008922871206674472))) (node (node (node (lf 1597603) (lf 8265105214304626065460) (lf 1597603) (lf 1597603)) (node (lf 1351104630041640972) (lf 7969669054559328321544) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 14430150867) (lf 3539285)) (node (node (lf 1433745) (lf 105561170198592) (lf 1433745) (lf 1433745)) (node (lf 1387137825643986964) (lf 828744798566613014) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 120410617757850) (lf 98965107179572)) (node (node (lf 963857191810515078) (lf 8053899364) (lf 963857191810515078) (lf 963857191810515078)) (lf 12953575583) (lf 15906513073) (lf 8265060165114212745244)) (node (node (lf 6509830173) (lf 1103492970386636836) (lf 6509830173) (lf 6509830173)) (lf 927853687049044106) (lf 3293455) (lf 8456585256))) (node (node (node (lf 11074117765) (lf 98964503199796) (lf 11074117765) (lf 11074117765)) (node (lf 3154468903) (lf 6493920523659648335884) (lf 3154468903) (lf 3154468903)) (lf 1098997070630109380) (lf 3506533)) (node (node (lf 5435957257) (lf 112158642618444) (lf 5435957257) (lf 5435957257)) (node (lf 105015642841239) (lf 6789149506826970382372) (lf 105015642841239) (lf 105015642841239)) (lf 1008928926440472734) (lf 116557561659476)) (node (node (lf 5972959253) (lf 1103478674856214536) (lf 5972959253) (lf 5972959253)) (lf 4765294659) (lf 1728691) (lf 85770363551772)) (node (node (lf 8338730055520019054755) (lf 1103478677137915946) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 114912724033677) (lf 3211559) (lf 8265006130714777223212))) (node (node (node (lf 2751602697) (lf 981884782781349942) (lf 2751602697) (lf 2751602697)) (node (lf 8781505959783715651750) (lf 7969669056758351577100) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 8191327264458147414166) (lf 3506547)) (node (node (lf 14161191059) (lf 116556689129556) (lf 14161191059) (lf 14161191059)) (node (lf 66524816023607) (lf 7969822193439333613606) (lf 66524816023607) (lf 66524816023607)) (lf 15101264080) (lf 8053932043)) (node (node (lf 14698111123) (lf 1103490769752735756) (lf 14698111123) (lf 14698111123)) (lf 14295801989) (lf 16577642678) (lf 864791188308672552)) (node (node (lf 88858040197222780681601030) (lf 1103503966845255736) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 7449862223) (lf 3506485) (lf 1008900881376870444)))) (node (node (node (node (lf 1106053) (lf 864790091615698996) (lf 1106053) (lf 1106053)) (node (lf 10994736874783047434250) (lf 1103512765085892696) (lf 10994736874783047434250) (lf 10994736874783047434250)) (lf 15101206733) (lf 3490125)) (node (node (lf 112711552835717) (lf 963875881427320896) (lf 112711552835717) (lf 112711552835717)) (node (lf 1482931) (lf 6789140490831622602772) (lf 1482931) (lf 1482931)) (lf 123159866687700) (lf 85771236081692)) (node (node (lf 954862087519248530) (lf 119854821326938) (lf 954862087519248530) (lf 954862087519248530)) (lf 12819194011) (lf 15906480301) (lf 810733701679185948)) (node (node (lf 4228112411) (lf 1103500666028621846) (lf 4228112411) (lf 4228112411)) (lf 14564335753) (lf 3227913) (lf 1008923970718318632))) (node (node (node (lf 2483101701) (lf 981883681659109428) (lf 2483101701) (lf 2483101701)) (node (lf 95119232770189) (lf 6125057697579801018376) (lf 95119232770189) (lf 95119232770189)) (lf 14698602707) (lf 3359067)) (node (node (lf 1695879) (lf 954875279644983372) (lf 1695879) (lf 1695879)) (node (lf 1098979476296319124) (lf 7453223278585886048278) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 69825498701911) (lf 100064887242806)) (node (node (lf 2214780949) (lf 8053932134) (lf 2214780949) (lf 2214780949)) (lf 12819292319) (lf 974931) (lf 954848889755303964)) (node (node (lf 2617548835) (lf 1103512761596231716) (lf 2617548835) (lf 2617548835)) (lf 1679437) (lf 3244315) (lf 7822230229749414133804))) (node (node (node (lf 13221798021) (lf 864791191127326774) (lf 13221798021) (lf 13221798021)) (node (lf 7449468967) (lf 7305577262904345001996) (lf 7449468967) (lf 7449468967)) (lf 1761367) (lf 3359083)) (node (node (lf 9731940489) (lf 963886876543598676) (lf 9731940489) (lf 9731940489)) (node (lf 7010591510958326464662) (lf 7231952429390097743908) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 6510338137) (lf 119854821228551)) (node (node (lf 3825475593) (lf 1103490769484300296) (lf 3825475593) (lf 3825475593)) (lf 13624713411) (lf 2023543) (lf 94566053412904)) (node (node (lf 55528357437477) (lf 1103486374122078256) (lf 55528357437477) (lf 55528357437477)) (lf 1062962225558880396) (lf 3195179) (lf 864785694911365164))) (node (node (node (lf 221195) (lf 100064014663734) (lf 221195) (lf 221195)) (node (lf 35737416605737) (lf 828739301008474124) (lf 35737416605737) (lf 35737416605737)) (lf 9076798001593970114710) (lf 3408249)) (node (node (lf 12013756563) (lf 981902374967394390) (lf 12013756563) (lf 12013756563)) (lf 35737953542185) (lf 7181492323) (lf 8456699915)) (node (node (lf 18143888236557) (lf 1103472078591655956) (lf 18143888236557) (lf 18143888236557)) (lf 12027736550504384708614) (lf 8523735135) (lf 100062269456424)) (node (node (lf 819750800901554310) (lf 1103496270666399806) (lf 819750800901554310) (lf 819750800901554310)) (lf 13893198023) (lf 3350935) (lf 94566456524844)))) (node (node (node (node (lf 1597573) (lf 918833288083767348) (lf 1597573) (lf 1597573)) (node (lf 783720904639398026) (lf 6051198663690790535176) (lf 783720904639398026) (lf 783720904639398026)) (lf 15101206673) (lf 3244369)) (node (node (lf 7527046280383705464964) (lf 981890280339488832) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12282388643) (lf 6494001592850987663380) (lf 12282388643) (lf 12282388643)) (lf 1558297154224275482) (lf 9060728872)) (node (node (lf 1237015) (lf 119855224127578) (lf 1237015) (lf 1237015)) (lf 12752076954) (lf 13503584176538181550126) (lf 819740902141902876)) (node (node (lf 6375858207) (lf 134704670638112) (lf 6375858207) (lf 6375858207)) (lf 1663051) (lf 3195149) (lf 119855223881768))) (node (node (node (lf 4630618117) (lf 1008905280631341108) (lf 4630618117) (lf 4630618117)) (node (lf 1062946280693907596) (lf 6789149491433807593480) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 48933972369477) (lf 3162463)) (node (node (lf 7600842271574581133446) (lf 981896877409255500) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 31339772698647) (lf 7969741119849947774998) (lf 31339772698647) (lf 31339772698647)) (lf 123710025195735) (lf 105562445381696)) (node (node (lf 2214780937) (lf 1103458883646619656) (lf 2214780937) (lf 2214780937)) (lf 4362543137) (lf 679987) (lf 981870488727535644)) (node (node (lf 11476967587) (lf 1103486373450989606) (lf 11476967587) (lf 11476967587)) (lf 44535388872717) (lf 3391773) (lf 810742497637990444))) (node (node (node (lf 188423) (lf 918834387998048310) (lf 188423) (lf 188423)) (node (lf 12819243183) (lf 8191020978444014092300) (lf 12819243183) (lf 12819243183)) (lf 103367511432038939215151126) (lf 3506539)) (node (node (lf 14026940553) (lf 1008922871475208276) (lf 14026940553) (lf 14026940553)) (node (lf 9076653869361651826838) (lf 8781532974780047196196) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 6510338081) (lf 123154631426144)) (node (node (lf 1269787) (lf 1103503963624030216) (lf 1269787) (lf 1269787)) (lf 14161633475) (lf 8121147447) (lf 918833285130780712)) (node (node (lf 99517413499013) (lf 1103496269726875696) (lf 99517413499013) (lf 99517413499013)) (lf 5436465223) (lf 3522861) (lf 954857685848326188))) (node (node (node (lf 1269899) (lf 100064014712886) (lf 1269899) (lf 1269899)) (node (lf 11215908654132681310224) (lf 8191093036038052151308) (lf 11215908654132681310224) (lf 11215908654132681310224)) (lf 5973401685) (lf 3539321)) (node (node (lf 3557007381) (lf 117655798054998) (lf 3557007381) (lf 3557007381)) (lf 66524279119913) (lf 1603336999258325028) (lf 85768618180636)) (node (node (lf 1279038238836817932) (lf 1103486372243030036) (lf 1279038238836817932) (lf 1279038238836817932)) (lf 14564253893) (lf 1040505) (lf 1008911876090232872)) (node (node (lf 26940786663461) (lf 1103496271069052996) (lf 26940786663461) (lf 26940786663461)) (lf 16040714439) (lf 3162439) (lf 94566456688684))))) (node (node (node (node (node (lf 286725) (lf 819754096684089396) (lf 286725) (lf 286725)) (node (lf 31338833174537) (lf 1103500669249847366) (lf 31338833174537) (lf 31338833174537)) (lf 1513262256791076880) (lf 3342663)) (node (node (lf 80999653353768227677749252) (lf 918839885556187200) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12953460909) (lf 6789077440436839301140) (lf 12953460909) (lf 12953460909)) (lf 6510288981) (lf 3178881)) (node (node (lf 117108525670547) (lf 117656200757334) (lf 117108525670547) (lf 117108525670547)) (lf 8120639529) (lf 61030076604459) (lf 774704904525938716)) (node (node (lf 86321998758028) (lf 1103503964429336596) (lf 86321998758028) (lf 86321998758028)) (lf 1777863) (lf 794689) (lf 112158239719464))) (node (node (node (lf 1335435) (lf 954862083894837300) (lf 1335435) (lf 1335435)) (node (lf 26941055082509) (lf 675614713043927048) (lf 26941055082509) (lf 26941055082509)) (lf 6107603027) (lf 3424597)) (node (node (lf 81605370723245044590002182) (lf 105561572802624) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1387139475112869924) (lf 7231979442191768993812) (lf 1387139475112869924) (lf 1387139475112869924)) (lf 122060489244874) (lf 864790088797028359)) (node (node (lf 118209782145171) (lf 123153356243040) (lf 118209782145171) (lf 118209782145171)) (lf 11732696719620923899934) (lf 1958065) (lf 864776897073512476)) (node (node (lf 14966579351) (lf 1103486373316771876) (lf 14966579351) (lf 14966579351)) (lf 120410416455883) (lf 3211535) (lf 8456536104))) (node (node (node (lf 11074084997) (lf 98964503052340) (lf 11074084997) (lf 11074084997)) (node (lf 3288719399) (lf 6051198665889813790732) (lf 3288719399) (lf 3288719399)) (lf 1531270608053633044) (lf 3391845)) (node (node (lf 5435957261) (lf 112158239932492) (lf 5435957261) (lf 5435957261)) (node (lf 105015777091735) (lf 6789149501329412243482) (lf 105015777091735) (lf 105015777091735)) (lf 1008928926708973774) (lf 112159246762060)) (node (node (lf 5973155863) (lf 1103472077786349576) (lf 5973155863) (lf 5973155863)) (lf 106115624272048) (lf 2023635) (lf 85770363502620)) (node (node (lf 15235080355) (lf 1103500667102363686) (lf 15235080355) (lf 15235080355)) (lf 114912724082885) (lf 3277089) (lf 819749698234925100))) (node (node (node (lf 1368199) (lf 963870382527004726) (lf 1368199) (lf 1368199)) (node (lf 12819226791) (lf 7231799293808627335180) (lf 12819226791) (lf 12819226791)) (lf 122609976631495) (lf 3359091)) (node (node (lf 10134659219) (lf 116556286443604) (lf 10134659219) (lf 10134659219)) (node (lf 66524279136309) (lf 7305739406784581795878) (lf 66524279136309) (lf 66524279136309)) (lf 15101313240) (lf 8456536075)) (node (node (lf 10537361555) (lf 1103478675124649996) (lf 10537361555) (lf 10537361555)) (lf 11953868503918561476612) (lf 7986798647) (lf 98962892029992)) (node (node (lf 810742502000967812) (lf 1103490772705525816) (lf 810742502000967812) (lf 810742502000967812)) (lf 7449731147) (lf 3391797) (lf 981879284820557868)))) (node (node (node (node (lf 548883) (lf 8043645206227906461748) (lf 548883) (lf 548883)) (node (lf 31339370061833) (lf 1103500669920936016) (lf 31339370061833) (lf 31339370061833)) (lf 15101206735) (lf 3375437)) (node (node (lf 95118293082253) (lf 954868682172563520) (lf 95118293082253) (lf 95118293082253)) (node (lf 1466419) (lf 972858889278324756) (lf 1466419) (lf 1466419)) (lf 14564384981) (lf 954848891969896476)) (node (node (lf 117110136283269) (lf 1008926171754922074) (lf 117110136283269) (lf 117110136283269)) (lf 12886417590) (lf 1630361895557480490) (lf 7084360458003596869660)) (node (node (lf 2214846487) (lf 1103489670912180246) (lf 2214846487) (lf 2214846487)) (lf 14564237449) (lf 3227907) (lf 116555078336552))) (node (node (node (lf 7158066364012550996100) (lf 963869283015376948) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1351106279510409228) (lf 738665108095631368) (lf 1351106279510409228) (lf 1351106279510409228)) (lf 14698586323) (lf 3359063)) (node (node (lf 1695889) (lf 105561572851776) (lf 1695889) (lf 1695889)) (node (lf 1387139475112755220) (lf 972859988789952534) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 1826911) (lf 98964099989515)) (node (node (lf 963870385950048390) (lf 8053932132) (lf 963870385950048390) (lf 963870385950048390)) (lf 106115691372719) (lf 1712305) (lf 918820093944234012)) (node (node (lf 6510092321) (lf 1103496268921569316) (lf 6510092321) (lf 6510092321)) (lf 981897982156300426) (lf 3326223) (lf 8456699944))) (node (node (node (lf 13221601413) (lf 7527136373262611120182) (lf 13221601413) (lf 13221601413)) (node (lf 4228243499) (lf 6789068428839538032652) (lf 4228243499) (lf 4228243499)) (lf 1098997070630109332) (lf 3539301)) (node (node (lf 3288604689) (lf 112158642733132) (lf 3288604689) (lf 3288604689)) (node (lf 100617327796375) (lf 8191102056431446442020) (lf 100617327796375) (lf 100617327796375)) (lf 1004422578034032798) (lf 116557293273172)) (node (node (lf 3825377289) (lf 1103483072902791176) (lf 3825377289) (lf 3825377289)) (lf 5033730115) (lf 1108019663920054450) (lf 85770363666460)) (node (node (lf 1351717) (lf 1103500667370799146) (lf 1351717) (lf 1351717)) (lf 130305886822541) (lf 3227943) (lf 864785693166534700))) (node (node (node (lf 9740061023700435124228) (lf 1008906380142968886) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1450033) (lf 8191029985643268849676) (lf 1450033) (lf 1450033)) (lf 9076798002144061571222) (lf 3539315)) (node (node (lf 10403111059) (lf 116556689244244) (lf 10403111059) (lf 10403111059)) (node (lf 3825655849) (lf 8191183122324250886182) (lf 3825655849) (lf 3825655849)) (lf 1859683) (lf 9060728938)) (node (node (lf 8043492070650799079562) (lf 1103492968776024076) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 954875284410613892) (lf 1693419988264353848) (lf 918834384642424872)) (node (node (lf 88859811084653856798556166) (lf 1103512762938409016) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 14027448523) (lf 3522869) (lf 1008900882584829996)))) (node (node (node (node (lf 1138821) (lf 864790092555223092) (lf 1138821) (lf 1138821)) (node (lf 11745468587) (lf 5460866824533992112136) (lf 11745468587) (lf 11745468587)) (lf 123709085556881) (lf 3539277)) (node (node (lf 112711552966797) (lf 963875881829974080) (lf 112711552966797) (lf 112711552966797)) (node (lf 12148170915) (lf 7231862348601457147924) (lf 12148170915) (lf 12148170915)) (lf 1794139) (lf 85770967695388)) (node (node (lf 954862087049461892) (lf 119855223980122) (lf 954862087049461892) (lf 954862087049461892)) (lf 12013887643) (lf 1957999) (lf 810733702887145500)) (node (node (lf 6375596059) (lf 1103503964563554326) (lf 6375596059) (lf 6375596059)) (lf 1712265) (lf 3293449) (lf 117655797940264))) (node (node (node (lf 4630585349) (lf 981883682867068980) (lf 4630585349) (lf 4630585349)) (node (lf 97318390243469) (lf 6493992579054663139336) (lf 97318390243469) (lf 97318390243469)) (lf 14430134419) (lf 3391835)) (node (node (lf 1433759) (lf 963882478497087564) (lf 1433759) (lf 1433759)) (node (lf 1098977826827436180) (lf 7674584207470803320854) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 69825364451415) (lf 100064887291958)) (node (node (lf 1543675913) (lf 8456585318) (lf 1543675913) (lf 1543675913)) (lf 864796144030826654) (lf 974899) (lf 954848890963263516)) (node (node (lf 2885984291) (lf 1103475378334548006) (lf 2885984291) (lf 2885984291)) (lf 44535388921925) (lf 3277083) (lf 7896017206044386557996))) (node (node (node (lf 7231862348606289805445) (lf 864791192066850870) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 7449600047) (lf 7453151215494289850380) (lf 7449600047) (lf 7449600047)) (lf 52232775721031) (lf 3391851)) (node (node (lf 11879456909) (lf 963886876946251860) (lf 11879456909) (lf 11879456909)) (node (lf 9076653869361651925158) (lf 7969822192339821985828) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 53332690018337) (lf 119856096542810)) (node (node (lf 5972959241) (lf 1103492968507588616) (lf 5972959241) (lf 5972959241)) (lf 14161584323) (lf 8523817079) (lf 94566456066088)) (node (node (lf 55528894308389) (lf 1103489672657010736) (lf 55528894308389) (lf 55528894308389)) (lf 1062963875027648652) (lf 3375405) (lf 918828890037256236))) (node (node (node (lf 352267) (lf 100063612026934) (lf 352267) (lf 352267)) (node (lf 26941055115281) (lf 6125057699778824273932) (lf 26941055115281) (lf 26941055115281)) (lf 1777753) (lf 3449251)) (node (node (lf 14161240211) (lf 1008923970986836054) (lf 14161240211) (lf 14161240211)) (lf 4362543157) (lf 15235301538) (lf 9329164408)) (node (node (lf 15944730714125) (lf 1103473178103300116) (lf 15944730714125) (lf 15944730714125)) (lf 12027736550504854511622) (lf 8523735103) (lf 100063611633704)) (node (node (lf 95668720124038) (lf 1103500668712976446) (lf 95668720124038) (lf 95668720124038)) (lf 14966972619) (lf 3547567) (lf 94566053888044)))) (node (node (node (node (lf 1204359) (lf 918833288486420532) (lf 1204359) (lf 1204359)) (node (lf 1417261) (lf 6124985639985762959368) (lf 1417261) (lf 1417261)) (lf 1712273) (lf 3260753)) (node (node (lf 7527046286980976582794) (lf 1008911876358930496) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12282388627) (lf 6789149498030877360148) (lf 12282388627) (lf 12282388627)) (lf 1558297154224209946) (lf 8456044555)) (node (node (lf 5838659603) (lf 123153356193888) (lf 5838659603) (lf 5838659603)) (lf 11946770586) (lf 16040706222) (lf 819740902544556060)) (node (node (lf 10671579287) (lf 1103473179177041956) (lf 10671579287) (lf 10671579287)) (lf 58829979623499) (lf 3244301) (lf 123152013983784))) (node (node (node (lf 4630683653) (lf 1008905281033994292) (lf 4630683653) (lf 4630683653)) (node (lf 1062944631225090188) (lf 6789194527430081380360) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 48933972254741) (lf 3277151)) (node (node (lf 1187857) (lf 1008918474770874444) (lf 1187857) (lf 1187857)) (node (lf 34638307581975) (lf 7453367393773962166294) (lf 34638307581975) (lf 34638307581975)) (lf 123710025195727) (lf 105562176995392)) (node (node (lf 3825475607) (lf 1103463281693196296) (lf 3825475607) (lf 3825475607)) (lf 106115691389105) (lf 1666396739890462770) (lf 981870489130188828)) (node (node (lf 12013838499) (lf 1103489671985922086) (lf 12013838499) (lf 12013838499)) (lf 1495239061920104516) (lf 3440925) (lf 810742497772208172))) (node (node (node (lf 319495) (lf 7896161326730020814902) (lf 319495) (lf 319495)) (node (lf 16040468655) (lf 8781316788803793485836) (lf 16040468655) (lf 16040468655)) (lf 119311441748119) (lf 3539307)) (node (node (lf 14027202705) (lf 1008922872817385556) (lf 14027202705) (lf 14027202705)) (node (lf 9076653868811560468630) (lf 6789167522324991524902) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 6510288977) (lf 123154363039840)) (node (node (lf 10404098780955983101962) (lf 1103512759717183496) (lf 10404098780955983101962) (lf 10404098780955983101962)) (lf 15235375299) (lf 8523800679) (lf 954862082686615592)) (node (node (lf 810742502000967812) (lf 1103500667773452336) (lf 810742502000967812) (lf 810742502000967812)) (lf 6376005711) (lf 3178801) (lf 954857687056285740))) (node (node (node (lf 1400971) (lf 100064014827574) (lf 1400971) (lf 1400971)) (node (lf 106114751783085) (lf 8781388846397831544844) (lf 106114751783085) (lf 106114751783085)) (lf 66526963769431) (lf 3187075)) (node (node (lf 5704491029) (lf 117656200708182) (lf 5704491029) (lf 5704491029)) (lf 8120639541) (lf 195719848296484) (lf 85769960357916)) (node (node (lf 1279039888305586188) (lf 1103489670777962516) (lf 1279039888305586188) (lf 1279039888305586188)) (lf 1630405) (lf 1040481) (lf 105559827677224)) (node (node (lf 31338833174565) (lf 1103500669115629636) (lf 31338833174565) (lf 31338833174565)) (lf 16040845519) (lf 3211591) (lf 7084369478396991160372))))) (node (node (node (node (node (lf 548869) (lf 7527136372163099492404) (lf 548869) (lf 548869)) (node (lf 31339370061861) (lf 1103503967784779846) (lf 31339370061861) (lf 31339370061861)) (lf 123709085573325) (lf 3162443)) (node (node (lf 81000833945388945089052676) (lf 7896161332227578953792) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11879686289) (lf 7969669061156398088212) (lf 11879686289) (lf 11879686289)) (lf 8120901717) (lf 810733703893778460)) (node (node (lf 117110136283283) (lf 117656200872022) (lf 117110136283283) (lf 117110136283283)) (lf 106115288719541) (lf 1630363545429098570) (lf 774704904660156444)) (node (node (lf 10537304204) (lf 134700240994326) (lf 10537304204) (lf 10537304204)) (lf 1630345) (lf 1729451534196670528) (lf 112158642372648))) (node (node (node (lf 1335443) (lf 954862085102796852) (lf 1335443) (lf 1335443)) (node (lf 1351106279510458404) (lf 6051207670890045292552) (lf 1351106279510458404) (lf 1351106279510458404)) (lf 5704933395) (lf 3473749)) (node (node (lf 1187979) (lf 105561170165824) (lf 1187979) (lf 1187979)) (node (lf 1387139475112869908) (lf 8191237155624174780436) (lf 1387139475112869908) (lf 1387139475112869908)) (lf 122060489244826) (lf 954862086109429812)) (node (node (lf 118209782210711) (lf 123153758896224) (lf 118209782210711) (lf 118209782210711)) (lf 12953575607) (lf 1941713) (lf 864776898415689756)) (node (node (lf 14966841503) (lf 1103489671851704356) (lf 14966841503) (lf 14966841503)) (lf 120410282221763) (lf 3244303) (lf 8053899304))) (node (node (node (lf 13221568645) (lf 98964100431924) (lf 13221568645) (lf 13221568645)) (node (lf 4228259887) (lf 6124985642184786214924) (lf 4228259887) (lf 4228259887)) (lf 1531272257522401300) (lf 3424613)) (node (node (lf 2214731785) (lf 112158642585676) (lf 2214731785) (lf 2214731785)) (node (lf 135802505339063) (lf 828753594659684384) (lf 135802505339063) (lf 135802505339063)) (lf 1008928926708973726) (lf 116557293224020)) (node (node (lf 2214764553) (lf 1103473177297993736) (lf 2214764553) (lf 2214764553)) (lf 12953518256) (lf 2023603) (lf 85769960865820)) (node (node (lf 12013887651) (lf 1103503965637296166) (lf 12013887651) (lf 12013887651)) (lf 114912724082829) (lf 3326241) (lf 819749698637578284))) (node (node (node (lf 1630343) (lf 963870383869182006) (lf 1630343) (lf 1630343)) (node (lf 16040452263) (lf 7453160222693544607756) (lf 16040452263) (lf 16040452263)) (lf 122609976533143) (lf 3391859)) (node (node (lf 10403094675) (lf 116556689096788) (lf 10403094675) (lf 10403094675)) (node (lf 35737953558569) (lf 7453313359374526644262) (lf 35737953558569) (lf 35737953558569)) (lf 15101313232) (lf 9060679782)) (node (node (lf 14698127515) (lf 1103483073171226636) (lf 14698127515) (lf 14698127515)) (lf 14295802051) (lf 7986667575) (lf 98964099989544)) (node (node (lf 98967590576260) (lf 1103496270263746616) (lf 98967590576260) (lf 98967590576260)) (lf 6375989319) (lf 3424565) (lf 981879285223211052)))) (node (node (node (node (lf 548899) (lf 8265006135112823734324) (lf 548899) (lf 548899)) (node (lf 10920724715757726105608) (lf 1103503968455868496) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 15101206733) (lf 3440973)) (node (node (lf 112710479126669) (lf 954868682575216704) (lf 112710479126669) (lf 112710479126669)) (node (lf 3691421747) (lf 6125057704176870785044) (lf 3691421747) (lf 3691421747)) (lf 15101272279) (lf 954848892238331932)) (node (node (lf 810733704834072708) (lf 119854821310554) (lf 810733704834072708) (lf 810733704834072708)) (lf 12886417588) (lf 1941709) (lf 7527082315773431414812)) (node (node (lf 4228128799) (lf 1103492969447112726) (lf 4228128799) (lf 4228128799)) (lf 1613961) (lf 3318163) (lf 116556286296104))) (node (node (node (lf 1089541) (lf 963869284357554228) (lf 1089541) (lf 1089541)) (node (lf 97318390292645) (lf 828737101985218568) (lf 97318390292645) (lf 97318390292645)) (lf 14295916739) (lf 3408215)) (node (node (lf 1302667) (lf 105561572966464) (lf 1302667) (lf 1302667)) (node (lf 101716973625493) (lf 6493992586751244533782) (lf 101716973625493) (lf 101716973625493)) (lf 53332690034775) (lf 98965107228724)) (node (node (lf 963870386419851398) (lf 8456585316) (lf 963870386419851398) (lf 963870386419851398)) (lf 106115691372703) (lf 130857723101360) (lf 918820094346887196)) (node (node (lf 87046201075363972919820304) (lf 1103500666968145956) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 981896882577490058) (lf 3162395) (lf 7084360466799689891884))) (node (node (node (lf 11074183301) (lf 8043645207327418089526) (lf 11074183301) (lf 11074183301)) (node (lf 7449468971) (lf 7010429357724455305228) (lf 7449468971) (lf 7449468971)) (lf 1098995421161226388) (lf 3359079)) (node (node (lf 5436088337) (lf 8265105231896812109908) (lf 5436088337) (lf 5436088337)) (node (lf 105015642742935) (lf 6789194542823244169252) (lf 105015642742935) (lf 105015642742935)) (lf 1843297) (lf 117656804851798)) (node (node (lf 5972860937) (lf 1103486371437723656) (lf 5972860937) (lf 5972860937)) (lf 5033746499) (lf 2007253) (lf 864785690750451752)) (node (node (lf 55528088969251) (lf 1103512761998884906) (lf 55528088969251) (lf 55528088969251)) (lf 1062963875027697860) (lf 3309863) (lf 864785693569187884))) (node (node (node (lf 79174032212100) (lf 1008906380545622070) (lf 79174032212100) (lf 79174032212100)) (node (lf 26941189365801) (lf 6789095450437302304780) (lf 26941189365801) (lf 26941189365801)) (lf 9076770979996205891734) (lf 3252619)) (node (node (lf 12013723795) (lf 981902373222563926) (lf 12013723795) (lf 12013723795)) (node (lf 66524279136297) (lf 8781478932684030279718) (lf 66524279136297) (lf 66524279136297)) (lf 6913040483) (lf 8456585227)) (node (node (lf 1286173) (lf 1103464382010146836) (lf 1286173) (lf 1286173)) (lf 12027664488512300269574) (lf 2007277) (lf 963870381587218472)) (node (node (lf 88859811120685952419553286) (lf 1103489673596534846) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 14966989007) (lf 3359031) (lf 1008900882987483180)))) (node (node (node (node (lf 1204357) (lf 864790092957876276) (lf 1204357) (lf 1204357)) (node (lf 11611234467) (lf 5534689829625983565832) (lf 11611234467) (lf 11611234467)) (lf 14027432081) (lf 3178833)) (node (node (lf 6346382602072256233604) (lf 981890278594658368) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12148170899) (lf 7305649324896429572116) (lf 12148170899) (lf 12148170899)) (lf 52232909840411) (lf 9060679720)) (node (node (lf 7822230220957683957892) (lf 119854821359706) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 12752142506) (lf 69826438324327) (lf 810733703289798684)) (node (node (lf 4228112407) (lf 134701180551200) (lf 4228112407) (lf 4228112407)) (lf 1777801) (lf 3326217) (lf 117656200593448))) (node (node (node (lf 1409392645) (lf 981883683269722164) (lf 1409392645) (lf 1409392645)) (node (lf 130303739076749) (lf 6789140484234552836104) (lf 130303739076749) (lf 130303739076749)) (lf 14698569875) (lf 3440987)) (node (node (lf 1695903) (lf 963882478899740748) (lf 1695903) (lf 1695903)) (node (lf 1098979476296204436) (lf 8191093041535610290198) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 105784551419033653416149022) (lf 105562176946240)) (node (node (lf 3825393685) (lf 8456700006) (lf 3825393685) (lf 3825393685)) (lf 1581121) (lf 811091) (lf 954848891365916700)) (node (node (lf 2886000675) (lf 1103478676869480486) (lf 2886000675) (lf 2886000675)) (lf 44535388921869) (lf 3326235) (lf 8043591158634331406380))) (node (node (node (lf 1105927) (lf 864791192469504054) (lf 1105927) (lf 1105927)) (node (lf 11879702699) (lf 7674512144379207122956) (lf 11879702699) (lf 11879702699)) (lf 48934106488855) (lf 3441003)) (node (node (lf 14026940557) (lf 981901275053113428) (lf 14026940557) (lf 14026940557)) (node (lf 9076653869361651925142) (lf 7674728330355460833316) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 6510338129) (lf 123154362990688)) (node (node (lf 5973155873) (lf 1103496267042521096) (lf 5973155873) (lf 5973155873)) (lf 15235326147) (lf 8121147495) (lf 819754091852234792)) (node (node (lf 55528894341157) (lf 1103490772168654896) (lf 55528894341157) (lf 55528894341157)) (lf 1695823) (lf 3440941) (lf 918828890439909420))) (node (node (node (lf 614411) (lf 100064014680118) (lf 614411) (lf 614411)) (node (lf 11215841098488869093392) (lf 7231862344203410636812) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 53332287348821) (lf 3473785)) (node (node (lf 7748434236364146507923) (lf 1008923972329013334) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 66524816023605) (lf 195719848542276) (lf 774704900767809564)) (node (node (lf 18143888187405) (lf 1103478675661520916) (lf 18143888187405) (lf 18143888187405)) (lf 98531217821735768159698950) (lf 8523604031) (lf 100064014286888)) (node (node (lf 100066766635142) (lf 1103490773510832196) (lf 100066766635142) (lf 100066766635142)) (lf 16040714443) (lf 3195205) (lf 94566053920812)))) (node (node (node (node (lf 1335431) (lf 7896161325630509187124) (lf 1335431) (lf 1335431)) (node (lf 26941055131685) (lf 6493920521460625080328) (lf 26941055131685) (lf 26941055131685)) (lf 15101206673) (lf 3342673)) (node (node (lf 7527046286980775231620) (lf 1008911877701107776) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1466531) (lf 7305739396888977145876) (lf 1466531) (lf 1466531)) (lf 1558295504352788506) (lf 94566053412875)) (node (node (lf 5838725143) (lf 123153758847072) (lf 5838725143) (lf 5838725143)) (lf 104465551409306) (lf 1958125) (lf 7527136358968959959068)) (node (node (lf 12819095707) (lf 1103475378200330276) (lf 12819095707) (lf 12819095707)) (lf 99739700883462732043010058) (lf 3293453) (lf 123153356161064))) (node (node (node (lf 4630814725) (lf 98964100382772) (lf 4630814725) (lf 4630814725)) (node (lf 1062946280693858444) (lf 5534689831825006821388) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 1531272257522516036) (lf 3318163)) (node (node (lf 1140957193) (lf 1008918475173527628) (lf 1140957193) (lf 1140957193)) (node (lf 93696104730989123407855638) (lf 7674728322658879438870) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 123710025195679) (lf 105561572507659)) (node (node (lf 5972959255) (lf 1103464381204840456) (lf 5972959255) (lf 5972959255)) (lf 106115624272048) (lf 2023669) (lf 1008892086491807772)) (node (node (lf 15235063971) (lf 1103490771497566246) (lf 15235063971) (lf 15235063971)) (lf 1495239061920104460) (lf 3490077) (lf 810742498980167724))) (node (node (node (lf 581639) (lf 954863184614424630) (lf 581639) (lf 581639)) (node (lf 11745452199) (lf 6051207673089068548108) (lf 11745452199) (lf 11745452199)) (lf 122610110881991) (lf 3285391)) (node (node (lf 936845489248239752) (lf 1008922873220038740) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 1515577) (lf 6789194543922755797030) (lf 1515577) (lf 1515577)) (lf 53332287299617) (lf 9060679780)) (node (node (lf 85232590831888008332066826) (lf 1103463281961631756) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 1613893) (lf 8523800663) (lf 963869282075574312)) (node (node (lf 98967590576290) (lf 1103503966308384816) (lf 98967590576290) (lf 98967590576290)) (lf 7449747535) (lf 3309873) (lf 954857687458938924))) (node (node (node (lf 1663115) (lf 8043699256020504772672) (lf 1663115) (lf 1663115)) (node (lf 11879702701) (lf 6789149493632830849036) (lf 11879702701) (lf 11879702701)) (lf 6510288983) (lf 3219847)) (node (node (lf 5704687637) (lf 117655798071382) (lf 5704687637) (lf 5704687637)) (lf 4362543145) (lf 56631493189671) (lf 85770363011100)) (node (node (lf 86322065875085) (lf 1103490770289606676) (lf 86322065875085) (lf 86322065875085)) (lf 13356277897) (lf 1040449) (lf 105561169854504)) (node (node (lf 22542605918217) (lf 1103503967650562116) (lf 22542605918217) (lf 22542605918217)) (lf 1712209) (lf 3227975) (lf 7527091336166825705524))))))
set_option maxRecDepth 524288 in
private def p21157 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x69c5ce4b05834e2c120e2c48d085607125dac4df08012e261a5836e970f143c2b84b8181ca04c25afc1a300c62d7a582c26916092d661dd80868a4f149c2b84b518c0e16b42c8860516a12d560de81e096a301b4003836e96130d441bc4685837a079233fc59300d90f362c685e28797035c1e5809a86af19fc2ca435586ae0d542a64237809608dc1e6809a8d0706543034681808618ea33ec67d025519fe2ef82768cfb15a416a4675846e15c216dc02902550b4e169854705b519be5aa83708b9301c42e441e780ba079a0f7c05d03dd162602f85888cdb032c200466b87ba2e0213dc24704f519a603b8b8883e3017c0f84663809e2c2232fc04f16b101b602c806c83d701740f5408980e202220afc07302bd0586039816086e7017c1b9437180be0dc2042c07101090dbe02f836e86ef017c1bb437580be0dd20f6c05d03d90e7e03b839e810f01c4043408b80e2022a109c07504250e8603b83a08cb3018c5a846478cea19a2318c6750c61190633a86468b771a042dd40118cde0042303c67d170d17d633e86068bdb17d42f645db8bea176a2e0c5f50b8118a632086288c27190430945bf8c8216fa329c6630cb1184633186108c93198c324458d8d061632327c6830ca5187e341864e8be717cc30f463d8cbe18f22e2c65f0b89162e33f858a8bef19fc2fb45878d0a161a29ec66d0a791996335853c8b1b199429e40118b1a00422c5c58b00212c4603e8b10875301fc1d4409f80f2027a04dc07901350ad62a882b483e701940f943ab80fe0eaa1d7c07f075d07e603281f8843701f410d444d8a9e1132094c063025104be031812e8263018c098409980f2026204bc079012d027603c809c825b018c096412b80c604aa228c54f08a1112e2a7844a889f153c22742b38aa20aca15bc551056d0ac62a882b081eb01ec07a416d80f605b20dfc551037d2d7e1348b5e9677018c59d45d98cc6176259ec04100c62cf25d9c513079d09e6123827886f3019c1bc4bb18992132c5d7c43309552eb63a5857b0e91182e2f9860a975710441e745af8cfa16ba5d4c1b9174f099c0fa4ba58372078231fc3fb0c7d16a61ca84ea814b16a40524ba38082018459e4ba1891e13aa5cfc04516192e7606e83ef017501be00f801900dd17262e4808897370ff45ae4b99883213aa5cbc5fb0b212e5603282c903f107be0f780a4971701fc5c54b9381ba2e3a5c8c5fd0c1319fc3044b8f80fa095c05d43ad80fe0eb25c6c28701752e2e20783ac876301fc1d84b4380ca096405d466187de133231fc2670a3916ae131851c83ef01940fb451b814a16ac31f86610a35168e0528b430b4516b62d680a4971314141d04b878b4602925c2c0a50b4619f42c8806c83cf079c0f64b7f96fe0292333c6810cce14f25c1c285068509ee19c827a9703136420245cf816e02d428e41ef8b9e07ba5bfc5a90be3197c2f84b3f8022029459f858a88e313642384b7d80c60694230812a8bf319bc2fc4b7b837608ea5bcc0e5166918162f98604968308d40ef45c98b9202920eec04b046606ec0ee45a58b4a02920aec0a516820572238c3dd014a101423885a296ef06e45a34b3181ca018c5984b75885212bc24d4b73895e247a5b8c61f0be616825b7c57b10912d8e5b1893896db123c27246358d0218d25b5c5ab0149188e340862296d31ea42bd87aa96cf104c2974b658af6211a5b1c581124d2d862c1893896bf0fc405d458f81a6163a5aec2690a392d6e385857b0e112cd603181a316692d6615781dc96af009c00b81e083e306dc28081f08b9b19bc2e645938cde164a5a5c35307a92d2645588ad8af622b22cdc67f0b3517762ee8276967314f459c86428ba719fc2e945cf969617322e4c5a30cfa16622c7c0790082025a2c4c5c90b9e16242c785910c062d222d3c5a701492d265a4806c8bff19bc2ff4b558b9e18fc3014b5387ea13325a8c04300dd2d3e03f83ed01752d360dc81f580ca07d25a5c66f0b4d177e2c785de9693001c1b847bd8a2e1ef25a3c26500ca0b0c0f945b58cbe16d25a2c67d0b9116c633f85b09687162430b84028bf719f42fd4b418b622cfe33f85a4967b034c0374b3b81ca04a259cc6830cc92c1e03f8b06966f163c2e746558d02195259ac2c50251079e2e780a50b1e16aa0efc1df0032079a2eec0a50bba19f42d14b338ea615ec3aa4b31834604a2597c06504ca06e40fa4b2d8fe615ec3f841c58a9e0da422541c3838607142a645e58d021792595c55105220aca594c1bd00592c9e02581e08bdf1a0c2f74b25884a1102591c121057d19a6334853c8c67105c29746258cea18922dcc6330d0616e2590c621163f1a0c3194b1d8c4218b6341862c963703ec1534b1986320c6c14f821a8bcf19d42f34b1785120a0405d408f811e060a58ac56708fe2c4e090845a9623097c10d4b0f884610fa232c319063a01f40dd8261043503de233846501ed2c3603080d900dd2c2e03f83f306b20ec2584c10f004e078a0dfc293056106f60de81bf0a992c1e1fa83b0960b0ff405d463b80c201ba2a2c67d0c75131e072811088e319f430b446b88e2151423544c5898e02dc2624b038a8215c2580c39d0a152bfe33986458d02191257ec54115f7144c2b84af9873a127a57bc40b083602ea07ac0f502d92bd6217843100592bce25784290931) (ReplayFast.packedGroup 6 0x15ec40b415d83260572620c05d1881022601c8088959f08145674ca5832a3292650c3031941326e2a78c9a96b303145ac4c638846318a335c0cf0cd509ee066827a8cd30f9433441f1849e07c21aec3d906b90b460d082d09a1b06846684ccd806e3332655c0ed19552f560768bd4977b03645de4d0b85260c5a684c5110a1e341c68480ad013a026c67e801b075d3426288850f1a0e0eb41d58cfd0036027a683ccf91a06026a682c3ad07560d6c5fd4d038032006c680c21b01720eaa2c4c5010b1133fe0b384a899fb059c67dc4a70a960c7267cc0ab015a086c01583aa99ef0ff413180ba99eb0c4c1a146a380e201d435186e519e7075c1154cf18922138a677c167073d33b65f381d717db2fb432e4ceb85320b52674c0ff18c9339e32084f899cb12342254ce384b207e2670c027002e078a66fc1b903ed3376303800b06dd336e064858899b30a4c18c4bdd81ae02722c4cbdd0b1132fe027811697f30d8c61d4b118ac615642af89368e0b0c7411784648df723941b188c48df3010c26346f7837607821cfc42d094d0d761a683b5073d07060e08b1085a30fd465f42cd859a0b4438081d50e090b460e881d30e210b3637b86fb03ae1be20e1c07f00c60b4416681c30a9a0d74016488997f2222423c889e97f311dc23e888c8bef013404b447f877600ec06283db069611fc5c485fd0bfe17dc30d8365090a100223fc3bb0076031423d847f06ca2fe42004cd788f611fc24088dc995314046544aad828e2ab266ac5410a7e11ca669c425087d3346251816c999f166c0424ccd82ee03040434089844a0222665c4ad09cd332609d8a42998f06cc0f54cc58c5617b41564cc383ae33061568c7309f91b7600e80130aa2153c08a46d78dae15ec36e46718ada16343384cbf8946132265ec57d0de132ee289809507a932161a7839e8887159c2118c8508852f76007800517b932e627784f6996f0a141a34cb58b2217ec1b74bdf97be021a659c3cd054932c663984f6995f30446104145944a05145174a8b944204f450b4a29826628a2542ca8b02a604ec0a38a84951732bc5458141150532be09a814d155532b60b38180959f080c0ff8ace83e718ec00c81f28647063c19145898b1207b2655c19d08c604aa654c25303d919fe33f861a994f02b4055851c87530d4c1d44ca5892e0582651c35d0a992f5e1d28bd699430bfc17a8766993f105427348238ca618e2398c64f0bc51a9e09582dc8cf717b433d856c8d1b1a3407d80ff0e611a3638880fd10451a1e353868701fe1a32353c0fd01f61a9a64ec0630256008c05d4c9b885615a42a64c9989e213da62dc5330a6a316a64bc1830302012404d4c958c26192a60bcc170a0d324e14b81070569324627886430c9e141a647c513012a08ea646c04d013d322e2788c8989f23046608864c990f00c42e44c858c4218b422d4c8381fa3192640c54f170d2afe0e984fc94d303e42204a65957e29a41da8a64957f0edc1dc8abe8b0f181c2c34c7f86c6074c53b4c7d881e13aa63dc3630ccb199463cc629087d2a265458a8902e62932635c50f18d531de248844a98eb13e4639c6490bd1314e03c807d050a314a58dc28f163531c614782a698df122c6004c6d890e15b2635c07f00f2104c1e84c6983a63132633c6290cf215b2354c11503091a3e1ce84988d131a2407e80fb0d511a2634480ff0d1d2c8e2b38b2298cb108c23d844098c7159c090847b01fa318622d8b1d0881317e1ce850c98bb109424280ff18b711041538c598bda18aa62bc2af0615315603c807b0305314e288823a98a3192427b4c4f83a63082626c4f109f1312e2a88570989312c424d4c4784be31160e081f4969b09645a64c43838e07242a64b918a9a072418e43a187c20d3c1bb8b9107413106128819b0b4d30fe165812895a303240658ad0987b10cc5fd4be388562f8a61dc4f109f530e661680bb00f60c7261bc3b7076a294261ac6250cad30ce52c8143147d30c624b839e985f013c08a4c2d80fa098405d4c2b80a600b2614c2830a26024411d4c27833a03b40984c25864e0a6418b4c23812a061a5cec347173a13aa610c4ef09f1307e30f86428233191427c41138232005c0894c1d84c20cd260dc4bd07553066216844a982f13dc60ac6410cad2ff65fe83c09827035c04d4c118bda0a92607c61107813036216844c98170a4c18e4c098c46191427b8537087d301e216844e980b0a4c15a42d78ad20b5a601c6530a193006215844c8bab193c2ea4bff87fe11d42714bfd8c9e18325fdc167094d2fe62fb861897ef0d7c27b4bf5885a12925c6c27f17192fce08582b497e316fc5f7c10102f52fb62ed822a97d70a142974be98376086a5f3c07700ea2f96278850c97c7042c2264be1884a127a301c05d0c0617fc59b85a7001207b25a5c3ad16960ec25efc59b0bf92f761b88b97972e01b2191c24706720c8a5edc55103c52f6606183b9007602225ebc4c3086612921e9c51307a52f560ce812897a710cc25d84a497a3077c0f08295056513d627a854c8a4314842b84bcf8a9e15c25e6c07903092f2e288857082bb01d4126815c979318dc24c4bc784b60a2a5e2c29105612f0e1ee8606978314a42b84bbf834a04a25decb35002e18ea5ddc3df0b4514ae295857097730cd414c831c976f0cac05d4b9d84b6)) (q (ReplayFast.packedGroup 6 0x303c2f44b7f8ae21fdc5bf88c892f71fe44bd887a9a6b17b415540c182020e6c0604bfd8fae216c4bdc1d7051e0aaa2c3c8bd0afa23322bbc9310afa2472060c337042215c45fe854112fe25d44c2895f17ca129c02f83e700e219740ad83130b8205e44bd84db018206442bb82510b0d2ff62b887f111822dfe041895e96df211c1cd87bf107e2ff440d43259a0e07041088d4d07362dbc08083250af61fe469a88ca8d470a641938318864b0404108857b1ace2f9432b865d0bce17042ed8d190d460cdc2b8854112fe25d44c2895f094e017c1f3815b062605e44bd819101820c941288b7e9acf1fcc4618d35810634064af857096df2dbc680857b103a21045fec08306c62ff45f24d018f7634d43d8433b8126035c6818d071a020cec6b386a90e4d359e2bf874d0d53059c3544d01812608441cd833b1a02220c455881511461f446b1c4f106c62f940eb8c1509f53406049833b04220e6c6ab8b491a9615fc3fd893117db075c0418bed17c90a2e145880e867708441cd8d551691035e01380291a01024e0498d2b0676358c06b87289ac7024c695833b1ac6035c5a44d639a56035c6a58d63020235666ac8d318b0634c26b1cd631aae35a42bf88a306c6359c0ea877e9ad324c41b18d6703aa1eb26b1c5830af6221445283631ac6359e5fc8d658c9619342f686291abf357c1554d6383aa1e024b4c2f712d135861f684e281af0a1440782390476012c04c80ab01ae14745f54d5f8a7611126aec629088d356e5fc8c9507810cee049833b0e520a1440783ab06b6129c1898b829a47348c2be858111d92a962be892492fb0b843bf433b812634ac19d8b49050a203c1d5802900360d4c08b8aa5125a211c464897d0e912a962bd892f1092232c4be874a867708440498d2b07362a942b88541094e056c1898b831a9635546ab833b1ab31d342bf87268677040419d88a317ca0d8c32b865b0c4a184c2238bff07790cee080857f12622f941b186570cba179c31285c1088a05e429d833b054d355e441857f119935562bd8583110a34d44524d518c8213da552c0931a56227c142880f075600a400d8353022e35446a98aa502022a9e3a6857d0e7d2a961d5835304220e6c6aa891d117a24a41b18aa70aee2a94189835b094d35562be8931119a2f941b18657154e189426984469aa7212c2be883a9aa316042bd883d117e1d0448f897d86c604044be8570901f0fb44074437886e05ac2534d4f83aa3082388c363161d1c3e38787111a6b0d8c69a4d4d86b20fcc1d54d2b82ce349233ac057012619d46144d298a8615c2049c057012630a65b2889e977305b45dc4b6182b612724b1c29906660c5a33ac285047208ec69486750762150c014831d062e067c0b64093874a01fc2b88285185215042a182390476129c18b809302d20ca405d801f03c5041603f8af5089611341a98105005923be25988ee8a17005c00d816d016e0ec202bc0570a1608541e2c3c5113e104c65d838b09c5226e44d857f0af6226244dc89b0b06246a285c50b1a561ca6394857f12c51ca6447858311d9142e108839b1a56352c44f841309c611d45a4850b0afe160c48d893116c21d32285c7290af61c9c44c81010a151ca6394889b114a2d860808425186a2f925a4cb490afe2d8244fc89f114316042c1857b1141227e44f857f0b0a24a244fc8af0afa227a285c4250882189c3108653163e142c2b984989a97352c2c181929a97212c2bf88149a93194c5f24d438036078a696c0f9054d00860108d2c878b350c14283c51a5200841d84d4782b62f826a2c30f1345350e04a807f07ee0ec401083531976105c05d8163030534b605983b0878b025403f828517d634a41e284171a5a058c05d4d41888a34fe314864a893f208c24f4d3d833a03b40b64d3b8ce6179431182a71a7314ec2204c35986a11022dcc5b902f934de2f382ac964310945f08b21087d34d62788afd95fa13da699c0fd0e2934c62bd87289a5f104c5a54c03980618e2695c21500fe0a1469483b100420d4c67a8d2b1a5b15c41ea8543082e2edc18c4d2b850a34a403f8091017615c41958543063134a6204880f87ee14ba02bc80f00ad349e141823e95fb3054286480f82ce2bf4253468b8d1620f42bf880e80af015c692cb03094d34661728c7080af015c5b2c41309cd08c65b2884880cb247c2bd891c80af015c1d2807f00ca1b5c20b8d1880cb085c0b5805704620e941d3807f07aa1b5c68c80650059321e60a84f892d30b9442949638af622324b0c8290af6209a357c57b11491a2e2c2857d102d1a1e0738116878f1cdc2bd873480af08c41d283a700fe08740b583150626085c2b880571a3200b420b83d500cb014c143823e80af14fc1d9801300c6019408b82dd078e0f143578d2500ce019403080570d161a1c4c2897b12fa25d44bf893d033600ec12883e7017e1722345c06500c625a44af896112c6040415e868a8d5f1abc2bd86aa878f0194031806100ae0ecc1e38687190d34962c086c6990f26144c0897b12ea24f41ee80c50336094464343c79276257c09a896084630e941e382309a4723742bd88de9a431cfc68fc57b0e81347641d8d1b8af620f268cc21502d202ea68ac53b054d08c61188d149a2f098c2974d158b5614ba689c5550ab62012688c48308ee20ba687c8150327) (q (ReplayFast.packedGroup 6 0x34a418e432597d6352a15fc16f012615ec6a582bf0cea1f042b88841022603f40ef876903a625ca15fc39b075a20741f683f717d61f043b480831082074c6a840d782da2ee418d4093857e322404985110a1e035c15f83c70c1a024c288850f01ae0afc684832511c218540eb87090106044c07d81df14891c2628788b08c2b14443ee43258c1a0afc049850f0a220e6c394857b11c61f7c27881d7064a30943848860864b0844192460d857e2582166c21117c90afe049850f0a220e6c06b82bf175a143c11882cd0c1a1854465857b11911836497857b12590b3628887f90af61fda15fc60d059a0afc38581d706c62fe4325864d0c5217b407f8d5e8e171c2c2bd8d628e5b1894674470b9262160467d891e857f024c288850f01ae0afc307c72f0af61cb215fc60d059a024c287839b0202183c38581d7057d1ec6211858c857f15ec28788c50b0e340c20c865709c6179c3128475057d1c2e2bd88c08c1f040428785111186075c30788cc8e0f04046b28c3a8c1f13c41cd8583110a13e4321864d0c9e17b45f28bfd088f084461242cd8c1a024c288850f01ae0b321decd5d0c950b36288839b0c1e1ec41de8707059a1c2a1dec3630a220e6c08087bb0afa1f54321864b0c9e184c3148d03077a111c5ff87ea8fab0d8c64c47bb8a1e14441cd87bb0ff51d560ea87548f770d8c2788cb104222bf23d8c50f0a221d963eb857b0fa9183e2888b2c8c1b024c288850f01ae0e6c3d885110f76206430687170e260b3668186570c820b32306c36301060f04307860d0c82193c5fc81d30ed2340c3b248198f76143c40e88191a06195c3208c168f771eec42047b18f62024a06bc0d719f9305e2798c171ae30d8c27b4c178a1e1ef640e857b10351eee2bd883e8f63143c288839b0f761ec41b185110f7613c43de8c16990f13c40eb8c8681830a3c2b2858c8127024c0608d6f96ca348a69cc28f054934de63982ac812703040498d2b16ca2a9e3878aa69a2f190c3278d02812703040498d17127215f45b289249a2f15ec2c08b65124d339e0e08cea857f34e41554093812603046b78ce71a2e34dc6b881d716ca13c40808d770afa0afc4364d7789e20afc43e4d3782020e6c6b881d71a6e30a26bac4f118e934de2b88c25064e14fc10881c117ca33ac32b82df1a6d35c65b2833a85e70bcc3d64d1796ca15da673c57b0b0235c46738d1703ae34626b9c515190f321c2834d1989e2040463a8d19055a0bec3bb4d1796ca1fba673c4f10b0215ec2c183a500fe345c0eb8ce70736195c5f28211184a30a268bc7d30d42345c3f74d7196ca247a6b7cd6f16ca354a6b7c57b0b022d9441e4d6d8a960c7a68bcc250d46104c64f8169171e345c05d4d6b84462f923dec7bd0f8135a61e08c9509f518561b180830c290efe3248c9882f30f0464a8c988183030467e8179078e05e41df8c8991d615ec47443bf82f20304049839b1912209c47084f10fba075c458808319ce175c3078657045a0efc283826d07fe14542974d678096027a644c7290af6309441487df11c6218438fc4f103ae1c26147828b85ca32220bcc0c119fa05e45d68093018233f40bc87510736359c384828b0e5a1c7c3a184f103ae2fe4321864f0a0e15cc0ef89b10ae11c7e61287450e3a075c1478bf90c9a17b407f82aa85170e6c38f874d0afe1c9427881d706c60a2c5fc83ab0c8600ac00d83530c9e079456c85730a0d1c7e397857f0e3d359e67e8d310af63094385872f0e8a1c740eb828f19470b94608cc1117f12fc614782e505491d4638b857b0e2905e604980c102f208c41cd875111921fdc041892d06c618524bdc35b19451d46080857b1692232c4978c2506c625ea19dc7fb0afa1fb20bcc09301820cec0bc839b17e204043a880831ab6358e2bb8cfb8832139a3a8c0c1118213c40eb8d57184a216415fc28f18ea0aaa153c1d50ea105e604980c106760e6c5f887d50202358c3f883631ace30942b887c519f6150c147856102b60c5c1908d69054e178c2f585ef0b7e18a415f8179027e111a6b4c2e10ea5359e2bf80930fa1358e04987fa8c2b04041e0860f0c2a18942e0844517de10840ad84a697e304042c1857b1962347c0418bf11ab7075c6a8c3631ab52fc608088a5184a21cc67d8d1902b62fc42f54d1f910a230c61284f103ae31d45fe4cb18af6160c08087d30fe61f5c61284f106c61f1c6588d189a3711e424188f4851702e4056828a9a0713cc28b850686770cec049839b107e206c3df836301060f04307864117f2303e0e9876697db020c1e046a98b02346a19dc09307360cec278857b0f822074041836307823544307433b8af6210206bc0d71a06341c35440c181820cec5f68d2b0e692fb62bd8d2b0e6d0cee060809304220e6c192833b11d208441cd88e117ca19742ed87dd11622dfe0eb808304550cee1cd8093042203044138325864a0cec5b7c57b11d50cee2bd88b30fbe2fb447143258af620a2060c09304220e6c0608d2b064a1d24695833b0e290b361668bf886771cb43a18d630e110c9669580c101260c942bd874a864b08441cd833b06491c3e2c08d1e867715c42a084a702ce15ec385872f1ac61d12192c2110ae2150425381670e1d030619d809301ae340c68381c1042235340b78117064a2dbc08080c116fd25ee3fc897b0106) (ReplayFast.packedGroup 6 0x33e60c08183192f012408a4bb182ce0cac64b80ad19f22ec467f4d2987360d7c1e74c898756006c6444709851e07443844d1f885212bc58a4d198382345e1618316983b0c7460e83189a1300640138c8899e30fd41d54a79837629e2624c8bd190e242c57c892497c331245f088cd073a24e2673c42515f131262128c4899630bc43ab83010ff9327e24488de991304540c04c879216109446e4c79888a2372497c0af125d30a61fa84ca8397007c0e582190175305e03d80250e0d25f617e82f512f9015e02b8baa90ef15542ad855710ed303e351832702c604ac1694bff902e0c043b4431b86320c6c03e8b18979b01ec03e831a965b05943834b19853e0a840164a7d80f62f324bec97d10a929e612b821a90c715642ad886294e3108429d8d2d089d1a9e19382990d4d24be05a81a7163123be497836311951eee612832719cd12c631b863116290fb63188636878315542ad887a854f015c596828b80420afa0f2c4b111dd04160eb82a680430f043dd8117078229c41d683f707da008454c889e80430f0453883af06b6006c01583ad01720a2c01080570736086c0f281050aee227c19d8c2503ae19d42788a790afa21f41478adb091a18dc579890694f313c44368aa5051e2b6c32b4675921615f448d41e5878229c41d7801b005607941d680ad01360fdc1f6828b0aee161c553833b0106075c53d8a7d0cea29e25fec0290036043a5f5c4b5096223da145c3c114e20eb41f6828b09ce045a461c1c1062d0c9614c832501ce0c72383c31d0632098410d428b8782015c3838c81075a0fb42738c81075e00ac1d680b907da0fdc54c821b184a006c010828b020a11d42bd858111861fbc43781d7051e0b945dcc55b175b19ec152428b99020eb41f683f715320ebc01580b9043600a405b816d0d460c74146857b0b02230c3f7886f09e2075c1454707878229c41d683ed0e0d2ce614c8c9a94e3320402b48f5896a23d21e0c0570a9e0e6c2168cef0ae214442878b39078220fc38a881b0f7e13c40418a7106be112c248811694e3303c6b443c180ae33bc1e08b2d154d10de17182a487832ce402b854f0ae214441e08b2d06750f0602b8b3919de10dc2a785710a223424287842d094e29c40ad839b165a161c1e08d03171715f44904adb8bce19041558adb09f50f0632e865b0b82184c1e04a71885a0e6c3fd88cd1262075c04184f11ad20d7c225844f092224a408781ab012629c259ccb3900ae2cb408b4b3980ae2ce46778b2d0e1d2ce602b857b165a2ce25b1caff0ad92ce621684a702b60e6c46184f10a9e15c428785110b0222fc3f789230106075c6b48c2106be192c22785bf01f205ea596c41919e12bf669b8c3a8783020c1e0817b15b70d7c07c844e95b331d41564ad785320cc418b4aa59252340c4904093885a014c027844e80af015c6b7805701260eb41f684e71a452a662888bea952f31e43254963884623c23a7c1d703aa1d3a44ec5810b0611e444843c58b02160c44e40578126015c28783ad07da139c1e246118c22194c5fc8d6b07810f1615f80570a22024c28783c4918724c440cc581123d015e02b80930f751fae07f844080af015c15f470985c20a9202bc09300ae1c243ddc61509cd1c261e284110ae2045c44f839b0e12145429781df0f760cec2bb81d7136219d44d647bb850215c403f839b0af6160448f890d0f421fbc0eb82fb189a268c321833d163e351c58c47098e120cec64385768e1315ec2c0891f190e1fba1e2c117113e0eb41d780b907da0fdc015801b06a6079410d8c25078a0cec2c3857706c6075c56b8adb15b219d626b857312510f162bd8581123e24343d0886f0fde22fc2788363084a2afc147855b1671045e3548d5280af045c049805704fe0a1444d889f084a18546ac84e308ea0f1433a8d5709a624c4343c57f114519d62bd8583114a134c44240578126203c02b83ac8c2b0fb45c5450b86c63022269c363077f0efc313843e80af19d402b8c8e857f2d8c2bd8aa4822f024c15f84d302de08c4080850b0af615f43fb892d124a2d941d683af022e2322285c2bf0126134c118810102de24bc3fc89390b02249c5b283ad075e232c08bc0ad0052006c1a983630106027408b8a5089a7024c0b78675075a0fb41fb8beb16920afe343861516ca142c15f84d3073615f419d857703ae13c44908d1709f1134e04986870c2a2d9428582bf02020e6c48d833b0aee24a40eb84f109f21094321864b163e18a424c84d308811c1e273889e8d0f18540b78093075a0ebc05c80b7005600a410d816d0c19185628582bf02de024c33a83ad07da0fdc5f586870afe355c3bf861511451a1e6ab87ad126218561b181d50e0d142e15f80930c2a1c246148b650b0215ec3f7839b123e13c40eb8d73123e1fbc0eb810102de2c2c68c8c250d46311c491850b0d0e077c385ca8f1532140454b47098b0615ec080816f07360eb41d780b9015a00ac014801b013a079410d81171962347c0418d5b148a07443d2461582de024c1cd8675075a0ebc05c80b707da0fdc0148beb01ae08446aa432585320c744b1816c857f05bc04982bf064a19d430a816f07ee354c1d8801b1a5e327c04b4615907e077c42587bf0ece074c2b889b10ae626ca192c16f01260eb41d780b9016e0fb41fb802b005205b4192821b0c1b)))) (q (q (ReplayFast.packedGroup 6 0xaee15d84db00ae0a641498646857713c402b8299051a152c6b1853d0f8a1f8c3f28567057514f602b828d05260a6427884db0a96358c29e81d715b618dc2be8675120e2bcc640839d0b0d14f6401882f0ace20d415dc4af0852199c3178b1480af0afc02b889f0c221a9c15d84f10ae615ec431842b1a5a1fbc17e8c8103ae12c445f8657073a14341088c2510de0a3c15285e90c9214f461d48638ae615ec27882bb00ae227c308888910c61fba444cc250d4608440ad88f91a5a320421488bf073a300c57c48638d4e075c2b984f10576015c44f86110db7218c2bd88f91a5a21bc2148cb28ae713c402b889f0c221a9c15d87ed1216075c36d842b1252320445e839d0ae612c417c879e8ae718dc32b850d0a0e08442b98b6106391b6e35382bb0fda075c02b889f0c22242c27888f70852222443685670db5222615d8057113e184448588f708523094351821102b624a45f58c81093622f431c839d1a911b6e14786da86d3143c1b48baa80af0afc26d805709c3121c6914057913e13c426d86a705460aec59688890af6348c6968d830fde2e1c21281d70a7e138402b886f0ce3156c33840578a7e143c1938c250382077c16e89af08c20efc1af805689c3136c47c8559196621bc61286a303821382444c89f09e2136c35382bb02ce130c3518d6310c610842bd867110dd1cc644488908d4f1a9c2bd87308c23130c308477185e21dc2398c2bb124e1cc435382bb118620f423a82bb0216300424088f8918713c439886a7057620f415d810b05660ad416f81cd113e303c437855b16c613e2398c6a70576237c41e889f0aa22e1c5d884871b051a9e15d892509b620ec08582b5039a11940ad8167121624a444f8c0f190221b445e857517d61a9c62487308d4f158447b8beb1b190aee2c082ba89c3058c35342bb89c2136c5f082bb0856227c3238327184a15a464d88c3042213b416f857d09b6153c42589390eaa12c432b850d073a2e1c2c346478afa10ac43e884b12721fec14782e309e2075c15285e90c9213ec29ec35f19c90bce17988ae896319042f382ad054a03e429c8d77089d0aee5f0889f05761a8c0ad857d120e1fec49b8b750c6e190462787ac857715f444f8be109c22cb415d815b0a7a056c4838b750c6e191c25888788c8f10a4278864710f92ade1088c5e8a7b200c258882e857712542328319063a1314483884b12721fec43e832b038212bc21484f103ae0a3c2b38131159a14f455b85ed05760a92624c47506be11425f0c89f17c219d4261cc1702ce1194383831d0382130a5f0c57d09b6184448d497d92fa1ec665088148c2310b46b144e189c216042be86108e6330ec1ce8643163e1272308c10b056a11940b3815b0566227c183891b10fa12c44838575891a3002270c58109b715dc691861109b624a449287ed107613c40eb84e10a96150c14c886d170e1ec445e8c8717f2059c25586430736193c55244e189b61fb4308883b03ae249427889291a46227c2708c870f6221b4351815b1b36309410883270fda20ec0eb89250a7e230c16f81df134a03fc2ba82ad0e6235ba3d8c28f0ac21b6e29e85ed054a0b843cf44e18fda075c49284f10db624a40b38c490d460c742328707117a21b40e084c317f20a3c2b088f70f62190a26dc4db0675130e0b3831d039200ac18c832b187a10cc26184ab0396023c1d544db9a46184426d828d0a860a6408b82bf0afa075c43e8b870b0e2fe432685ed054a0b843d644db913e348c3088117057e15f40eb8d790cea138443e86a302b6136c2c38d5117c1136e351816303be136a270cd790cea184408b8c5d1a45136e5c3899709c2136c4d689b1081213226bcc61118f3059c6ad4c4982ce0c7438381c903820c641958465182e023c5c381cb0a822f5c6b146119a46154444f82bf067613c46bc8b87117a0d8c5d88d2d073a31e40ad861118912ec6149816719b22ec418e4d798526227c15f85511a4615f46ca891b170e35e44664d9b970e22f46248d519aa22fe26ccc50f07a9303e1498b2d181d365e1b183bd17f13656149855102ce336418e8b871761303e6128327060e07044618569181d2dc65b884008c2318dc31c86410c2131e61498c87124a0c742328211056a143407c86570c4a31e26c9c36317f234fc66945f58bea166261ac29308ca0c7415a821101f230d2338c28f05ca19c2659c28f05ca32ca6c8caff189935ee33986450c4631346bd844087db159c1f64d8f861a06fa396c72d0c6d0f361e682aa9b1b10a41f6c12107d9360e6c189268eab075c3aa4d8b9a7e2fe26c4cc7318752f2625a8bc887db0fb424d4d879a7e30ea54bca9717f13616052863d096d230e14c88c319d52f263238bc89b07243445f8b2111bd2cb60138b2c9b0304842214647851e159c3234d7f82b606026bec2a10e0d1d563aa87c09af703e40e682b49af312145904c35986a35ba6bbc35f09f535ce04081829adf13c42844d6b83ae08ac6af8c4c97232e443834d6382ce2fec255892f1851357e2ed864c94e329c43334d5d83d2140a6adcd090e0d0fb61f6845a9ab3208c2834d55888a34fc64c4c5d851e0b8c62e4d5383ae34e26a3c1d31a8d2c861ce836319a62c84313815b0ca60b3418e44b1885212bc2588b749aa32c7c3214d4786c6334c697cd3f09f934b6486857b0ce9) (ReplayFast.packedGroup 6 0x2ffa3e1cadf159e28f23d8c7b119420be43bf42e98f860ba417f87748f872154176877e81d303a4075854c8e3f0a7416a46798f3e07a449046718aae2402332c97d0c5f0bf4658462d86522eda283c507111918862438481110d141e23d889289a7008423a8c7d00ad0e8e1e88b4b07462c1a261cbe91a15116e1788804886f11bc5df846887db08441f6441582ce12aa010c0210a9e015c20a862c881b015c21681670e0e00ac20644158042124402b440d99de306c25543ed8736143219ac0ab01520cd21e0c7f503ae210a146c1d703aa1d4a0e5c40d083e30e20c0c4f10a0d02061ce88b4804300840c080810532072a040c181051a02041e0857b10921fe443d81d7051e0b945d64181851a02042a88b8703022dbc2bd89190ff2232c6a387aa83030a340408021181e15445c3829302ce130c18e8181030603e46838cff095a2dbc2bd887b11de360448243bf896a10da146c057010215ec1df828d0a860a841498299170e230c26983ed0f8e21ac40287fd10b50fb631784250ce210521dfc0810af600841df8c0f03950efe02b845b18f2134c1df87c710d6201459081d710b61884287841306be139c1e783ed0cc90efe02b862f16421094338881d0a1e104c27383ed077e0d7c1e7866587ea101c266462f906e19c4211840711e5134e41488610e3e1f7a22dc551170e116c269862f10d62c8442d462f8ab618bc21282f10cc918be2ad88bb06c60bc4604866689a715445c3816708ca0c740c08183056203e468382df0956108422086290cf221dc2b6445b90c21f7c3c8855b05e2074c6c8856c882b1094278880509a620720e5cb2d00ae315461286a3064e07040b1834305020a2410d81df003207240e58115081a061c273809b07ea143c22d40218102008414982990f9e008414c82930a860a3404084f10e52160c5c384150c5e1f2421286710f8621343fec1d71b251f263e4884f10fe075c651462f901a1ff4403842509a7156c63d44158a862e1c4314021969202042c18081004215ec3e9402181021ca420a8c7900ae226c6a5862f03ae143c209862106be0f3c01084d307da2d4a20ac5830aa22e1c20a862f8af6226c5908884882b015c317857b112a10544424813891e138a3e7c58310261f3c42981d712d20a3c5dc467189e219c2333c6730ad919966bd856c886f10a4589408180ae0204146854305420a4c14c8b8711be230c42386650fee232448b887903ae0d8c669862b0bda10da332c667080e109427888890c4219940eb88910ff522261b188891199199e3f288b910d2075c1b1866705c21e62423c81b108e200c41a884b06c613c421285610cc9237e02b88e91162209c42f88ed09e2230c46b839d080e234c15d8bc89187059c67c486385260a842a5805702ce2fec25584bd19111cb619483428c5f12ec61e462d8a4e13aa040c4d3010118866c38cd289a7015c203c48f17310b1e2a88b868103020416384d30c5a101c48188c91272245c2118363096a10fc3108b1f0936056c351808f10f1101e43184071ab6056c3968b2106c61f94478862f10691cb645c88b510360aec25a872d0935101e607888916420d8c3f288f1084610fc3138649080e2fe2444c8b9116a216425a808e90c7246c59088cc8c5b134c04082c702ce1c1c18e81810d46060c07c8d0719fe12ac25684211a1211044318621120624e443c862d0abe2c4a431c88910c51a9e0e98d9689a7020416388d311da23a445886a702b6059c46b82bb096a0e7457c86390ca62f941088c2509a51a9e45887dd11a6119418c8707063a0604351818306560064015885f1702341c609836d02421e3c0e98ab1156a0ed455942c78e520b1c44d8b491642355a163cb4902ce1a9c60e8c79030203e4394886302ce0c64232855105620b1c5c884211113059c61a85170df60efa431c7fb119a365c0e987ac8d4f015c05b84bf1a0a33fa317c42303ae2a5a040c05701021a9c209850f09ce0fb426683f508b70f3c02b8413071613aa1f6c163125d023e211856702420fb422d815b0c5e06043118a6881032d2402b88630a1e312c04788890102226c15d8d4b0afe1f4444981d7096a230c0ad849b0c6e23463208c4c91870c741088d6a811f143c02b8167011e007c38348918abe158443348638ff6143c625884b03ae015c378850f011e312c5c3841310c6058c27384eb099a0fd41c583ce9113143c20983d100420fd45a54863909623b459684650e0e006408a80ff12e5023e0b38d2b06320c7404784bd097e30b2411c6090c311b6e05684cc8d4f059c18c83290656191e60b805702ce1c1c047801f01760e9425e8cfe89a70fb442f44158846134a203c1d30f310aee212842911a5019620a84070175015e02b82bb00c9142627985088c2306ec59342bb8b020aea26dc47d11a10aee2bb8057857e191c26d84f10576015c14c828d0a9618442bd87ef10de075c172866706be112c2468d630db5199e6c482a48c8f136c27882bb00ae0a4c146854b0fda20ec0eb8adb0cae320445e864712160e7455246478576015c149883b0a96136c3f6828d09e2075c56d865702ce12ac1cd8aa489b7184426d82bb00ae0a642a1828d0af6348c3f7886f170e075c1728c11117d184602b8293022d0aee15d82be8ae72c5c1a342bb8b020aea24ec5071046127229ec5290685)) (q (ReplayFast.packedGroup 6 0x1c9e19d857b0e0716043f742238e06088c10f8a608e07297c1108aae8e03252c19c894e8cff22343938101102919963ec8a8c8933049c2b4846c850f0a1c38180ff0e010a1e07d80fd0f6509fe2148498835f032c33f8aa4810b1544142830f010a304c4cc4085835e0a14042828704fe30a400c81f487270fec5d3802b06f106be0428285182e19943998287050a144432c81af0aa20c3c1798c1d02a227a20d7c55116fa06bc179839317460e3460e8c3d13d6139c4b389e7030e0f540bb83bb09b21caa60dc3db09be1012332c551050a0c3c04287330a7e150c2a78551050a0b643328c35131604cc58a8978810b1544142830f010a1ccc2a78551050a304c4cc8c97028e3072609c551050a0bca601c36308463552042cc5f0196144460180330aa20a1410e830f05e6312460980850b3a164c03681ff183626e2609c16f1825317e2a88285061e0bcc29689e698bb014c1b64c3d8aa230f2624c551061e0bcc4b34c3d861e0bcc4f14b758aa20c3c17989a2809b01342a7835316e9300e1428c3d18052a961da8aa4987b1ccc1428551187a054c6a24c3d8a9e15440a38c2f1839300e2a8830f05e626625c2c079180608f2399c551050a0c3c2a8828505e62e1439980e5131604ec4cc4733970a0a142a8873298731544184866513d130762a8830f05e625e25c2c017050e0a1461448398a9e154441c8b8508ee11f44134b859072154460e8b84907320e45c28479123a07543cf48398a9e11dc23e8838986b15441848665129930a631d8c16983b11e441d4c1b988e2d3411e4c178aa20c3c179894c9827153c2a881130e670c3c1798999028e25e20cfc31d033e0c5a389c73301fe1c4a545c0ff01fa1c5a542c7590e9e1df209bca85110e2a2c50c8137144929f60858a7c9823108c23c8440981f12445cc4c03802a00940f14c018922113224cc39d1ab212625ffc5ff06e12fee3028a6e97c301f403d8c0a863700b40b5831a979333d411d4bbf8a2609f41418065074a0f425a0c57b11f905362a88b40829305440a6814913360e5c4a14bb9845a357c27d4bb7973e0d1a5d5cbab104d2ec624784bb09c52eb62bd889497570d8c40d486b8a8621aa5d2c0cb0192276a5b1c9ad0a5a268241cc8e103aa1e3a3f4c57b0f211ee63b1883903a61ee2082c1050fd207443ce43c38786325427e489d913a23da2d4c5390549054623a855102a204e40a5814f16c6121c2448999130e250c187830b058a0d0c5cf89970b522e162a7855111b61e2c0ea88209703059c3514b63829e052c07c8b8517022d8a5c2c1871746250a5c0c551090e03fc6994b7587920db2060c4ef01812dbe1be89e291bb1cfc08088dc96c7153c2a8882701f61cd2580c73501fe1c5224fc0f90a9e154424f497d8afe241a344c0ff1085127e53e8688807b00f44be449d893a0e745808537093d12761ce849c958715946ae44a183aa0b841478c8a86b70d6c25083b094e7012404f48638342218a15bc2b7061d06be2a8830e813713640d740418082026a347cc6f09160144225417588521a3a0b8ca7302e205d456140eb81ce03ac2534b6188563392539c17702e116261f4858894df063c06785ac82e329cc0b88a6e91e70d2c0db83e911e52d663d1876703ae1d4a5a9c1d103a620fa331c2af0cc52d2e1c484ea942f04fc50b4b2d892a05b23cbc57b0f2d2c9e5c78d0b184a0c2a590c1a5025d2a2e0a48a8515152a061ef83e91501214e0768852962b010c08a4b1387e60d641bc4b1183be2e9457cc291060e013c1594af38c060dc40f3c00b001e079a567c35319e12b36072812c84cf099c0fc4ab5834604ba559c4bd1ac21292558c62d1a162e3c19f4aad820231c21abc0c906ae01b2552c3d908052a5e0858b2a951b1f7424287ec8fb3122424387d8886b10d42374a87860e2caa534c3071789185627886490ca6185427c484780a6211a51ec24519b528de0688402946305fc0b64a2f80b22e12515ccd9054d17860688277080617cc2f04a2987b6115c5c44a2387c20d3c1b74a2181da34324bec34b087a0d924b4c0c900d9258e1f481b311e524be65e86d692430e2c22749018c8a195461086159ade07341088238875b0eb4287861516950f4e04a83d28113030c044429f853e0c5a479c5010cde32a2141c28304fa02ea477c5590ad9237e0468d268137034c04d46bb8afe1aea461c425088922460c3818301ce30ba444c051022912ce5f584b3121519c658886708ed70c14178876a910f2a145178a29144121fe25d84e490d701ec03e831c908f01fc4234863834e0c620c2c1650206061242ac3ef0995214e0ce812a909f00ec5ac480d8af62032426c2ed05f2200a424c2930565020647880811205211e1a9802c901b0bf418287688ee30c143b847fd8ffa2a34511813b150d1ff63e78aad14551f3e099813514611f26351830a8f870c2c65b47b18ed215ec3b3462181aa188236dc0a90db519f661484aa8a6719f416942bb99e212aa14ec2bb12c6235a14bc533146e2b3c56540f181e2153214ac295052e00b214dc29b05391886653852e879701341e542f385e615ec3d845338c421f0a14ec29d005910fe299843e896712cc47842b7856e0ad4148830c8c4308240fd8a3a8a0f042c15b42f78c42141a179c7c905ee0bcc42547c9915e0bf440b42f785ee) (q (ReplayFast.packedGroup 6 0x4405c81b30b4a2a3461540b981da290400e80a31496095c5248259148e06dc05280b90022038401485d30b62084c0b08505092a0ec452a40a381da00740518a4704ca097c07bc0ef063d028e0518203150604bc50a40a3819a028c52d83eb01ee285426b812f870e294a07bc0a500ba03b452080730022169c2ff8b6b166e062407b8a530a0232a40f7800f05720ddc229812e81ef02940768a4100e60044517803503e5028e05183df07d20d6a051c05d019a029400e80ed148201cc008802916d6177c59b80a3149e09ec52140a38172098452481b71952028c52940a581da2982051c46706f10076521824b14a60ebc52e801d07be30aa00ec0ed1482062c0398011004600740c48371017602f40518a4700ba16b42f9824b14a6029452a80ef162603dc1c18a5b0cd6295a125c3af14ba092c011801d03120dc405d80bd0146291c0768a41002214041f48334814b0ebc52e83e5004600740c48371017602f40518a4700ba03b4520807301de004407083d714a60fe407b80a514b50fe61eb8a5306e200a41bc43d7875e29740518a470a02092c011801d03120dc405d80bd0146291c0768a4100220f8419ac66f15e5092e011801d03120dc405d824b149e028c52383d714a60e1c50a82050406293419a8a4a87af008c00e818906e202ec1258a4f0146291c1d78a5d1506292c6098a15040a293419ac2c5067a0cd21d7c51d06e303b407783af06e20c72052c195014a16d465243af951a295c1d78b9514290ebe5468a2086e303b4520866f07ae028c523805d01da2904039801112be02942da837101c200a4013821b02c2125457d83ae86e303b4520807300220f5c0518a4700ba02942da83ff14ba169c2ff80e114aa329452d83f914a614041a7837087ff03841fe83f714b6329452a43fb88ce0b3a1f8c3dd07ce0d6e6158a5284970c8407780ed063106ce07780ed07d60fa41f28a5b14a6295407b8b128023004412080a3804e07d2008c241003a008c0138189148e09141258a4b149200445c6821a8143055452c4011948e094c52e83f714aa0fec529834f07fa296c00e835b14ae092c52482451496094452780a301420384014801700462c641898a41092e32942d985b70c160d745288705148a06cc0088033071e28521adc25314ba06241f88aae853f0624095425b832211c20e1c20312d106d652981c30a02291c1cb8b4d14b229140da866a8387294c1a583db06e217fc30d866a80ab2944529834b07b6017c03f8a8d03120fd42928a5d1486015403080d918262d0c5c7825b148e29245278501031e2ffc5c9405580fe0fd42928a5d1486294c52883ff0312257c50a8399053e14045238b4d04b22d0c02a8ce303ea009c62f835b038628fa14fc34b07b6017c1b88153027618145268a3f08c20a7c5908853148e0b145208253149e01cc5374c958be619aa546c0cf148507ce1be8a5083132a3452b8c49147e06745208073031207cc523805d1486033c0d18a4f04a206942388a5a951b2a341ca8a14951b2a345dec52314b92e56064852d149518ee6588a42819b033452141f38c76290c5ca8a1503e60b24526815717792e5631d8a43016a054c5ca8a4c8c77325405480190c76290c50a8cb1827628fa0f9c0a9016a07ca624cc491947290c650c13f1779325605a81f4951b2a34645ca59191305545214a8d948602d409d8153147e29345468b95148d2a36644813b147e0e1452980c7031201640d18a4f04aa067452080730b4e17fc645838b151a0dc2645c501070a294a644c3eb1912296c0d28c3299130fa41ef8a53190f0e0452b4c7b88b20dd263cc0cb145d0b3e1fd83788263068c098406f81b20964037429f84b2311c0fa81f9059e0a7a0dac03f0696033c1ed805f0c3617cc2ff8a29171228fc229845514b6311c0d28a4900ea06d412780110b5a0384098818d031e28fc1678a4e81e303bc0784c5f81b231266648a14988b04ec61ec129147d30de0c88a4298570e0c52b4c1b80fe29541ca8a5715570e1c5558a529827018406c80ba97d715ec5f54b9380ea09342d34aaf848a092c5258b9314910d561aa8c2a9557033c02f83d900ee304c5258aab155e186c2d38191031a062c52d8a3f148203b460d8b7d14b1304e6098a5b071e30dc52880d9019e0f641cb863b14b2005c5da861b0bfe288c5148453147e30a60d2812a98270e3c61b80cf07b21364200861b0bfe288c22a8bbd872e2962557c5ff1446114c557818d031628fc4298a40955f2aac02f807707b2033c3038617072e033c1ec8a59176a0e3c61b4aab8482090c1228a49188a291a037c06f03e92a361a58a509513032c0364a838406285426bc4d714430e5452b44d78a020fa40688a81142a0e5c52c8a431836186c2ff837106ea0d3c26b845514aa288452d4a8181a2094c1018588944306340c58a3f1482061c5104a61948219be0c58a4289af002c12480d107b6017c2d685a30be610141d9834f14aa0d2467884d714b507c61c78a51070e0e545298a810a020d2c337838f14a201d4129805d0a0207c41f4834b14860bb45268bbd149e0e541b88bfb14ad0236046818689d310642744967809e044240ac815128605044c3481582a604f449f47b3890e122446d417182e22a220a2c1450286056455547338ff61fbc24187de8e57050c0a781551505) (ReplayFast.packedGroup 6 0x1b8c36680f90dba2f2c5c386a10d8a1bb4353869a803f004c2c086d70af6019c030848f08320e6437486e306be155c65c86490cee15b42c086d70af6121c60786cc802719c40098491125d004e34186c70026007c34b86df06c61b0428783f318961aac0f180ff03aa25cc2b846838d8e19c423a86e7125e123c3678b0f0c4e192465c86de8ce32e64497466f88f62c3a2c8c54b0899057e5a285910385038e071815e8cdb0f6c1b7415f892a057a31dc54b089d184624086d0814b025405246038216113c2a582b2898313043014201840228d2305c5111895180e35e857b0d6d03d621680f48c030c542a6405380a62f422fdc0fd182117de2bd8818820b04143dc45f187d20dd2180c0fd1b2d0bae248845085cf0b9c438877306022142173c2eb0f460b9c45142eb85de0bac3be425f94ca097c53383bb1581174e23c84830f25174666785fc883f107c29745cd87ee0eaa2e5c07d19ed16de03986828b6b23d448f45b3854e2fd22d8c3f90ed216a60e981d50f8116962d2847b090e219a2d2c85d0902217a2c4c0750486169a1dec363077a35c2299c3d10bee0f3a062c0c50a6513062bf85830de1126626084988af32a2c39b80fb1051157e011810e8a670edc29945558856112a299c3d90b91147e58080fd01f6209a28dc48b10fd0936128824d15b914263d6857d0f3d135e62c82aa826303bc09844b98966246a24dc3e718f50f7e1ef8a3687c30f84642447187b62e22207c5131895100e119861087ff10ac347408f88f6023a1dfc55f077d0fe6151875487e71b742b8413982721f3a1f8c5550ce10f960278b2887c70f8c1da84d906ba208c33643d789462c1a1eac26317d10ec60cd85790a350ebe5ce8340823f1094592849b01f235fa08ec11f023a2cfa1bcc4ef15850dde1b1871118a2189a1b9c42d01262d52094c53302510dc620c849286b7121c46a4335958e2ae409d8a3a864713bc6b8431f87b6100a16bc1d70c8a17942d484f8857b145c284429f83be078c2888b7a84f71184429427788c22c82134c0fb01fe1c8212fca651579095e00c80270221092e1578c2e843f1c4c07e80fb1049084e1f18c3083e72a241ed8cb483df2e5c51141ed86c635520f5c5ab16ba0c5a0f3c511179d06de073816c8133012404c41b583aa2b620d9c581117d062e2598928817302e42b640a38212028a0c4c8310ec21edc6278832823304642e84161852a0ad207bcaf914d103b614882b105ae076c092802c81c307543cd40cd85f61e6a05cc5550aae2452052c513047d028e0ed8c0480ef335c03b84870912233a03bccd700ee23da050c40f07a901de66b848511a501ae23c871080bb12042b64055834e132a00ec10d01263012008c113110d003e0738a30800b033c5e140038006312451f4003800a02f402a8a1500b200440c4816108a6290c00185fb03ce31140a9815501da293452c8a47058a118c5278a53031e094466e400989b212e2001c6171486015450a80a1000a000c52180dd14ae0584230866b14b5000e0b0800314a6118c52c805519122852001ca4b0012291c1228055142a080c0b08453000616442fd8b45003a06dc0f6800f06e500760b08453000616442fd8a4b0012291c1228055142a080c5a280110312295c1ed836f001e03840f5400380aa28545258009148e0584229800314b611846454003848a015450a820307ce30dc00280bd00aa285402c80a3036e000c52b400980aa28540088189036a04a2001cb5100062a22002c009000a01ac51f400582c200240528a5300aa28540028a3f0332007452d400580ba295c0f780a514a603dc523818b00aa2854231846714b2296c26880050c3602e2004c05d14ae07bc0528a5300ce062c07b8a47048a015450a8203019a00440c481f31492084c528803503e228bc2c8807700122d1452a81eb07e60ae461681b2842702941be8a5283e707bc0c580f7148e091402a8a15019a016403a85a700aa28540c580f7148e080c02e8a570b2607c452880a514a60dec00241f1806a2a220f7c055142a079c61980a514a607bc52d83dd190d07be0528a5308be321c0528a5307b22c4c52a41e7814a294c00881890256119c1f88a5a836f14045de40a5814a295c5de8055142a062c07b8a47048a080c0668588814b03dc5238055142a062c54080a4836b03b452140f780aa2854008818901ed04be121812e8367293c15e8c3c835f00d40d7418b9496257c5e0412f843e09da02aca4300aa328451f4055944205840978a4b071e06cc0c58a5b08ce01520d9ca43155629520c5c12f1496290c60d8189031629741c3812f14960e3c52881b51485062e1fb825d18250586008829e825f04bc0b0838f14a105861cb834b14860f6c52c816102ae29320b0ca43002206240958129166a114c15c8a4f06de18042f8832281ef290c62280ed82a629341648cb0800b091400881890b2617340028c3301c30ae409440b9819a1012052ca5d0a3e3402035c18d148500460088a3f00d6328c50a40a38c06079c1bb406b802218ea02ec95f0a4d001610181c3000a07aa00ec45f1865004600e801114ba098c076826901ed004605c85cb003a028c5258259148e01740768a4104ae29240db80a500e600440d985a501c2294c65481f100d62852070c01d0146292c12c8a4700ba02940768a4100e6))))) (q (q (q (ReplayFast.packedGroup 6 0x329c20f474f816a086c0cf472586c635046b8470d88ea0082266c3fd09991a96453857f126d1a862bf8930820f1a84083468f97aa2cc418c467d96e6244225cc587036715ec0d944b38cfa129a0b1c163065633620c5c4b3031612e42578906891315ec244447388da0e14239468b9032142232aca1b03f62872301c57d10d917ee17883050ed913de27b85ba8bcb214c16945bb8fd61dd219fcb2f169a0cfa0acc15915d6050c55c415982b2050455d45b58cce1dca140c4f30f0908be140833d04360c5a088c2330639006e014801b022108361178a78840b083410582051591162e6488c4c8a0f23ec48784b5126113de0908794898f048443642b385620acc02784c689e715ec3c341818c8a195464c8d29030111f6322862309ee14dc222447988f2142a21dc4f30a2e2b0a213c51100fa2e121e2c82b103e11f441042bb83b20582134c42d05760e7a029c26900a60c36243872885cf10ec64c4269981e2282029c58300a622b20e7c1d51a71014e029883080d7338c133852e80a70c3403581cf05ce014c134855b0ada19cc2dd8293037e2124163846501f2056c2c187250f9a1a3c4404361840616d2029c5830ab6073c173856d0ce6188c035830d04d2014c4458d8f0526212423280f902ce2c9444b40538a0e042c029860284d3182c03541cf80d6156c18682f10ada19cc3228c4d039a06fa035c5830ab618bc2b686730caa188c2f28645061a01ac4af8be7189a32641e2803f08a617ec08982690eb21c343528809039e03f41b084411546109c1c883850b162a8454f85fd0cd917ee2ad856d0ce619142f281e70d150f162ad862f0ada19cc2f2806b125e188c1e285fb04d309a463845fb8e1a17ec40443c58ab618bc2b686730c8a32641af84f11a9617941478a7080d7156c317856d0ce619142f2868b00d618bc2ad856d0ce619142f2868b078a123c61c8bca8d171a2c3be87cd0e122042345cc4d047b1d3c54281d30f5d01ae2ad862f0ada19cc32a86230bca1914357851109e2313464c81cd06be08f45e7806b03aa31c407f8778878b160434583c50ef607545f8406b9016201c035880892cf03ec1564963869607ca442c57b1109257e40889090e4924be40589090e4518ce287863280130f7400443ed819e0fb204dc0cf013524562fb857692130b8c58d4131859604c208ec05b02391d8e02f8b508d9b18b436641b585f606d2363cbe10d8d0dce2a78372800b064400240098322002218dcbcd06350fb61ed8bb48137064404d43d3840628f211ec23d07da0f4a235c05106d9041e0838c76877b15ec1ad4295877a0a545f943cb88ea13ac03b410786d60d9c08386a1180102ce24880b2846f2f5423540b386160eba046c491021602cc17581870796312c04682368ebb1d8c241875c9057120c23c882a90cb15642ad88648b6b09141ab445186d6013c22841e583ca16d247ac16911b612a42a5886291b705a425544db9a36136a46ac48711c5233e24388e6910f239c241892282d705ac6be46e7837e0a4c373446b9a9a11aa14ac36b06ce0a523abc2fd05e21d5a42ec86f090621821d8c3eb0761215e027802c90a30ac41598b5712cd211e29b84fa90670d8c44248318b0615ec42b482581f2056c0bd43cb89d60f2c0c344c3816a0cac26148238af6160443748198af620562c087a08fd715ec3bb47cf81ca30a23e5c5830b021f2a074c0e90221174e2f68d148757123c5e98ab307550cce2e983328f7312fc27344998856122c24c47b7882e102405d46af8b061aba3cdc30506061df23c9c02b003607823c4c581124516d62da890889b7136c46d43338f1211f43c5433186620ccc05d477390a633623b0c57b0b061e02083c10d020d078e11c81e304750d6e240835a8913120424488f88d0b10b43424755834e02ea390c6a709d5041e083802c8e270c9c1a0471190a60b72342c54f01261a1226bc4230202135a382c0e7022115562458554875f31541d784e483c7012c0f146f187722f92319c2890c651bb61478cae8dd3079c02b46e78dbe1192218c6430c9e35ba1f9c44f07e610c421781db03b200b2371c30b068d1b7e0b681b716ae301236ec0d50139172e28a8ac28027004c2e543e580260f921d7c013075d0586009816081db004c07646d780262d3a1aac01306a91b4600988468d9f004c5df431b80260c6a366c013164d0a0e00982828d8f004c558462d802618b214ac0130529019600980648397004c0e5429b80260a6a2b9c0130ae51b160098b188d83004c61646bd80262e3235bc01316091aae0098b168177004c05d46a780262bda016c01300591a860098af48ca31944561469b9796008217acce905ea3312269cafb09a5199e1628ab48a17142c33344d789ae1faa34bc47509d51a5669f8c64847b144c04a823c8d1f020c0bd4683813e3234024844e8ce3073407c8c048c770a84149810e8c23039409540f181e204aa1b2c34b06c916461a58962898303e454343f38c760ad21dec10b0c762fca059c10b0b222fca058c1fb128d023e09d81331279019e24380fd0779018e54d8a1f03fe2a42030c4ad011d004e00982df0982018c030881517820d1a00fc0830459004e00f80130af6160436b86110da2156420c8c0f0d9a019c34a8c670bf5019e009857b003e18442c086d7016602c427384cd195a) (ReplayFast.packedGroup 6 0x156c4658c4d0c9219dc2b68487181e22ca033c0530af60bc4607857b020e0ec40e6826508322a6428a80670f221fac47342658762064c2bd81070ab60734132806711d61cdc62680830c9a19242ed8677045615b4108847506b621fc1f941078eee041a0edc29308c9041e0c983b1039a21dc2bd887b0d6a313432486770ada11d417e81d903b6041c44542fd839a21ec626864d0bb61ad438e87c7010608ac10884c31a160ca439041938326116c17e81930762073421f828f195e15ec463443f8af6216a17ec1930af620720c9c58305fa18bc17e857b076207340c984831061064e0c982fd8af60bf42bd8531076210fc0f381de887f0ec40e6843f10c20a3c65788e68a6315ec2c0883d108a0ec40e684ef1842190c30f81df08320a14288852f100a172c3b443b1876214c4357427f896a09fa2fbc57b060514c62bd853107620c0a2e9c5550ef2326a29ac363088914c629883b10b062212298c5350a6116a60e9822a8a6b0ec42454531876234c429887288917227c2488b99113d120e1478caf1151116e22d82fb05ca1db21d8c3b1002229a44064481810629aa22dc7ff0eb5111e16f8cb68763004416f81bf0ead0bd607f82f4839f0b840e7429584060a521d5c4330755096e12a83b0819f033c12d429587b628f208fc57b0af1004608f857b0206004440a85f70b020afc250892f10dd047e08f801103ce0a542bd8103088e1e1c37f87910f5604043ea81ed0ba61932223c4470e5e22cc465810109e206d2223c1d5054610fc47584f10af206d221fc2a306c613f432685ed09150a562bd81030022079c14a443d92b2277410489ae8207040c305801087f3348c298870e8207045c081811f823e0042152ca9902c3145430a41038af6207400888410e2e14c40f38828805300a40818160823f315428884191706139c46f86b7153100460088a69087a15ec08f848307f2111c3eb82d70ce6160445f843f0c9a17b415282ad0a6a03e42b68c6f090222da223c57b087a0044534811f08b61ba4241843d002215ec22d87030b021d0404185a90c9a176c2238cf28b5316041fc8c21124514a623a8b9889070044534811708b715ec0088a69087a303c08fc45b07f2047c459843f0c9a17b407f82ac887f3084463411f88b6047c3818d2306c603fc661411f88b60fe421f82d70ce6120c32685ed054a14d408f856c887f1f7c1b1843f09f9142e24388a6890713f424183630f21122e2bc82ac89072afc1b1880a88b71da441487c1103a0d8c55f843f8c9618a42438363087e142a21ec9150af600446078a6910820a5647188d5112d02766468bdd14e60274603848a850f0d1c4d18bc084cb1f1c3eb87df00cf121c3ac401180ce206403380110af60a1c5f08295180a29cc2fb87030f12074c2c088230e1e099445688be850f17dc0c4c5811046045c0c48922843f2fec1b7418987f21bb2033cc0f002321dc008857b00ce1e0c3d287910f0e120c285406780221384008857b10ee019c48a40118af6004408fc40706b5019e2b686730c8a220441088c6802300442bd806710ee15b433986451016188c2038551180a1a6c07c8c1111f9019e43b856d0ce619144058623180a03e45928c11088214dc033895f105623f2033c73d1222019c45d40118022047c00888770f3a00442bd85811046045c33d87ee823f1ccc2fb811f0eba15ec44383f91841047e2bd88870b523082008c8770a520c2c00883af08ea15b4339811f095a33ea08fc6350c4619142bd880b023e062448882d70fcd00463c6830b050e087c247839706822ad40084287861615ec46a88cf0b62044c5698c211526193421e85ed0e6e21844848828843f044c18588770ada2b5455186730d1a087c143864503ae313c22d452988321ee467d84bd06160d1c2b9852910d615c23c6c7db120201dc3c646cd8c5a1b323edc40709c21e361af88770ada19cc48a8645181232e427e878d03a61f6a4afc41917611cce32685ed0af6217439981171aa62452388c2990e220c622f2c299064e30940e085e48917139c275848b0db5225e07f88968997132c42a83fd0a5d1c7e38f8c2905a524be1938b82873f06941cf490187162d2a456c08303d229d2453c101112f316c69d856c8cf7156c33d87088fff0bbc3ff4757860a1d5a22dc57b0ed10bf617e845a8177068405d46cd8d9a0d0a3c0cc471a2d0c0e18183050f01222e38e88610a63019c24385310a152206285856d15fe202a415c56d0ce6188c41547778af60bc618282f10eed20ae285872f190622da410cc4f0fad202e47388e310161e4240fc57f0f59202e62787de901323ec487892d02ea23023b5cba3173e08ea3a9c3030ed51b7e37e878501061d4a27ac8c1121e0e744964431886231321f9c293063a067c36f436b837a13d215dca7d02160fcc1b58367057600b23c5c10b0ef51e0e3c584870f05201e5ab8c928fd7308460f83788ca31dc42b6456789e2240432845638ace219c2b188748acf15942b388fe8f3f1f8c04188b48ee316043b844778722139a132cce303f209941a1433386661e7c3ca84770f1d1e762c087838f3a1e0c285878a8f5f01941e8477d898e23da39ac7dd1162020c39a477b980e0e2c606441f812e035420f477989da2fda2f2c5e506311dce03f80a7082214ca281c4ef0a051d662ad850a883f)) (q (ReplayFast.packedGroup 6 0x1842197c0db15d2091c1218ae115ba0cbc1ae849707830c4c56243b581b62ba405e8401076a0cba1bfc0db15d22bb41ee818514fe034c1bd8a3b00b22b1c06d8ae907ba02f430b85b702aa0cd45628cab15d50dee06d8ae9017a10120c2c185158d0cbe1be8ae2830b01c406d8ae915da0f740c2832f0009061606d8ae9017a185c20083bb15c60dec575837f03090cbe02c838714750c7e09f8ab885ff2a7417f8ae686030df457242ff82de05cc56280e719a10b9e3088ab8845b0cd40a384610f9e2a7206dc0db07222baa111ca3b158e0cd40a38a9d0c22114c231832f15c9036e06d8207958e06160aa8a3a82cb184454e411182aa2baa051cac714760cd40a38b3b153900a6051829302ca0614088802883931a9410382850446072437142238c16081e173845b039221d41808843051e24ac1e089330446081c18f4223990224ac49984f106020f040e4887510860a3c3fa845b0e8e2314041822312260e746b4835f05fe23fc2b182eb085203e41e642238fea116c3a388c5010624ac49984f106020f040e4887510860a3c28d842d11fe1a0c56d85d70ad62dfc11685b30d0a09b4590812104450c06495845b06021fd21d7c48f174213941d783ef08190bfe1af85550df5072619381c90a7e14f42b842a5860e29a41068344839330941088299064e00943d38c47054a0c1c17f884309322e0c1a187f504da08bc11381c90bae2ce42f3842111c912660ea892a86031d1c18082c711890c063d381d312662e6460784750602239222dc057125610fe3868b9888431a24156440d82c6106c36643d38aca157443e42fb85f62002177c2e105de20ba172c79505ca1d7a1a6c34d0772084c2fa808686eb0fbc3aa43738892222219fc49509890cbe5c4837515e21404571428d96b20cb45a9828d0f7d0cb63d18b530fe10c7e6ba82aa85ff0a643c087108283050410740f38a9a06f407986d083f709140fd8cc685d316842f9831e852f00943a982e8847b2f144444187830e060c0738b14841f08f4542881103a21f32102c4630259054e0a9829683cb14041e941b3840a079447e40658366083c3598513012a060c5b281a100c9083e0d9820f16c906ce438887d0afa06cc43642f98a860c72083c1070c161f12083c3b309e20a4417c885f17f2190c58f864f020e21a41ce8ce70a1a056c1088c0a85f308740468056820f21e410e82930042041c20685a48523074c3ba420583ca19f209cc7fd0e56081409c814b144908163958a1714310806305837283fb248422641ed95ca0f9c5764025840a00920f0c7a50af61e8a012c0250f361e8c17f88a281db03b43c2411f823e147a084c7b707a103de58e8b2481db0be440d4025840203b4012801505be03dc5e281e10dea314c35d40ed865e080416f84b303fa03b454b8bc51656042407c860b0ad208042a880f7090610fc2858b55170e10840f6845a81db0b7c10084b305220cb40768850865b079c19784b30a36126416f86e7040107f62b4829114d20cfc24781fd05aa0cb439044b38402154407b82df040a12cc54b8b2b01f22e1c241843f09c2116a285c2ff111913863948c0307e512ce19782010c16080414882df0943303c42841d983720762241c81f0efd116e17f8882887f0bfc455432f840a227a169c5690549041e0b3831d020e2eba105c749020223a2103c8e502021d1a102c2df0e25080617982df196e0b7c1cf82f282831614082413d827a28b40a08aa883fb0cbc09382d282a707f4100413d827a054c5134201840a080451941fd840e07f41058a38873f1eec2b485e4859b214c1cf82cc87f3362c29a43f392fa224a1d1c83b1a22209a17ec8cd06c623b2173cb8b126d0b3621684b281ef17dc166880d01ee29a437b8c2485b3077c1d842cd85be32dc2fb41d9974e2d3429740ed8ad20a4415881d91656006c15980ed165e0b62152c32719d507a6081805283032284081c777030215440338103011a101c20c83cb0d35040e03386e909c2060415182c7020607342bd88770ca219cc3228c210f1106262438c9e83031d5c033818103d2062213ec38b072232ea0f4c09503060a145c18313191d06260f4818884cb26644c5813b129909860728cf880cb0e8c5e4827d00c9083e04a81830342144c62a86cf0946323c1a182610f5d07a60c0841316ca07a45c18b9b153107a6033818103671c3463e41938056350a0c0c7c3029f077c00840678af60bc40338052820f0e6c1664067820e0b1c033410780ce3204083820f029e348c2bd81e9054a1c3a0a7c6a9020f053c083820f0af621842508790829f041c107857b029e099438e414f8af60a940d941078af620a4033857b041e344c083814f0cee31b2083c4870826143c0c9856d106e19cc083851503010a96147855b09e22ab445385e90bc61924173858c84cb128437f420f80ce3204118857b11d6142c3a541e98e3a217445388608367142c4304193905215b433986230af22c920c4c57b0311053e289828508260a92083c4130f7231ac28786330a5e14cc1d286aa80cf041c03381b2820f041c0338770823316fc0bd410780ce041c2888bcf07f1041e0c980670762359c2bd887719be07342c08823154e1e843f78923010613bc61081e9023219241078a7f0cee0abc328814f0005019e03385fb00ce0ec40e6857b10b6) (q (ReplayFast.packedGroup 6 0x17445c4400990a611745ea856900f603944dc897b07ca0ac4038885308a60674072805900020dcc5718b890bfa17fc2cd85a7109e090436b8ae8800b0a6400240078bfe2e22002c00514fe01a40aa8aeb0016051c54e833501ca031c5988bd5158a05cc0038ae300a211241498114800f2b140188aed069a28ac57340058a92151c034815515d6002c5768191028e2a7419a80e5018e01644dc8049000a068c0ce8ac505322b341028007091a03a2003c1ed15ca114c0398ae1009201e44dc816f000e071c016834906de17fc2d3824704aa2b7c2908aee800f2b9456e815d172600342ff836e8003001c0008a7f01a602a4002c299014500060048aed158e036c57484d907ba02f403880470802186430b861d0b36171401b809b010e000401c8031000a2b2c51d8b9f15be09c40454037806e2a74563803b015205bc0b981b6808f036c57483bb008e2b8a01bc0db15d200245768ac709b20f7405e803702ee02ac571804716e2021a023c03b01b62ba405683b3076e0ea4573403b8012001c2a58495094e001c0548299007629fc06980a28077001c1888ae1062a093456e800915da066c06d8ae907ba02f401d8adf01b22b1c51d84d900b206145c9816515c900ee003803b02de0c5456e807506222b84126800915da066c1368221011228ec0238ac68113036c574800915da0f7400385490a8e152c05e89b900d201640188c79018a17240a98ae7077603cc571403b958e00ec53f80db15d2002457683dd000e02f405484d9014e2b840448ab901562b8c19a813f022102ae1dd8b71109d029e0048aed01b62ba426c80070152029c04d833915be036451d833502aa03bc0958aeb08c607ac57240a780122bb406d8ae9192a171a01dc0db15d2002457683dd000e02f405480d301aa28ec56f8ac700b213640c8803b01122b8419c82470136170c2a285b7096e07c4562408981de30fa01dc0d306690026044803b158e001c0698a7f0012011e0bb8a9d008618ea004c04715c6036c57480d314fe001c0048ac70156213c2cc85af014e04c418886db1572038c56240a781b22b7c01d800700122b1c2a48547015226e4570834506721c8c078871f1572048438c403b807602240698182807702240b7804715c62b1c06d8ae9017a03640698adf14fe0eec427803b0b3e16842ef85f307be2bbc5cd8ae1067209e2023c0a7008d02ae0c7818d15c204c455c40a7958e002400385490a8e02a44dc813f01e22ae2044c009000e15242a380a9137203c419a403b800e15242a3854b13720884053400981122b1c0048ae508be119c18f8aea8013002457180d314fe00ec06d8ae90776114c23885fd0c12166c055408980122b8c06d8ae9147603ac572833508c22bac23f808914fd03ae22f846702b1002606d8ae900120f6c18040a78c022b72004c009008f2bac1c6800a801300241038475000e151c2a580a7008e03ac23783510d8903ae00385470a960b2c0778467086d00265638ae1001228ec02380eb02230e3457540eb801228ec06c8adf048e022453f807108a6001c06d8ae90152029c0a5813f153a2ae42338b3b15ca0a6c02f8349043d02260698a3b158e00260448110800f2b1c0038a3b01d60442003c007070e2b92003c0d314fe03ac575800901b62ba41098ae3000e0ecc1db8acf15cd001e06d8ae907b62b1c0698a7f01d62bac00480a907da186c30c85ff0c12166c6668a9d0156001c1b7845308ae0b9a055c0d314fe2b1c6668a9d017a02a404380ab02de05cc24a81b7836e2b12109cac701a629fc06d8ae9017a0eec01d83ed0c3618642ff85f90b3628a41b2803d010e2ae421c8a9d02de1be2075c39700160022055c0bd0152333404383e105fd0226230813b1571002e563822d1475002600480db15d22bb426c8ac680132bb40758ae5001629fc563807100be036c57483dd017a064400480050b4e185c0b2840114760eec1c78ae28013002406d8ae907ba07ac51d80d915be091c1218ae115ba0dec30c86090b360224573834f076e084c1e0408981b62ba405e80ab044602245658be9043a0c4c1da808a84470ecc1dd85cd06a62b8a0f5c0db15d20f7405e81650c3610120b2c06901b62ba405480a7137217fc0aa8335028e028c5758a9d01ca1844229856908ba11c43368ae3069211241f2823c80132bbc0f58adf01b228ec563805f01b62ba405482230cd6186c30b832f0a8a14640048335028e114c0b2432f815217fc2f8849b08a62ae40a38164844728ec563819100e2036c57483dd017a02a42d385ff02aa2bac1c5822283d701c402f80db15d209240678ac6801703ac5728aed01b62ba41ee80bd080a2b1c069805f01b62ba41ee80bd0c36185c2ff81eb000a16dc0058335158a0dbc0f8c45310a507ae06a8adf015a09240f58aee81d7036c5748aed07ba0dfc1978ae706b203ac53f80d301aa28ec56f824904860dec5778add0c3617342c9809107920f54571815303e103ae57680db15d20f7407585a10be60dea075caed06fe0cbc5738359014e0d7451d80d915be2b1c124824315de2b742e683b3161602246668acb153a03ac0dd885686bb2b1c1ae814715390ed60b98ac486bb2b1c03480a906b90cbe06d8ae907ba02a41da86190c12166c1978adf01aa036453f8ac714760edc6668a9d06bb055419a8aeb08c6) (ReplayFast.packedGroup 6 0x1c6038858300e501d61608d1880e701cc038857b0d621a7409881d500e901ce098807300e215ec038810314d2073403ac0750ddd04c6038857b0dc904a6612820d0e5a2fa203acc4d182a2f9a039c0710af61afa038c0710d7215fc37940718dc201c43758be70cb601cc5e786c880e31b8434c86eb17ce19742ed80710a221a7a038c07100ea16a2039c1290d2201cc03885bf17de312c3564129826604c4094832b06522f2c28882850a86072c2738b9b0a5d04ce09486eb0d3e1a6409986ad011a1b2409c86430dc2074c5fc82c70d8504e63278be70dc104ce370807100ea33b2098c34304da2e0c34f86eb0d321b84038807503a62f9c2ea822882531bcc2be86d88233309419382a482231f2c087c10f043a015c553410f8b0215ec0b78067004a08743d0889f124e31a432486770222043c05e88ef11f104462c0857b0f4205bc49384f1043a34740ef81b5076204046408d22821f29a41838b1105a5042600a855e820f143c5b340ef81de043a079c343113d03c66378a87113d03be092856907160df421a40eb92f215c2074c11301cf2e8c0c340e3822a04e2063cd710a6e14d2044c0d30a760222006c0c7001a20b2063c1d5018d036e670824a81a70d8c6978534818f07443f040bd817a1222062c299045e0e7a05ecc0f0779018e03186550412080c54740b781fe0fe2059c02505f6219a056c4ef039e075463a40a98c8a11f433884fc8053008c01440a7811a02ca051c03302be07ea049c67910d902466278c1f087502260ea84fd18e60aa2021c79f0e71010628f80670d19007624880890cea079c02082c70f16124419d8509122a0afc2c3848d059a227c2168aa70d0600743bd808303a603e402181ab02fa23442de4043807223dc02186f70cc630942638a62808729a42638a5e8083124448a849101221244246803b022e03ec0b781e70676075c166842d0d06161c041800317fa09a4020815b021e05ec04980430b7a04f4258406580ca1f12044c0890922028c163811681470da424a8491091a0a8c262828a8113124404482be813303ec39f40898922123404488bd013223dc494827f0137145c0e44099892213c448e4089891a15f4483857d0b0a124404488af095e15f408b858702ea18dc32086311a3e21f453481cd189a24c2044c491011202463748aa6811312bc2be81ab01f612440f385870ff6020c2dc8174810f056c08c407f89ce0dc4272404b899a198429740478ad2011a024c04900963012020c02702d500ee01d850f1896077c020407d8b621e943f981d110810106020807d0a1e312c15383a707ae183203ec03b0a1e010403e809100fe022420b80b502d2021c1ba84a88123143c3b9408980fe1edc020850f189600ec2b88ad701120ca4179830900a6022e14689a280ff143c020803b00fa01fa044c5710a860c5a043c1691ada236a03fc50f07a21884299407d82ce1832032c29110e1011e18782d48083143c62580410076011c2b885430e0e086469288630c8e01f43db83a500ca150c38380190a1e240420f8d9880cb150c431807d113e1f242b94047894615c42a882a68083143c2b8850f008210441e840418822150420a84ab0076163c189850f0a660f3c06a855106860e2c4808141132e25140aa89ae8077143c020803b11ea103c2b88427010a011c11f82390122085400987b70a5d011e01d850f0ae2103c21388f50082011c10a82330211011e0428543084e143c11d831701221adc2978413081218b444f403b8082143c25183a5008e15c42a1808510c60c6418e86c10122105c01d404780820e9c1d284a300fe143c013801705420c6c431831d0d821af4048823f081e3382020c0410a1e2c0c2524041881e0a9a01dc50f047608fc6cc82170da100e60128297006e00e401d82ed10e20104023885900ca180a023c10710f1010601d82ed004a00e43018041006e0b7c14984a08083111c14b403b8076312c01b403b806e182c01b803b0a1e0a5c01282df052606fc26186e710a21e4c1008509075615aa01dc7a3052e00dc01282df052606fc424868f00422edc0ab8144807300e417687ac80730094178887c806f00943ab884d004a1d5c3b382e30ee900c60128776805b01040c3400f8092039c0bf810e801b1d7c0e987b48017155c1e9400991d203f43a4400797960102002c3c5074500065638001000a28ec0038ab902661a0454e4007800a28ec0038a9d02960e5c5754007800a28ec0008658800b01a40a38155066a2a7457580e500162bb400284630256214c05b8ac516122c4c5718ae70702125c1f18ae8800b001403483350012001c0d18318800f0024034815515d6002c0f6800515da06440a38a9d066a03940638059014604ac2b4845308ba003453f8049000e123464b400780f22b944dc82b1037a100c5aa823506aa2b7456f8ae3000e1622006c0e5025635cc006848d056500362468112801301a40aa8aeb001607b40028aed0322051c54e833501ca031c02c800100f606745ea88530252114c0068a7f00e200240b781ab1a7a0c4c24a833115ba361425b824f0c7a2bbc30e8b5f07ee2ba457383b70801003603d817f001e0cc45eb80988013214c22e845317aa2b94072803100122b9c006837315c6288c1dc8bde801b114c2b4807b15ca26e415881bd009e0d545aa8ae3043a)))) (q (q (ReplayFast.packedGroup 6 0x11644d440a58a9e0784052878f039213bc1bb8785002a15bc29785510f5a032c50889b107160a345d981870471032e25a803b0f3102962a787e90aa220341f881e108f202941d884e7002a154440683f10ada19cc311856f0a5e043c5998b0f04720d7c0c38bb2814b0054273810f16660294279400d801a02fe3cb8794801b005402d80a30ade14bc0578c47072608e4058838b001a25144d689b11342267c4d489a7174a06641ee85890bfe11c2006c551001902c600a843c814714fc2a7854108ea138c051811b08da01da055c0150161028e00a80ab014602c65d280d1129502ae4c880ab02a22602055c0e50a9e154444480150a9e15bc2a88149185e325c4f389ad1b3208fc18780110519028e2a785510146256c49f83dd09a2054449e80e51112044c64b895102de02ac49d40a3814602c430d859308ea138c00a853f0a9e15442a0814900ee11b423480bf13a2054c5b780e5185e00d404289a2817f00542a8830f06160b141a140a3802a11d4271856f0a5e153c2a889df132a052403b89eb061605440a282b9024a26144e3824b014626c2058c4d107ba1012057c0af01622514101899c8163082405840af802a252c4d081ff136d02862a880d6804700542b785510372008a042c20912d101a60a88976807f00fc4f0404192a2254c4a28591128d00fe00a89d513ae26842c889b6805b005406480bf12c9005e00b8951007e2512011c1e303bd005e01a8033134d005600b80af00460054016854f0aa2127c586812b022a25c449e813b12dd00162a78551000a0ccc41c81d509b623ea00bc54f0aa2005c073801700d200b40208085128a025e4cb8123031d021600b8551012e02141464097805a01a42a88041061e052400880970a9e11d463e8076812f042c13e8c23133625640ce813b132501060a4802d008101a62a78551029a2242020c14b0321005e00b854f0aa2044c08f802d0a9e24f41cb83950796260a00bc0170a9e154408981490ade01044b880eb02760c2c164896e808305242a78551008204d40a381b51331005e034854f0aa2044c0168097002e124c03b899b028e260a04bc53f0a86154409b80cb061d005e2a78551022614b4275838509ce24040a4802d0ade06946148191004e005c5ed82b7012e09741fe8c9d0506035405080110a3e033a04bc54f0aa2044c0a4856f010a0a2404b80a1002204120cec54f0aa2214c130414b929a26642a7856f0aa209940a3819d01d603940a54191933215bc4a68265028e18440754123932e1544185854f028e03644b9819d0246052a0c7c0d9028e18444b941858aa20c3c4cc8c17028e09943088c1c8303150c43189ea82ab062c0c081b28293154401b40dd8c0a05aa06cc54f0aa2051c09d896f01b62622045c55103be022a038c54f0f66043c3ec406f87220e2c1c289e513ce258c4f1402d80e2036403780850a7e153c2a885410a5a0e3c29281df072e0e1c237865901ba054c59e82b71b320644016810583920a3428f870a81bb15440ef880d0292033e146897281970cf416e830a80e301bc0388297010a15440ef8b75182e0c3c146820f019603744cc813b02aa06b44c589e9020a118427340cb8a7e150c5e382d500a501c62a88037010a077c037826d0a7e150c0c28071051a25144ce89a300b20cf44cb82dd134a055412889af08c226c40678b6280e302140378551006e077c13681910766063c4a2899d16c6268c02c852501960cf44d98997134a094c038418f810a15440854071831e01c20c2c551006e077c18589a301af042c146408f928e254c280895c80df01bc0d58b4d04b2153c2a881f903ea311c0128019004e045406b894d059224fc047894281af123c12c8085036e150c2a88c2500ae067c0c280d6836f00940428551051a268c4b98147026a06d6164898683570964071c54f0aa207e40fa8019004e06ac16480e2835700942a78551022a054a0d1c0bd0041026604c8d1c832320340a7418d8f5a074c498418784c6203c28e418580760b62085c57b00f901762c180250af6061444f81870a9e2f2c085805d1129042e3e9854f114a00942b4842b18de0ffc2aa80f916aa0d7c6618817058e042c1d84187804a06140c3830d0ad9061e2c181850af6155c45441858af6061405e8407017a00940c481e7038a04a60948010830b1604012857b0ada154c2ab892305321a8c6128327030a0b744298713060e0c9c0128125170601f40ef814f08262e1c4d78b7d09cd06165c181c080bb156402e407180e22eea0c1c07104b50476038811c82ff01c43b140cf80e2033a0bbc071145d05d60388c4082e701c42d1416b80e216b20b4c0710c0d059603885a682c701c42ee415382a627a20afc761090502261b181d502b202220aec8a51066223a0acc305007103862be80b8819b15fc05cc91b019a20dc44d8581121a2444081802514d207340ac86490cee14a405c40cd922203843f380cd021e0b5c33984070172303c1ad40e192220384066815d0ce602e424381e711b105763228159989a24620abc15112fd054e0a88978829733e408941458592099a0a0c80d0ee904f63cc802510d20b8441a40b381660bbc17240b3804a02cc3b740bb87de02ea09ccc5502c6106c20586cd0d8d04ce4c1893d028625ba098cc4f03910126024809e80e7206c38a80830f7d) (q (ReplayFast.packedGroup 6 0x3400a802d006607bc4eb89a900b225aa015c027007a00140d08023002a15440ee81df053e0874017804f00be0e440158361138a05444ba405f8aa2077400280150ade14bc06f80128083009c00280150ade0102019c023015e00544ec89c1135625b4122803300b308941ab403d804e001400a856f007a01061c480590a5d00f6006802312aa00144a8803d015e01044ae805987fa16aa01ec00d12a600544a5855103ba077c49d829f043a030c5ec83b9009e1674174893d0bf2255c01e80a2804f150c002802717360c5a015c01500d22772013c005034201ec01180150ade14bc20e80bb04d600542b7852f083200141f783910046003429f854110aa1324229846f092a009c01a802b1396273c4da805587d20792015c0150ade14bc1c48023005627e44ec8a0b1382080c4794035801a28140ab8b7902922792015c0150ade14bc1c48023069e288c2fe86050c12165c33489e11402272401a81c2804f008c006895312aa25244ae808f0a0a0e82011c0230056003429f8541008e01540fb8027086d01561c8802a808f106400283ef002a015407940238056106400283910046215405a80e2804700542b78c47004608e40158391004a1064006853f0a8211bc16489e900e2022a015c00d002a153c2b7852f17522e9c0358c470472006401581b1004a02844a289ad134226a4568899f134601641ed824305920b0c4c489a5032e16240b985ff07660db400b89a708e20d2c08e400d802a15bc2a8800d070614bc0238ba9188e02044a24047801a0e144ac838312ae00542a1854f0aa2250c27584df00be0d0c3808c35008e1cc202fc00d070a25644a18005034e017c09f893e80bf00542b783830a5e001423382db07f500361c180150ade14bc5d2838506fa00344fe89dd141a00d402f89af016202140d785951412177c09781871399017e00a89dd0ade15440ef81d9043a0d844e2400d801a054400a838500be153c2a8807703be33840998cbf012a013c14f4095812a353203bc00d002a15bc297855100ee061c040c23901ad01de02f8143131100361be838500be02040a88015174a153c2a880770c36164c006806d028604cc057803701b6262a040c0150ade18fc2974077802a2e942a8807703be087400680ab010200544ed8aa513b102ae00a80aa801b00d4006405b802a016c055c9d506c226f202dc015174a016c040c36113822a944e14077802e02ac0408076815700545d289fb13f20f6426e8404810300545d280af00da165c2f98aa50286264203bc143131d017e00280150ade069423383830a5e0b6c167400d82862632002c00d0722003420c853f0a9e1504055846900ee00342918a11015628141f3800513ea066c00a89dd048e017c0648059001a284c0c180cb0a0200d44e28177188e008c05840058a8214fc0558469001a1064040805f00b20054002852301a228444ee8a0514260fac064824901aa264c22c819901ba2e2206ac541058a309c253815481a3153c03b40058a8214fc0558469001a020402f80cb083200542a78389066600144ea8203134e2ddc4de40cb871227f2055c383001902962a7855102250206006814913d602044cc8419072227a426a83830a9e348c4f489eb0a7e15044f2846908aa2272040c015068d017e006853f0a820204052895908da017a052c00d0a9e0dc4040800d07023352040c00d0102028e1c88958810300544a5854f0ade15440a8893d01ca325c617893b047e251411284190cc9017e2a7841900ed0036052800d02922532006c0a50102003449f80a312b2118c4a9805f12ae256c1ee80ab08a61544065895108e217fc18582c5059203444a740cb814602941c58958814b020405180150ade14bc5d280a50196052400a855101aa0e141be89dd142227a44fe83dd0616051401a82c5138a03ac4fa40d58292114c00a853f0a8211a41c580d513ca278c4e8834b006a07cc104820313462ea400040d5802a154418582c5059203544fb89d513fe27bc4de83db048e066c101817e81ab005401a80d5140e275c4f889bf07ba03ae0cd8247040605da06ac03500b200541ed8471069617fc0f980d501a2277c10189c681ab00544dd820313a5034600a819b02ea059412389b68197052400a8ba508a615445068a0f13ce118c50183e707160c2c4fd82c505922e244f989c30bfe05d2052c53f0a8211ca040c01501022e9402c800d014615442a08149014a27744f484e3141a28444c9866706160b241ee885313ea2714253819b048e062c0d98203021e058a052c54f09ce124a040c015001a028c2a7894b12ae256c49f895901560f741c2895300be05242498853129a133c4a08667080a06544a78617048e05a202dc01513b6252c0d789d8801b046c29f854108e600542b7852f0a2a154400681cd03be338402d80a511f600542a1856f0a82240c2c584310736084417c819f094a08ec0b68095010102965a085150af607a402e80150ade19dc30a890480b700542b7852f0aa200340c982cf03be08745d480a30a9e016c507895b13be281c4e3824507b6080c14a85e1014a13fc0f083770f1d02962a78551101a15642b686730c8a15ec3c883230f49016e02d819908b2005450189d712a626fc05583dd048a080c0b1400d814600542b7852f0aa2003405280af188e0e4c11c80d71362) (ReplayFast.packedGroup 6 0x20ba047c0111161023600888588117004445a40858022220a040c011117901f600886fc80ef004440140718022217a037c0110f5901b600887dc80d700443f6406980221f42033c0110ff50186008886c80bf0044457405d8022233202dc011120d0166008892880ab004443e40538022212a027c0110f890136008874c809700443f1404780221efa022c0110e710106008871a807b00443c740098052004401e8925008200ec004802102721a5a004c011008200f44928023181e0044464803b11d20d8c3fb8749010601243d481d305260024428800300360abc2358a76808300440208b69007608c401e892500462324607801111d2082c0444041802200ec01e843f124900f6008857d127100c62168004801b0a640064011807a00442c0857b181e247a008c011080e0102008c011008a02f402e86730c4600c401e857b0d5e1d1447188fd114e30442608840808b00442bd8031017a00f4432856d0ce6188c3a288e3190623f2008c57b004600a40188045000a059c02380530022076c0a74047807a2e043574045804600f401480450d5e00c40944045808200f402988730832101c05384e711fa01844714041922a00f6014857b00821fe4020803d020601743398645008a29a40e68c211269011601e8103004a017433982d70c8a01f46108844808300f4081805d0ce6191462681cd14d2042a01fc4a5000900f6088803d007e014c010805d053219cc32285d3061900fe0d1803d807a3204033805d0ce619141d881cd09fa0d7c248845105d6306437b8324807b1ca42bd84390b061f4c181806700ba19cc16b8d4b01520b1c2bd815c80772454203803b0a0e24b44988023101213d431c86531a06072201dc915181e1a84451803d0e86238401487f100762304041803d0e8603f44af841911f6320c31585c102f6056c27386a3095a318c438403d92621a1c2bb803f12620cdc01e88710ac2010404688fb11c2048423d8423195a04e407c84e7095a318201fc577066e00a401f404192be15da01fc8a3107e1fc401b803d10e20a3c3d1832d06161c241a383410bd2178c13683210bb217bc1138b23042223ec25d8cfc807b228c5c088a3000a008c498892d1182101c3518c250a0e056c108809b093900d60eb82ac800f2eb444940018002001a019c00106d500be0008b54805b000434d402b80022e42014c0011795009e0008c42802b000429540138002149a006c0010a9900160068013121e001441a81d50f31004e070890b080e245c0028835121e005445c801311ae0a7405b4005921e009c002843f00ad009e4878015117200a446b8027180a245c07c84f100560a743924027839a243c00a88b90052235c1b1802b11e219bc3138649004d00ae36a889b000a0ebc33a4029800a00a415d402789fa243a011c001170d0056000800509a6243a002c89b001a0012007c00115f50016002892f001d001639d8005106a003c01287e50392309448b821101721e6415e81d10cae179c4b3400f801e0054006890f0cea1cec46b810110d20a3c01187e503ae0aac2f4864918420722011c73b020221a40028511050a04f455685e90bd6192431480c71172041c0b08916802f0d8c4238534802b0034009cc0f0ce9003e002800d106900160068675001a1e6439d890f001e00543f2826f04ea004c041879903a6133c3698c0f11ae0d8c07e8abf0786034c32585370b7e35a40be83d9035200142024015801e09b400680cd1132072420c85110a5e14543cc8015121d003e00680cd11321e64487800f0a2210641428a990a2a072400ac9170ace0464434400f801a1e6439d890f0fca074c48b84f1001e004e16388b8801f020c5dc8363181e235a006c57b017100162f9816a800300042b78551000a01140ef8bdb03761daa002c001072e00140a8800d000200542b78551135e0a345d1823e800b00042a7855101d215bc00a8005047e00342a880ce801b153c2a8800f0af600342bc400f8a9e0004007800d014a260c2bd839509d60622007c397000100362a780010aa2039a002cba30003003c009800d002a14fc2b785510a82005c297839108de0004162830a80030054002800102922742002c005001e069c00a856f0a5e0fbc20e86c10712008c0068953128e25244a6895112ba056447940018a7e004c0068541002a15bc297839108de003c0118035004e01540a48000804f05244f64017800a2e6c007c543001e0c62009c047001e001400a856f0a8214bc00b84ab0026069c2664017802a15bc297800f030e0be2009c013000a00542b78023095a14fc2a1855109960d0c0d282f305ba0c240c040138026001425f8149002a0d0c0c24013800a00542b7852f0b9e1332007c005002a15bc0d0800f0946012c002800f002610641684013801e005c0268005001a004c1cc4017800a003c25183f5075a0b42009c48f05a1003e00281a1002a15bc013802d0a5e004c06f803d0056010400b800d005a0e642b783cf002a008c0578ba500da165c2f9805b000a00bc229821d0aa209ec00780a1012e04da017c023015e08742a8802f01661e540088760805f008c057800508c2052403780a101b2265a016c0410056005c01180af007a00140d0807b001a005420e8419082202ec291824110aa114c016802f043a0d5c01f402f80ae2f72016c023015e))) (q (ReplayFast.packedGroup 6 0x45c00582df00521c9c34581d1055a17a432480150075000e3938aa7010612e2000c013001e044c00380230026003c01481df01ae00ec0518001007a0a0405983630006323454a4001800e00a400780d70146004c01180010006005c0394001801e001c014800b03be028c000802300261b7404f834300c600645a34001800e028c0078023002600a406b80010226000c03980170165002e007802903be002c007800702b203bc14340178076056400380a3055a17a432480159a9e02d2005c0290016003c0038029007a02fc34580a301ae004c23d84230f6201f422084d70c560a3c2f680df0559003e00780290526004c428400f800e00a4183800f00da00f40388d23014600ec0e980170142048400985b5058e012405b800318ae297a007c00f002e005400383070186124c04b8cd700520b1c040806b002616d402484811a41005601d800701460c1c01480b5002a013c2dd809b0d2a313a00ac029003a02d401d8015017e010c0254015814600a400a847b01ee0efa00ec03b016a13bc02d847b06ee008c02e40178052002a007c00f01fa15f4009804c801f15f42428029058e0174004803b0072365a003c01d0e5200a40058007084601a400b8d0f001e00ec00981d7014e35940698444801f005c00e87291a1e00ec1b180ff010a003c03480cd01a100763948029002e352c00b80d701960bd4057401780520b1c01d8729002e021406580af016a13bc17b8376802f15fc009815f00ce013402e808300be09cc01d80bd0162033c5dc4011803a112a002c0eb19e20012005c0130046032c008803b006a002c151800d0146005400b808d011e02e421285e3018202d200bc0a30076003400b806d01122cca00bc0a3007600340eb8017051e01c41b180d4802f00ec0eb80a30546003400b82ab078e17a42ec801f04da1b8a00bc363055635942f58629002d0046011800d001600d41518d230076035c00880410bd217ac3248629002e12e2008c0110af100d62b4829901961a8c61287bb064e01d416e8125024e2cb40708027006900be149802e8017011c00680cb080e00ec00480b50232002c3458d230e4e2a9c01b8c4f0c86193430f85db004612e4041836302f208ac2828503016a1a2c04983790191011e00689611a96045c0518023002a02ac46186270c9202ea01bc68b03a61c9a006cc0f091a00345f180b51902079c01d842b0d161c9c25c8aa7189e020c32585bf0c2600dc5f6839b00120e7407588250ae900de246842b06be112a006c037016a00340f3803b01ae032c0228047004300842be868b015a0182023c55501460d7c660404580761ec403b804700a6010e048800880830ab41558159051e16ea017c19f165a0c72006c56903ce10ac00680f1021a00bc53480ca807302f40334035984a0314396821a805b1ef407d8034801b004c00680dd16c10036012842b18de113c01d835f005a004c00684ed022e075c27d864d0bda00d404c857d01e500b663781e70e4d008602a80ad00dd004e009802900ad006e03d8c24802b006c00a8039014604643518c250012038c108807d16b61d440e882ad004617a430785d90ca608ac01d86f115f9006e20c8c0f0036008c01d80150042010402283c70146332c016402180760f2c010402d88f604842218363005a183a00ac0090072028c00a81190d46056c011803b01b2313401fc16f0c9619342df85ed02f60ab403940158046005200dc0e5102500560b78015014a303c05b801b0086318c256807e80370394070848f007e08dc0024015802a05bc051801b00ee0a4c0248c0f000601c412b870702b605ec2de862518ca026c0728b6c8037005467d816f014612b40728b2100f20a4c0248003181e006c428825719e2197c383870500a2106401d808b18c6048412f808e811702fc045804b18fe028203cc16f00720c2c04a8c630242258404e8a62802b05bc151830b002a03a407380790ae50056151830b068e005427340a5809e020c046407b818e002203cc03700f601e4052810902e1028e08080a308ed040627480a38206069c607810101f2004c08f8a8700e2028c60283290d4e1c8424782770142048401480230f26023c0248c5d19e2097a081c343181e004c08f80f9180a083468541018026303c08f80f90052004c07e8b5b150e0104026807d0076002404880b48027004c2758475005a00ea07dc7bd01f6183a079c05301f60132077c02901ad03b6018844c80b32fac02c84af00b500362b4800c815700ec60780aa817700ec02380bb0f610016253800481d712ac00240e9897a0012073c4bf0009039625d800481c7059c00240e18866001206fc0250281037602880ee81b7007424940d9839a29a406b40b98f7a02e463840d59aca230c069c4fb0c5614e469a40d1816a30841798d36819f13bc05a40cd83a6057a065c407113d00462be8010819315f402a40c789e22ada004c0091691004600888dc8077004401d40c380221df205ec01103190266008809880e7004403940bb802204c205cc01101d902de008873480cb004403240938022024a021c01100850076008801c8073004401c40b580220722059c0110dbd02c600882fc815f00441f940ab80222eaa054c01109ed029e008867e814b004434940a380221b2a050c01111a5026e0088866812f004447b40958022) (q (ReplayFast.packedGroup 3 0xc06b803b004a00a405a84ef000613e4321864d0c9e17b4003801b0c9a17b40008c81006200140fe815b01f20ab401f80130ea1001e0008c810eca004c0164003823200a4000800d0ad6004c14980030f26119426180f50065000e149800f000e0004006801319020ad4539812d001200c402c833f0006002a004c001001a15ac009802b001200bc59680270e9d0026004803a801f00040148806801700ec000800d14da29ec054806503a604840254009800200c40048c81001a000c06d8037154e03b422580f906be0d9c61d8005010e192a003cc0f00030004691800b01fe001a005c00f0002045a003c00f0002) (ReplayFast.packedGroup 1 0x2122c00280030052035c05a803b09de13e432685ed008a01040518020800b0004002842f06ce004400040058052))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21157 : (runProg 6 (evenMask 217) (s21157,get4 s21157 0) p21157).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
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
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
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
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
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
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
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
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  intro h12 h64 h76 h80 h84 h93 h94 h100 h110 h116 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u36 := (R u100 Z1818 100)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u120 (R u116 (R u100 Z2698 100) 116) 120)
  have u114 := (R u120 (R u116 (R u100 Z2704 100) 116) 120)
  have u124 := (R u120 (R u116 (R u100 Z2709 100) 116) 120)
  have u56 := (R u120 Z2878 120)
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
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s21157 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5318,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z975,Z6626,Z975,Z975⟩,(R Z2052 u36 36),Z3647⟩,⟨⟨Z247,(R Z5602 u114 114),Z247,Z247⟩,⟨(R u120 Z1217 120),Z7017,(R u120 Z1217 120),(R u120 Z1217 120)⟩,(R u12 Z2252 12),Z3875⟩,⟨⟨Z459,(R (R Z5810 u115 115) u127 127),Z459,Z459⟩,Z1412,Z2632,Z4921⟩,⟨⟨(R (R (R Z701 u80 80) u94 94) u110 110),Z6150,(R (R (R Z701 u80 80) u94 94) u110 110),(R (R (R Z701 u80 80) u94 94) u110 110)⟩,(R u100 Z1849 100),(R u64 (R u62 Z3276 62) 64),(R (R Z5126 u84 84) u127 127)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z5375,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1079,Z6738,Z1079,Z1079⟩,Z2083,Z3707⟩,⟨⟨(R u7 Z309 7),(R Z5637 u127 127),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u121 (R u93 Z1280 93) 121),Z7132,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,Z2332,(R Z4250 u127 127)⟩,⟨⟨(R u12 Z503 12),(R (R Z5845 u115 115) u124 124),(R u12 Z503 12),(R u12 Z503 12)⟩,Z1553,(R u120 Z2908 120),Z4981⟩,⟨⟨(R u71 Z746 71),Z6358,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1897,Z3380,(R (R Z5177 u84 84) u127 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5407 u114 114) u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1129,Z6885,Z1129,Z1129⟩,(R (R Z2159 u46 46) u58 58),Z3763⟩,⟨⟨(R u7 Z336 7),(R (R Z5741 u114 114) u124 124),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1369,Z7278,Z1369,Z1369⟩,Z2434,(R Z4546 u124 124)⟩,⟨⟨(R u12 Z554 12),Z5966,(R u12 Z554 12),(R u12 Z554 12)⟩,(R (R (R Z1655 u80 80) u94 94) u128 128),(R u121 Z2952 121),(R Z5041 u127 127)⟩,⟨⟨(R u65 Z849 65),Z6426,(R u65 Z849 65),(R u65 Z849 65)⟩,(R (R Z1949 u46 46) u54 54),Z3458,(R Z5207 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5472 u127 127),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1169 71),Z6906,(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2222,Z3824⟩,⟨⟨Z387,(R (R Z5777 u114 114) u124 124),Z387,Z387⟩,⟨Z1396,Z7588,Z1396,Z1396⟩,(R u64 Z2474 64),(R (R Z4687 u114 114) u124 124)⟩,⟨⟨(R Z625 u29 29),Z6034,(R Z625 u29 29),(R Z625 u29 29)⟩,Z1720,(R u57 Z3031 57),(R Z5080 u84 84)⟩,⟨⟨(R (R Z913 u84 84) u114 114),Z6530,(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,(R u7 Z1990 7),Z3551,(R Z5279 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z5342,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z982,Z6658,Z982,Z982⟩,(R u120 Z2059 120),Z3663⟩,⟨⟨Z270,Z5610,Z270,Z270⟩,⟨(R u120 Z1228 120),Z7058,(R u120 Z1228 120),(R u120 Z1228 120)⟩,(R u12 Z2261 12),Z4060⟩,⟨⟨Z483,(R Z5817 u114 114),Z483,Z483⟩,(R (R Z1442 u84 84) u124 124),(R (R Z2741 u54 54) u61 61),(R Z4935 u124 124)⟩,⟨⟨Z705,Z6178,Z705,Z705⟩,(R u116 (R u100 Z1856 100) 116),Z3318,(R Z5148 u84 84)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5381 u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1099 u54 54),Z6754,(R Z1099 u54 54),(R Z1099 u54 54)⟩,(R u57 Z2095 57),Z3713⟩,⟨⟨(R u71 Z320 71),(R (R Z5646 u115 115) u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1312 u58 58),(R Z7188 u80 80),(R Z1312 u58 58),(R Z1312 u58 58)⟩,(R (R Z2345 u110 110) u125 125),Z4276⟩,⟨⟨(R Z540 u76 76),(R (R Z5852 u124 124) u127 127),(R Z540 u76 76),(R Z540 u76 76)⟩,(R u93 Z1581 93),(R u120 (R u116 Z2917 116) 120),(R Z4990 u127 127)⟩,⟨⟨(R u12 Z759 12),Z6374,(R u12 Z759 12),(R u12 Z759 12)⟩,Z1919,Z3386,(R (R (R Z5188 u84 84) u117 117) u124 124)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5414 u117 117) u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1139 7),Z6889,(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2177,Z3780⟩,⟨⟨(R u7 Z340 7),(R (R Z5748 u117 117) u124 124),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1375,Z7490,Z1375,Z1375⟩,(R Z2451 u127 127),(R Z4583 u124 124)⟩,⟨⟨(R u12 Z558 12),Z5982,(R u12 Z558 12),(R u12 Z558 12)⟩,Z1659,(R u121 Z2962 121),(R (R Z5052 u117 117) u124 124)⟩,⟨⟨(R u65 Z856 65),Z6446,(R u65 Z856 65),(R u65 Z856 65)⟩,Z1957,Z3498,Z5239⟩⟩,⟨⟨⟨Z141,(R Z5486 u124 124),Z141,Z141⟩,⟨(R u71 Z1175 71),Z6912,(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2236,Z3837⟩,⟨⟨(R u65 Z421 65),(R (R Z5784 u117 117) u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u12 Z1400 12),Z7592,(R u12 Z1400 12),(R u12 Z1400 12)⟩,(R (R Z2505 u80 80) u128 128),(R (R Z4706 u115 115) u127 127)⟩,⟨⟨(R u93 Z641 93),Z6066,(R u93 Z641 93),(R u93 Z641 93)⟩,(R u100 Z1749 100),(R u121 Z3060 121),(R (R Z5087 u84 84) u127 127)⟩,⟨⟨Z926,Z6554,Z926,Z926⟩,(R u7 Z1996 7),Z3568,(R Z5292 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5346 u114 114),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1023,Z6690,Z1023,Z1023⟩,(R u120 (R u100 Z2068 100) 120),Z3675⟩,⟨⟨Z289,Z5618,Z289,Z289⟩,⟨(R u121 Z1265 121),Z7084,(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R u100 Z2279 100),(R Z4115 u124 124)⟩,⟨⟨(R Z488 u76 76),(R (R Z5827 u114 114) u127 127),(R Z488 u76 76),(R Z488 u76 76)⟩,(R u93 Z1485 93),(R u126 (R u120 Z2813 120) 126),(R Z4946 u114 114)⟩,⟨⟨(R u7 Z714 7),Z6214,(R u7 Z714 7),(R u7 Z714 7)⟩,(R u116 (R u100 Z1861 100) 116),Z3351,(R (R Z5156 u84 84) u127 127)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5391 u114 114),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1105,(R Z6789 u80 80),Z1105,Z1105⟩,(R u121 Z2119 121),Z3719⟩,⟨⟨(R u71 Z327 71),(R Z5715 u124 124),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1336 u94 94),Z7207,(R Z1336 u94 94),(R Z1336 u94 94)⟩,Z2404,(R Z4311 u127 127)⟩,⟨⟨Z545,(R (R (R Z5862 u114 114) u124 124) u127 127),Z545,Z545⟩,(R u93 Z1590 93),(R u57 Z2939 57),(R Z5015 u114 114)⟩,⟨⟨Z811,Z6390,Z811,Z811⟩,(R Z1923 u117 117),Z3443,Z5197⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5437 u114 114),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1146 7),Z6893,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R Z2188 u110 110),Z3786⟩,⟨⟨(R u7 Z344 7),(R Z5755 u114 114),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1387,Z7517,Z1387,Z1387⟩,Z2459,(R Z4618 u127 127)⟩,⟨⟨(R u12 Z562 12),Z5998,(R u12 Z562 12),(R u12 Z562 12)⟩,(R u65 Z1689 65),(R u126 (R u121 Z2998 121) 126),(R Z5066 u84 84)⟩,⟨⟨Z875,Z6494,Z875,Z875⟩,(R Z1974 u110 110),Z3509,(R Z5245 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5497 u114 114) u124 124),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1184,(R Z6932 u80 80),Z1184,Z1184⟩,Z2240,Z3858⟩,⟨⟨(R u65 Z428 65),(R Z5794 u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u12 Z1404 12),Z7747,(R u12 Z1404 12),(R u12 Z1404 12)⟩,(R u57 Z2512 57),(R (R Z4730 u124 124) u127 127)⟩,⟨⟨Z653,(R Z6110 u80 80),Z653,Z653⟩,(R Z1788 u36 36),(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),(R Z5095 u84 84)⟩,⟨⟨Z943,Z6574,Z943,Z943⟩,(R u71 Z2013 71),Z3610,(R (R Z5301 u114 114) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5368 u115 115),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u93 Z1060 93),(R Z6733 u80 80),(R u93 Z1060 93),(R u93 Z1060 93)⟩,(R u120 (R u100 Z2073 100) 120),Z3690⟩,⟨⟨Z295,(R Z5630 u124 124),Z295,Z295⟩,⟨(R u121 (R u93 Z1274 93) 121),Z7094,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,(R (R Z2316 u46 46) u61 61),(R (R Z4183 u84 84) u124 124)⟩,⟨⟨(R Z492 u76 76),(R (R Z5834 u117 117) u127 127),(R Z492 u76 76),(R Z492 u76 76)⟩,(R (R (R u93 Z1496 93) u94 94) u125 125),Z2843,Z4953⟩,⟨⟨(R u7 Z723 7),(R Z6310 u80 80),(R u7 Z723 7),(R u7 Z723 7)⟩,(R u100 Z1866 100),Z3372,(R (R Z5170 u84 84) u124 124)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5397 u114 114),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1124 u94 94),Z6807,(R Z1124 u94 94),(R Z1124 u94 94)⟩,Z2136,Z3738⟩,⟨⟨(R u71 Z332 71),(R Z5730 u124 124),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1341,Z7217,Z1341,Z1341⟩,Z2426,(R Z4463 u124 124)⟩,⟨⟨(R u12 Z550 12),(R (R (R Z5871 u117 117) u124 124) u127 127),(R u12 Z550 12),(R u12 Z550 12)⟩,Z1614,(R u57 Z2946 57),(R Z5027 u124 124)⟩,⟨⟨(R u65 Z840 65),Z6410,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1931,Z3451,Z5201⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5462 u124 124),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1161 71),Z6897,(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2207,Z3806⟩,⟨⟨(R u71 Z366 71),(R Z5767 u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1391,Z7543,Z1391,Z1391⟩,Z2463,(R Z4667 u124 124)⟩,⟨⟨(R u12 Z566 12),Z6014,(R u12 Z566 12),(R u12 Z566 12)⟩,(R u65 Z1698 65),(R u57 Z3021 57),(R Z5075 u84 84)⟩,⟨⟨Z895,Z6510,Z895,Z895⟩,(R u7 Z1981 7),Z3531,Z5270⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5504 u117 117) u124 124),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1206 u56 56),Z6954,(R Z1206 u56 56),(R Z1206 u56 56)⟩,Z2245,Z3863⟩,⟨⟨Z440,(R Z5801 u127 127),Z440,Z440⟩,(R u12 Z1408 12),(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z4905 u84 84)⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z6130,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,(R Z1817 u115 115),Z3231,(R Z5117 u84 84)⟩,⟨⟨(R (R Z968 u84 84) u115 115),Z6606,(R (R Z968 u84 84) u115 115),(R (R Z968 u84 84) u115 115)⟩,(R u71 Z2021 71),Z3635,(R (R Z5309 u117 117) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5325 u124 124),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z976,Z6634,Z976,Z976⟩,(R (R Z2053 u36 36) u56 56),Z3649⟩,⟨⟨Z267,(R Z5606 u124 124),Z267,Z267⟩,⟨Z1222,(R Z7038 u80 80),Z1222,Z1222⟩,Z2254,Z3881⟩,⟨⟨Z472,(R (R Z5812 u117 117) u124 124),Z472,Z472⟩,(R u12 Z1413 12),(R Z2635 u52 52),Z4927⟩,⟨⟨(R (R (R Z702 u80 80) u94 94) u110 110),Z6154,(R (R (R Z702 u80 80) u94 94) u110 110),(R (R (R Z702 u80 80) u94 94) u110 110)⟩,(R u116 (R u100 Z1850 100) 116),(R u64 (R u62 Z3277 62) 64),(R Z5141 u84 84)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z5376 u114 114),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1082,Z6744,Z1082,Z1082⟩,(R u57 Z2086 57),Z3708⟩,⟨⟨(R u7 Z312 7),(R (R Z5641 u114 114) u124 124),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1288,Z7133,Z1288,Z1288⟩,Z2336,(R Z4251 u127 127)⟩,⟨⟨Z531,(R (R Z5846 u115 115) u127 127),Z531,Z531⟩,(R Z1574 u29 29),(R u120 (R u116 Z2910 116) 120),Z4982⟩,⟨⟨(R u71 Z748 71),Z6362,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1898,Z3382,(R (R (R Z5181 u84 84) u114 114) u124 124)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5410 u115 115) u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u7 Z1132 7),(R Z6886 u80 80),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R Z2160 u58 58),Z3775⟩,⟨⟨(R u7 Z337 7),(R (R Z5742 u114 114) u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1372,(R Z7297 u80 80),Z1372,Z1372⟩,Z2438,(R Z4547 u124 124)⟩,⟨⟨(R u12 Z555 12),(R Z5970 u80 80),(R u12 Z555 12),(R u12 Z555 12)⟩,(R (R (R Z1656 u80 80) u94 94) u128 128),(R u121 Z2953 121),(R (R Z5045 u114 114) u124 124)⟩,⟨⟨(R u65 Z851 65),Z6430,(R u65 Z851 65),(R u65 Z851 65)⟩,(R (R Z1950 u46 46) u54 54),Z3469,Z5209⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5474,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1171 71),Z6907,(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2224,Z3830⟩,⟨⟨(R u1 Z398 1),(R (R Z5778 u114 114) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u12 Z1397 12),Z7589,(R u12 Z1397 12),(R u12 Z1397 12)⟩,(R (R Z2501 u110 110) u128 128),(R (R Z4690 u114 114) u127 127)⟩,⟨⟨(R u93 Z628 93),Z6050,(R u93 Z628 93),(R u93 Z628 93)⟩,Z1729,(R u57 Z3032 57),(R Z5081 u84 84)⟩,⟨⟨(R (R Z914 u84 84) u114 114),Z6538,(R (R Z914 u84 84) u114 114),(R (R Z914 u84 84) u114 114)⟩,(R u7 Z1992 7),Z3563,(R Z5283 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z5343,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z984,Z6670,Z984,Z984⟩,(R u100 Z2061 100),Z3670⟩,⟨⟨Z271,(R Z5611 u114 114),Z271,Z271⟩,⟨(R Z1229 u84 84),(R Z7072 u80 80),(R Z1229 u84 84),(R Z1229 u84 84)⟩,Z2269,Z4062⟩,⟨⟨Z485,(R Z5821 u124 124),Z485,Z485⟩,(R (R (R Z1444 u76 76) u84 84) u124 124),(R (R Z2743 u54 54) u61 61),(R Z4936 u127 127)⟩,⟨⟨(R u7 Z707 7),Z6194,(R u7 Z707 7),(R u7 Z707 7)⟩,(R u116 (R u100 Z1858 100) 116),Z3319,(R Z5150 u84 84)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z5383,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1101 u30 30) u54 54),Z6760,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,(R u121 Z2112 121),Z3715⟩,⟨⟨(R u71 Z321 71),(R (R Z5648 u117 117) u124 124),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z7192 u80 80),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,(R (R Z2346 u110 110) u125 125),(R Z4306 u124 124)⟩,⟨⟨(R Z541 u76 76),(R (R (R Z5855 u114 114) u115 115) u124 124),(R Z541 u76 76),(R Z541 u76 76)⟩,(R u93 Z1582 93),(R u120 Z2920 120),Z5005⟩,⟨⟨(R u12 Z771 12),Z6378,(R u12 Z771 12),(R u12 Z771 12)⟩,(R Z1920 u117 117),Z3388,(R (R (R Z5189 u84 84) u117 117) u127 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5417 u124 124) u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1141 7),Z6890,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R Z2183 u110 110),Z3782⟩,⟨⟨(R u7 Z341 7),(R (R Z5749 u117 117) u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1379,Z7491,Z1379,Z1379⟩,(R Z2452 u127 127),(R Z4584 u124 124)⟩,⟨⟨(R u12 Z559 12),Z5986,(R u12 Z559 12),(R u12 Z559 12)⟩,(R u1 Z1663 1),(R u121 Z2963 121),(R (R Z5053 u117 117) u127 127)⟩,⟨⟨Z859,Z6450,Z859,Z859⟩,Z1963,Z3500,Z5240⟩⟩,⟨⟨⟨(R u12 Z158 12),(R Z5487 u127 127),(R u12 Z158 12),(R u12 Z158 12)⟩,⟨Z1177,Z6913,Z1177,Z1177⟩,Z2237,Z3840⟩,⟨⟨(R u65 Z422 65),(R (R Z5785 u117 117) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1401,Z7593,Z1401,Z1401⟩,(R (R (R Z2506 u80 80) u110 110) u128 128),(R (R Z4715 u117 117) u124 124)⟩,⟨⟨(R u93 Z644 93),Z6074,(R u93 Z644 93),(R u93 Z644 93)⟩,(R u100 Z1753 100),(R (R (R Z3069 u115 115) u124 124) u127 127),(R Z5089 u84 84)⟩,⟨⟨Z938,Z6558,Z938,Z938⟩,(R u7 Z1997 7),Z3569,(R Z5293 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5348 u117 117),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1049 u29 29),Z6698,(R Z1049 u29 29),(R Z1049 u29 29)⟩,(R u120 Z2070 120),Z3677⟩,⟨⟨Z292,(R Z5623 u124 124),Z292,Z292⟩,⟨(R u121 (R u93 Z1268 93) 121),Z7085,(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,(R (R Z2291 u76 76) u124 124),(R Z4116 u124 124)⟩,⟨⟨(R Z489 u76 76),(R (R Z5830 u115 115) u124 124),(R Z489 u76 76),(R Z489 u76 76)⟩,(R u93 Z1487 93),(R u126 Z2818 126),(R Z4947 u115 115)⟩,⟨⟨(R u7 Z719 7),Z6218,(R u7 Z719 7),(R u7 Z719 7)⟩,(R u100 Z1862 100),Z3353,(R Z5158 u84 84)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5392 u115 115),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1108,Z6793,Z1108,Z1108⟩,(R u121 Z2121 121),Z3733⟩,⟨⟨(R u71 Z329 71),(R Z5716 u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1337 u94 94),Z7209,(R Z1337 u94 94),(R Z1337 u94 94)⟩,Z2407,(R Z4364 u124 124)⟩,⟨⟨(R u12 Z547 12),(R (R (R Z5864 u115 115) u117 117) u124 124),(R u12 Z547 12),(R u12 Z547 12)⟩,(R u93 Z1591 93),(R u57 Z2940 57),(R Z5016 u115 115)⟩,⟨⟨(R u1 Z814 1),Z6398,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1924,Z3445,Z5198⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5439 u117 117),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1148 7),Z6894,(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2189,Z3801⟩,⟨⟨(R u71 Z361 71),(R Z5759 u124 124),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1388,Z7523,Z1388,Z1388⟩,(R u64 Z2460 64),(R Z4641 u124 124)⟩,⟨⟨(R u12 Z563 12),Z6002,(R u12 Z563 12),(R u12 Z563 12)⟩,(R u65 Z1692 65),Z3018,(R (R Z5071 u84 84) u124 124)⟩,⟨⟨Z877,Z6498,Z877,Z877⟩,(R Z1975 u110 110),Z3519,(R Z5246 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5498 u114 114) u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1193,(R Z6936 u80 80),Z1193,Z1193⟩,Z2241,Z3859⟩,⟨⟨(R u65 Z430 65),(R Z5795 u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,Z1405,(R u57 Z2518 57),(R (R Z4731 u124 124) u127 127)⟩,⟨⟨Z654,Z6114,Z654,Z654⟩,(R Z1789 u36 36),(R u64 Z3219 64),(R (R Z5096 u84 84) u114 114)⟩,⟨⟨(R Z964 u84 84),Z6582,(R Z964 u84 84),(R Z964 u84 84)⟩,(R u71 Z2016 71),Z3613,(R (R Z5302 u114 114) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5371 u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1072 u117 117),Z6734,(R Z1072 u117 117),(R Z1072 u117 117)⟩,(R u100 Z2074 100),Z3691⟩,⟨⟨Z296,(R Z5631 u127 127),Z296,Z296⟩,⟨(R u121 Z1276 121),Z7096,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R (R Z2318 u46 46) u61 61),(R (R Z4186 u84 84) u127 127)⟩,⟨⟨Z493,(R (R Z5837 u124 124) u127 127),Z493,Z493⟩,(R (R (R u93 Z1497 93) u94 94) u125 125),(R Z2850 u56 56),(R Z4964 u124 124)⟩,⟨⟨(R u7 Z725 7),(R Z6334 u80 80),(R u7 Z725 7),(R u7 Z725 7)⟩,Z1871,Z3373,(R (R Z5171 u84 84) u127 127)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5401 u124 124),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1126 u94 94),Z6808,(R Z1126 u94 94),(R Z1126 u94 94)⟩,Z2138,Z3750⟩,⟨⟨(R u71 Z333 71),(R Z5731 u127 127),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1349,Z7223,Z1349,Z1349⟩,Z2428,(R Z4464 u124 124)⟩,⟨⟨(R u12 Z551 12),Z5954,(R u12 Z551 12),(R u12 Z551 12)⟩,(R u64 Z1625 64),(R u57 Z2947 57),(R Z5034 u124 124)⟩,⟨⟨(R u65 Z843 65),Z6414,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1937,Z3452,(R Z5202 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5463 u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1163 71),Z6898,(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2212,Z3808⟩,⟨⟨(R u71 Z367 71),(R Z5768 u114 114),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1392,Z7545,Z1392,Z1392⟩,(R u64 Z2464 64),(R Z4668 u124 124)⟩,⟨⟨Z599,Z6018,Z599,Z599⟩,(R u65 Z1703 65),(R u57 Z3022 57),(R Z5077 u84 84)⟩,⟨⟨Z907,Z6514,Z907,Z907⟩,(R u7 Z1984 7),Z3534,(R Z5272 u115 115)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5505 u117 117) u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1207 u56 56),Z6956,(R Z1207 u56 56),(R Z1207 u56 56)⟩,(R u12 Z2246 12),Z3864⟩,⟨⟨(R u12 Z452 12),(R (R Z5805 u114 114) u124 124),(R u12 Z452 12),(R u12 Z452 12)⟩,Z1409,(R (R Z2585 u54 54) u58 58),(R (R Z4915 u84 84) u114 114)⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z6134,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,(R u100 Z1846 100),(R u64 (R u62 Z3265 62) 64),(R Z5120 u84 84)⟩,⟨⟨Z971,Z6610,Z971,Z971⟩,(R u71 Z2022 71),Z3642,(R (R Z5312 u124 124) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5326 u127 127),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z978,Z6638,Z978,Z978⟩,(R (R Z2055 u36 36) u56 56),Z3651⟩,⟨⟨Z268,(R Z5607 u127 127),Z268,Z268⟩,⟨(R u120 Z1223 120),Z7043,(R u120 Z1223 120),(R u120 Z1223 120)⟩,(R u12 Z2255 12),Z3887⟩,⟨⟨Z473,(R (R Z5813 u117 117) u127 127),Z473,Z473⟩,(R u12 Z1414 12),Z2735,(R Z4931 u114 114)⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z6158,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,(R u116 (R u100 Z1852 100) 116),(R u64 (R u62 Z3280 62) 64),(R (R Z5146 u84 84) u124 124)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z5377 u115 115),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1088,(R Z6749 u80 80),Z1088,Z1088⟩,(R u57 Z2089 57),Z3710⟩,⟨⟨(R u7 Z317 7),(R (R Z5642 u114 114) u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1310 u30 30) u58 58),Z7137,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,(R (R Z2342 u110 110) u125 125),Z4261⟩,⟨⟨Z535,(R (R Z5848 u117 117) u124 124),Z535,Z535⟩,(R Z1576 u29 29),(R u120 (R u116 Z2911 116) 120),(R Z4985 u114 114)⟩,⟨⟨(R u71 Z749 71),Z6366,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1899,Z3384,(R (R (R Z5182 u84 84) u114 114) u127 127)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5411 u115 115) u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u7 Z1135 7),Z6887,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R (R Z2161 u46 46) u58 58),Z3776⟩,⟨⟨(R u7 Z338 7),(R (R Z5745 u115 115) u124 124),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1373,Z7322,Z1373,Z1373⟩,(R Z2448 u127 127),(R Z4550 u127 127)⟩,⟨⟨(R u12 Z556 12),Z5974,(R u12 Z556 12),(R u12 Z556 12)⟩,(R (R Z1657 u80 80) u128 128),(R u121 Z2956 121),(R (R Z5046 u114 114) u127 127)⟩,⟨⟨(R u65 Z853 65),Z6434,(R u65 Z853 65),(R u65 Z853 65)⟩,Z1951,Z3472,(R Z5220 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5475 u114 114),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1172 71),Z6909,(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2226,Z3833⟩,⟨⟨(R u65 Z415 65),(R (R Z5781 u115 115) u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1398,Z7590,Z1398,Z1398⟩,(R (R (R Z2503 u80 80) u110 110) u128 128),(R (R Z4691 u114 114) u127 127)⟩,⟨⟨(R u93 Z631 93),Z6058,(R u93 Z631 93),(R u93 Z631 93)⟩,(R Z1734 u36 36),(R u57 Z3033 57),(R (R Z5083 u84 84) u115 115)⟩,⟨⟨(R Z915 u114 114),Z6542,(R Z915 u114 114),(R Z915 u114 114)⟩,(R u7 Z1993 7),Z3564,(R Z5290 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5344,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z987,Z6674,Z987,Z987⟩,(R u120 Z2064 120),Z3671⟩,⟨⟨Z287,(R Z5615 u124 124),Z287,Z287⟩,⟨Z1235,(R Z7078 u80 80),Z1235,Z1235⟩,(R u100 Z2270 100),Z4082⟩,⟨⟨Z486,(R Z5822 u127 127),Z486,Z486⟩,(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R Z2744 u54 54) u61 61),Z4939⟩,⟨⟨(R u7 Z710 7),Z6202,(R u7 Z710 7),(R u7 Z710 7)⟩,(R u100 Z1859 100),Z3321,(R (R Z5152 u84 84) u115 115)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5384 u114 114),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z6779 u80 80),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,(R u121 Z2115 121),Z3716⟩,⟨⟨(R u71 Z322 71),(R (R Z5649 u117 117) u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z7198 u80 80),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,Z2401,(R Z4307 u124 124)⟩,⟨⟨(R Z543 u76 76),(R (R (R Z5858 u114 114) u117 117) u124 124),(R Z543 u76 76),(R Z543 u76 76)⟩,Z1584,(R u120 (R u116 Z2923 116) 120),(R Z5010 u124 124)⟩,⟨⟨(R u12 Z777 12),Z6382,(R u12 Z777 12),(R u12 Z777 12)⟩,(R Z1921 u117 117),Z3390,(R (R (R Z5192 u84 84) u124 124) u127 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5432,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1143 7),Z6891,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R Z2185 u110 110),Z3783⟩,⟨⟨(R u7 Z342 7),(R (R Z5752 u124 124) u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1381,Z7498,Z1381,Z1381⟩,(R Z2453 u127 127),(R Z4586 u127 127)⟩,⟨⟨(R u12 Z560 12),Z5990,(R u12 Z560 12),(R u12 Z560 12)⟩,(R u1 Z1666 1),(R (R u121 Z2964 121) u125 125),(R (R Z5056 u124 124) u127 127)⟩,⟨⟨Z864,Z6478,Z864,Z864⟩,Z1969,Z3501,(R Z5241 u114 114)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z5492 u124 124),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1182,Z6914,Z1182,Z1182⟩,Z2238,Z3841⟩,⟨⟨(R u65 Z424 65),(R (R Z5788 u124 124) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u12 Z1402 12),Z7594,(R u12 Z1402 12),(R u12 Z1402 12)⟩,Z2507,(R (R Z4718 u117 117) u127 127)⟩,⟨⟨Z647,Z6078,Z647,Z647⟩,(R Z1763 u114 114),(R (R Z3095 u52 52) u58 58),(R Z5091 u84 84)⟩,⟨⟨Z940,Z6566,Z940,Z940⟩,(R u71 Z2007 71),Z3570,(R Z5296 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5350 u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u93 Z1051 93),Z6713,(R u93 Z1051 93),(R u93 Z1051 93)⟩,Z2071,Z3679⟩,⟨⟨Z293,(R Z5624 u127 127),Z293,Z293⟩,⟨(R u121 Z1270 121),Z7087,(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2295,(R Z4118 u127 127)⟩,⟨⟨(R Z490 u76 76),(R (R Z5831 u115 115) u127 127),(R Z490 u76 76),(R Z490 u76 76)⟩,(R u93 Z1490 93),Z2825,(R Z4950 u124 124)⟩,⟨⟨(R u7 Z720 7),Z6222,(R u7 Z720 7),(R u7 Z720 7)⟩,(R u116 (R u100 Z1863 100) 116),Z3357,(R (R Z5163 u84 84) u124 124)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5395 u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1114,Z6795,Z1114,Z1114⟩,(R u121 Z2125 121),Z3735⟩,⟨⟨(R u71 Z330 71),(R Z5723 u124 124),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1339 u94 94),Z7210,(R Z1339 u94 94),(R Z1339 u94 94)⟩,Z2413,(R Z4368 u127 127)⟩,⟨⟨(R u12 Z548 12),(R (R (R Z5865 u115 115) u117 117) u127 127),(R u12 Z548 12),(R u12 Z548 12)⟩,(R Z1604 u127 127),(R u57 Z2941 57),(R Z5019 u124 124)⟩,⟨⟨(R u1 Z817 1),Z6402,(R u1 Z817 1),(R u1 Z817 1)⟩,Z1925,Z3446,Z5199⟩⟩,⟨⟨⟨Z87,(R Z5441 u124 124),Z87,Z87⟩,⟨(R u7 Z1149 7),Z6895,(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2194,Z3803⟩,⟨⟨(R u71 Z363 71),(R Z5760 u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1389,Z7527,Z1389,Z1389⟩,Z2461,(R Z4644 u124 124)⟩,⟨⟨(R u12 Z564 12),Z6006,(R u12 Z564 12),(R u12 Z564 12)⟩,(R u65 Z1694 65),(R u57 Z3019 57),(R (R Z5072 u84 84) u127 127)⟩,⟨⟨Z879,Z6502,Z879,Z879⟩,(R Z1976 u110 110),Z3527,(R Z5266 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5501 u115 115) u124 124),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1194,Z6946,Z1194,Z1194⟩,Z2242,Z3861⟩,⟨⟨(R u65 Z431 65),(R Z5796 u114 114),(R u65 Z431 65),(R u65 Z431 65)⟩,(R u12 Z1406 12),(R (R (R Z2556 u114 114) u115 115) u117 117),(R (R Z4732 u124 124) u127 127)⟩,⟨⟨Z657,Z6118,Z657,Z657⟩,(R Z1790 u36 36),(R u64 Z3220 64),(R (R Z5100 u84 84) u124 124)⟩,⟨⟨(R (R Z966 u84 84) u115 115),Z6586,(R (R Z966 u84 84) u115 115),(R (R Z966 u84 84) u115 115)⟩,(R u71 Z2018 71),Z3620,(R (R Z5305 u115 115) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5372 u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1076,Z6735,Z1076,Z1076⟩,(R u120 (R u100 Z2075 100) 120),Z3692⟩,⟨⟨Z297,(R Z5632 u114 114),Z297,Z297⟩,⟨(R u121 Z1277 121),Z7097,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R (R Z2319 u46 46) u61 61),(R (R Z4187 u84 84) u127 127)⟩,⟨⟨(R u12 Z497 12),(R (R Z5841 u114 114) u124 124),(R u12 Z497 12),(R u12 Z497 12)⟩,(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R Z2877 u115 115) u117 117) u127 127),(R Z4965 u127 127)⟩,⟨⟨(R u71 Z742 71),Z6350,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1879,Z3375,(R (R Z5172 u84 84) u114 114)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5402 u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1127 u94 94),Z6829,(R Z1127 u94 94),(R Z1127 u94 94)⟩,Z2151,Z3754⟩,⟨⟨Z334,(R Z5736 u124 124),Z334,Z334⟩,⟨Z1358,Z7266,Z1358,Z1358⟩,Z2429,(R Z4466 u127 127)⟩,⟨⟨(R u12 Z552 12),Z5958,(R u12 Z552 12),(R u12 Z552 12)⟩,Z1637,(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z5035 u127 127)⟩,⟨⟨(R u65 Z845 65),Z6418,(R u65 Z845 65),(R u65 Z845 65)⟩,(R (R Z1945 u46 46) u54 54),Z3454,(R Z5203 u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5464,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1165 71),Z6900,(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2219,Z3809⟩,⟨⟨(R u71 Z370 71),(R Z5772 u124 124),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1393,Z7568,Z1393,Z1393⟩,(R u64 Z2471 64),(R Z4670 u127 127)⟩,⟨⟨(R Z620 u29 29),Z6026,(R Z620 u29 29),(R Z620 u29 29)⟩,(R u65 Z1704 65),(R u57 Z3029 57),(R Z5078 u84 84)⟩,⟨⟨(R Z911 u84 84),Z6518,(R Z911 u84 84),(R Z911 u84 84)⟩,(R u7 Z1986 7),Z3545,(R Z5275 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5508 u124 124) u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1210,Z6958,Z1210,Z1210⟩,Z2248,Z3866⟩,⟨⟨(R u12 Z453 12),(R (R Z5806 u114 114) u127 127),(R u12 Z453 12),(R u12 Z453 12)⟩,(R u12 Z1410 12),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R Z4919 u84 84) u124 124)⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z6138,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,(R u116 (R u100 Z1847 100) 116),(R u64 (R u62 Z3267 62) 64),(R (R Z5121 u84 84) u114 114)⟩,⟨⟨Z972,Z6614,Z972,Z972⟩,(R u71 Z2023 71),Z3644,Z5314⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5341,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z981,Z6642,Z981,Z981⟩,Z2058,Z3661⟩,⟨⟨Z269,Z5608,Z269,Z269⟩,⟨(R u120 Z1224 120),Z7049,(R u120 Z1224 120),(R u120 Z1224 120)⟩,(R u12 Z2258 12),Z4058⟩,⟨⟨Z476,(R (R Z5816 u124 124) u127 127),Z476,Z476⟩,Z1421,(R (R Z2740 u54 54) u61 61),(R Z4932 u115 115)⟩,⟨⟨(R (R (R Z704 u80 80) u94 94) u110 110),(R Z6174 u80 80),(R (R (R Z704 u80 80) u94 94) u110 110),(R (R (R Z704 u80 80) u94 94) u110 110)⟩,(R u116 (R u100 Z1854 100) 116),(R u64 (R Z3289 u56 56) 64),(R (R Z5147 u84 84) u127 127)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5380 u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1098 u30 30) u54 54),Z6750,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,(R u57 Z2093 57),Z3712⟩,⟨⟨(R u71 Z318 71),(R (R Z5645 u115 115) u124 124),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1311 u30 30) u58 58),Z7149,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,(R (R Z2344 u110 110) u125 125),Z4274⟩,⟨⟨Z538,(R (R Z5849 u117 117) u127 127),Z538,Z538⟩,(R u93 Z1580 93),(R u120 (R u116 Z2916 116) 120),(R Z4989 u124 124)⟩,⟨⟨(R u71 Z751 71),Z6370,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1902,Z3385,(R (R (R Z5185 u84 84) u115 115) u124 124)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5413 u117 117) u124 124),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u7 Z1137 7),Z6888,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R (R Z2162 u46 46) u58 58),Z3778⟩,⟨⟨(R u7 Z339 7),(R (R Z5746 u115 115) u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1374,(R Z7413 u80 80),Z1374,Z1374⟩,(R Z2450 u127 127),(R Z4582 u124 124)⟩,⟨⟨(R u12 Z557 12),Z5978,(R u12 Z557 12),(R u12 Z557 12)⟩,(R (R (R Z1658 u80 80) u94 94) u128 128),(R u121 Z2957 121),(R (R Z5049 u115 115) u124 124)⟩,⟨⟨(R u65 Z854 65),Z6438,(R u65 Z854 65),(R u65 Z854 65)⟩,Z1954,Z3475,(R Z5221 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5479 u124 124),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1174 71),Z6911,(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2233,Z3835⟩,⟨⟨(R u65 Z418 65),(R (R Z5782 u115 115) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1399,Z7591,Z1399,Z1399⟩,(R (R (R Z2504 u80 80) u110 110) u128 128),(R (R Z4702 u115 115) u124 124)⟩,⟨⟨(R u93 Z635 93),Z6062,(R u93 Z635 93),(R u93 Z635 93)⟩,(R u100 Z1740 100),(R u57 Z3034 57),(R (R Z5086 u84 84) u124 124)⟩,⟨⟨(R (R Z916 u84 84) u114 114),Z6550,(R (R Z916 u84 84) u114 114),(R (R Z916 u84 84) u114 114)⟩,(R u7 Z1995 7),Z3566,(R Z5291 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5345,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z994 u52 52),Z6678,(R Z994 u52 52),(R Z994 u52 52)⟩,(R u100 Z2067 100),Z3674⟩,⟨⟨Z288,(R Z5616 u127 127),Z288,Z288⟩,⟨(R u57 Z1239 57),Z7082,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u100 Z2273 100),Z4084⟩,⟨⟨(R Z487 u76 76),(R (R Z5826 u114 114) u124 124),(R Z487 u76 76),(R Z487 u76 76)⟩,(R (R (R Z1446 u76 76) u84 84) u124 124),(R u126 (R u120 Z2812 120) 126),Z4941⟩,⟨⟨(R u7 Z713 7),Z6210,(R u7 Z713 7),(R u7 Z713 7)⟩,(R u116 (R u100 Z1860 100) 116),Z3326,(R (R Z5155 u84 84) u124 124)⟩⟩,⟨⟨⟨Z35,(R Z5388 u124 124),Z35,Z35⟩,⟨Z1103,(R Z6783 u80 80),Z1103,Z1103⟩,(R u121 Z2117 121),Z3718⟩,⟨⟨(R u71 Z324 71),(R (R Z5652 u124 124) u127 127),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1328,Z7204,Z1328,Z1328⟩,Z2402,(R Z4310 u127 127)⟩,⟨⟨(R Z544 u76 76),(R (R (R Z5859 u114 114) u117 117) u127 127),(R Z544 u76 76),(R Z544 u76 76)⟩,Z1585,(R (R u120 Z2928 120) u128 128),(R Z5011 u127 127)⟩,⟨⟨Z782,Z6386,Z782,Z782⟩,(R Z1922 u117 117),Z3441,Z5195⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5435,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1145 7),Z6892,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R Z2187 u110 110),Z3784⟩,⟨⟨(R u7 Z343 7),Z5754,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1384,Z7512,Z1384,Z1384⟩,Z2454,(R Z4614 u124 124)⟩,⟨⟨(R u12 Z561 12),Z5994,(R u12 Z561 12),(R u12 Z561 12)⟩,(R u1 Z1672 1),(R u126 (R u121 Z2997 121) 126),(R Z5060 u84 84)⟩,⟨⟨Z868,Z6490,Z868,Z868⟩,(R Z1971 u110 110),Z3505,(R Z5243 u117 117)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z5493 u127 127),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1183,Z6922,Z1183,Z1183⟩,Z2239,Z3854⟩,⟨⟨(R u65 Z427 65),(R Z5790 u114 114),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1403,Z7596,Z1403,Z1403⟩,(R u57 Z2509 57),(R (R Z4719 u117 117) u127 127)⟩,⟨⟨Z652,Z6102,Z652,Z652⟩,(R Z1787 u36 36),(R u126 Z3204 126),(R Z5093 u84 84)⟩,⟨⟨Z942,Z6570,Z942,Z942⟩,(R u71 Z2012 71),Z3572,(R Z5297 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5351 u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u93 Z1054 93),Z6731,(R u93 Z1054 93),(R u93 Z1054 93)⟩,(R u120 Z2072 120),Z3689⟩,⟨⟨Z294,(R Z5626 u114 114),Z294,Z294⟩,⟨(R u121 Z1271 121),Z7088,(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2310,(R (R Z4182 u84 84) u124 124)⟩,⟨⟨Z491,(R (R Z5833 u117 117) u124 124),Z491,Z491⟩,(R (R (R u93 Z1495 93) u94 94) u125 125),Z2836,(R Z4951 u127 127)⟩,⟨⟨(R u7 Z722 7),(R Z6294 u80 80),(R u7 Z722 7),(R u7 Z722 7)⟩,(R u116 (R u100 Z1864 100) 116),Z3359,(R (R Z5164 u84 84) u127 127)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5396 u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1121,Z6796,Z1121,Z1121⟩,(R u121 Z2128 121),Z3737⟩,⟨⟨(R u71 Z331 71),(R Z5724 u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1340 u94 94),Z7212,(R Z1340 u94 94),(R Z1340 u94 94)⟩,Z2423,(R Z4462 u124 124)⟩,⟨⟨(R u12 Z549 12),(R (R (R Z5868 u115 115) u124 124) u127 127),(R u12 Z549 12),(R u12 Z549 12)⟩,Z1606,(R u57 Z2945 57),(R Z5020 u127 127)⟩,⟨⟨(R u1 Z823 1),Z6406,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1928,Z3449,Z5200⟩⟩,⟨⟨⟨Z88,(R Z5442 u127 127),Z88,Z88⟩,⟨(R u71 Z1158 71),Z6896,(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2198,Z3805⟩,⟨⟨(R u71 Z364 71),(R Z5766 u124 124),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1390,Z7541,Z1390,Z1390⟩,(R u64 Z2462 64),(R Z4666 u124 124)⟩,⟨⟨(R u12 Z565 12),Z6010,(R u12 Z565 12),(R u12 Z565 12)⟩,(R u65 Z1695 65),(R u57 Z3020 57),(R Z5073 u84 84)⟩,⟨⟨Z882,Z6506,Z882,Z882⟩,Z1977,Z3530,(R Z5267 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5502 u115 115) u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1205 u56 56),Z6951,(R Z1205 u56 56),(R Z1205 u56 56)⟩,Z2243,Z3862⟩,⟨⟨Z436,(R Z5800 u124 124),Z436,Z436⟩,Z1407,(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z4904 u84 84)⟩,⟨⟨Z663,Z6126,Z663,Z663⟩,Z1791,(R u64 Z3221 64),(R (R Z5101 u84 84) u127 127)⟩,⟨⟨(R (R Z967 u84 84) u115 115),Z6602,(R (R Z967 u84 84) u115 115),(R (R Z967 u84 84) u115 115)⟩,(R u71 Z2019 71),Z3633,(R (R Z5308 u117 117) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5373,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1077,Z6737,Z1077,Z1077⟩,(R u120 Z2076 120),Z3696⟩,⟨⟨Z298,(R Z5636 u124 124),Z298,Z298⟩,⟨(R u121 (R u93 Z1279 93) 121),Z7130,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,(R (R Z2320 u46 46) u61 61),(R Z4247 u124 124)⟩,⟨⟨(R u12 Z500 12),(R (R Z5842 u114 114) u127 127),(R u12 Z500 12),(R u12 Z500 12)⟩,(R (R u93 Z1499 93) u125 125),(R u120 (R u116 Z2905 116) 120),Z4980⟩,⟨⟨(R u71 Z745 71),Z6354,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1893,Z3378,(R (R Z5176 u84 84) u124 124)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5406 u114 114) u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1128 u94 94),Z6884,(R Z1128 u94 94),(R Z1128 u94 94)⟩,(R (R Z2157 u46 46) u58 58),Z3756⟩,⟨⟨(R u7 Z335 7),(R Z5737 u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1364,Z7267,Z1364,Z1364⟩,Z2431,(R Z4467 u127 127)⟩,⟨⟨(R u12 Z553 12),Z5962,(R u12 Z553 12),(R u12 Z553 12)⟩,(R (R Z1654 u94 94) u128 128),(R u121 Z2949 121),(R Z5040 u124 124)⟩,⟨⟨(R u65 Z847 65),Z6422,(R u65 Z847 65),(R u65 Z847 65)⟩,(R (R Z1948 u46 46) u54 54),Z3456,(R Z5206 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5471 u124 124),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1167 71),Z6903,(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2220,Z3823⟩,⟨⟨(R Z386 u80 80),(R Z5773 u127 127),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨Z1394,Z7578,Z1394,Z1394⟩,Z2472,(R (R Z4686 u114 114) u124 124)⟩,⟨⟨Z621,Z6030,Z621,Z621⟩,Z1712,(R u57 Z3030 57),(R Z5079 u84 84)⟩,⟨⟨(R (R Z912 u84 84) u114 114),Z6522,(R (R Z912 u84 84) u114 114),(R (R Z912 u84 84) u114 114)⟩,(R u7 Z1987 7),Z3550,(R Z5276 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z5600,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u120 Z1212 120),Z6961,(R u120 Z1212 120),(R u120 Z1212 120)⟩,(R u12 Z2249 12),Z3868⟩,⟨⟨(R u12 Z456 12),(R (R Z5809 u115 115) u124 124),(R u12 Z456 12),(R u12 Z456 12)⟩,(R u12 Z1411 12),Z2629,(R (R Z4920 u84 84) u127 127)⟩,⟨⟨Z683,Z6142,Z683,Z683⟩,(R u100 Z1848 100),(R u64 (R u62 Z3268 62) 64),(R (R Z5125 u84 84) u124 124)⟩,⟨⟨Z973,Z6618,Z973,Z973⟩,Z2030,Z3645,Z5316⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21157 ok21157)
