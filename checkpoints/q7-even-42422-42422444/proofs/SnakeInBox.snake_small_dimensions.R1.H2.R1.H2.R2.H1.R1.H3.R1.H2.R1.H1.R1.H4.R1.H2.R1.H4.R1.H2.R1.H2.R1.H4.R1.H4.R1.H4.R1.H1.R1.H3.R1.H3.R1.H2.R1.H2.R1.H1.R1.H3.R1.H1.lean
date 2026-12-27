import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s22559 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 8412724198492798189612) (lf 90117) (lf 90117)) (node (lf 129205167038635) (lf 134701180649508) (lf 129205167038635) (lf 129205167038635)) (lf 48934106603593) (lf 3244321)) (node (node (lf 352267) (lf 116560715481146) (lf 352267) (lf 352267)) (node (lf 1414162721943142426) (lf 6124985639985762959368) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 6510288929) (lf 3539285)) (node (node (lf 14161240211) (lf 126458065109076) (lf 14161240211) (lf 14161240211)) (node (lf 48933166948361) (lf 7969660049559096819724) (lf 48933166948361) (lf 48933166948361)) (lf 9224444023324234498250) (lf 1008918475777507404)) (node (node (lf 158336117121052) (lf 1130484879725854732) (lf 158336117121052) (lf 158336117121052)) (node (lf 12396716473472877428752) (lf 738675003700281370) (lf 12396716473472877428752) (lf 12396716473472877428752)) (lf 8121147479) (lf 11543085096))) (node (node (node (lf 1597573) (lf 123151745351732) (lf 1597573) (lf 1597573)) (node (lf 1351106279510409228) (lf 1130512369261789222) (lf 1351106279510409228) (lf 1351106279510409228)) (lf 52232909905947) (lf 3457325)) (node (node (lf 112711552868493) (lf 1080980466318344264) (lf 112711552868493) (lf 112711552868493)) (node (lf 14161584323) (lf 6125012661583527231496) (lf 14161584323) (lf 14161584323)) (lf 15772459235) (lf 3539301)) (node (node (lf 1252047976952643590) (lf 126458467762266) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 8634004080183119200394) (lf 7305649320498383061004) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 62129856929895) (lf 15435874315)) (node (node (lf 12013887651) (lf 1130493676355878932) (lf 12013887651) (lf 12013887651)) (node (lf 14698602707) (lf 972886377069330464) (lf 14698602707) (lf 14698602707)) (lf 1941725) (lf 981901273039798312))) (node (node (node (lf 2483200005) (lf 15033172020) (lf 2483200005) (lf 2483200005)) (node (lf 16040452267) (lf 138001997414448) (lf 16040452267) (lf 16040452267)) (lf 14832853197) (lf 3424567)) (node (node (lf 1433739) (lf 15435874376) (lf 1433739) (lf 1433739)) (node (lf 125908377182403) (lf 6272640657369000624136) (lf 125908377182403) (lf 125908377182403)) (lf 15369543845) (lf 3375481)) (node (node (lf 10404368996933625331722) (lf 8855491124144743727206) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 990904631520952460) (lf 6125012668180596998164) (lf 990904631520952460) (lf 990904631520952460)) (lf 1974385) (lf 94568469331996)) (node (node (lf 125355869642884) (lf 1130511268676403222) (lf 125355869642884) (lf 125355869642884)) (node (lf 121510599237829) (lf 891803990382477350) (lf 121510599237829) (lf 121510599237829)) (lf 3514795) (lf 125352379449384))) (node (node (node (lf 1122439) (lf 14227767350) (lf 1122439) (lf 1122439)) (node (lf 12550824099) (lf 1130534361642156102) (lf 12550824099) (lf 12550824099)) (lf 123710025195679) (lf 3260747)) (node (node (lf 139273) (lf 128656551526476) (lf 139273) (lf 139273)) (node (lf 98531217821735768159698950) (lf 8191237149027105013768) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 16175128805) (lf 85770966990876)) (node (node (lf 18143888187405) (lf 1130494775062216712) (lf 18143888187405) (lf 18143888187405)) (node (lf 13893198023) (lf 7305676346494193844244) (lf 13893198023) (lf 13893198023)) (lf 2007219) (lf 963856090218020892)) (node (node (lf 22542605918217) (lf 1130525562596212762) (lf 22542605918217) (lf 22542605918217)) (node (lf 122610110881991) (lf 8191246189211708604484) (lf 122610110881991) (lf 122610110881991)) (lf 3195157) (lf 954857684640268332)))) (node (node (node (node (lf 286727) (lf 1026915281094344748) (lf 286727) (lf 286727)) (node (lf 6862972516324592599178) (lf 1103490771363348516) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 66526426882121) (lf 3162407)) (node (node (lf 1400971) (lf 125356808634426) (lf 1400971) (lf 1400971)) (node (lf 102816351084699) (lf 7453151213295266594824) (lf 102816351084699) (lf 102816351084699)) (lf 123709958095064) (lf 3359067)) (node (node (lf 46732801187861) (lf 14228062292) (lf 46732801187861) (lf 46732801187861)) (node (lf 58829174300739) (lf 6051225687487578062860) (lf 58829174300739) (lf 58829174300739)) (lf 9224444022773874507946) (lf 1026937272333533268)) (node (node (lf 1335331) (lf 1130493675819008012) (lf 1335331) (lf 1335331)) (node (lf 6107603027) (lf 972862187813208090) (lf 6107603027) (lf 6107603027)) (lf 7986667575) (lf 119852807651368))) (node (node (node (lf 1335435) (lf 112158239719476) (lf 1335435) (lf 1335435)) (node (lf 129753983303820) (lf 1130525563401519142) (lf 129753983303820) (lf 129753983303820)) (lf 1558297154224209946) (lf 3244337)) (node (node (lf 112711552966797) (lf 1026938369496236104) (lf 112711552966797) (lf 112711552966797)) (node (lf 15235342531) (lf 747672307484590088) (lf 15235342531) (lf 15235342531)) (lf 15772442819) (lf 3441003)) (node (node (lf 963857191810515078) (lf 131956025983066) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1679437) (lf 7969741114352389636108) (lf 1679437) (lf 1679437)) (lf 110620845065368920025317422) (lf 983047)) (node (node (lf 29140078370853) (lf 137998641790996) (lf 29140078370853) (lf 29140078370853)) (node (lf 14698569875) (lf 7453232293481722200100) (lf 14698569875) (lf 14698569875)) (lf 925793) (lf 1053958868151468072))) (node (node (node (lf 13221568645) (lf 15704342580) (lf 13221568645) (lf 13221568645)) (node (lf 26941055115281) (lf 138003205521456) (lf 26941055115281) (lf 26941055115281)) (lf 15101304989) (lf 3506491)) (node (node (lf 1695879) (lf 983112) (lf 1695879) (lf 1695879)) (node (lf 1026937276964839618) (lf 7453232278088559411208) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 61029808136231) (lf 3506553)) (node (node (lf 120409073885339) (lf 15704457322) (lf 120409073885339) (lf 120409073885339)) (node (lf 1062970472097415308) (lf 738671705165398036) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 16175186156) (lf 10469408796)) (node (node (lf 30239724216359) (lf 1130525562327777302) (lf 30239724216359) (lf 30239724216359)) (node (lf 9003002018649834406084) (lf 7969876236634862157862) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3260681) (lf 16107044904))) (node (node (node (lf 1122313) (lf 14630469686) (lf 1122313) (lf 1122313)) (node (lf 169328347856916) (lf 5460866824533992112136) (lf 169328347856916) (lf 169328347856916)) (lf 8265145767599913156766) (lf 3457357)) (node (node (lf 9731940489) (lf 8412679184486756958292) (lf 9731940489) (lf 9731940489)) (node (lf 963883583311200390) (lf 8191246156226359771144) (lf 963883583311200390) (lf 963883583311200390)) (lf 1966310) (lf 116557292929064)) (node (node (lf 121506572230797) (lf 1103489669972656136) (lf 121506572230797) (lf 121506572230797)) (node (lf 16040714439) (lf 8191237155624174780436) (lf 16040714439) (lf 16040714439)) (lf 2023603) (lf 1008892086491807772)) (node (node (lf 1400875) (lf 137999849668640) (lf 1400875) (lf 1400875)) (lf 119311441649815) (lf 3227927) (lf 112161729380396)))) (node (node (node (node (lf 286739) (lf 128654404042796) (lf 286739) (lf 286739)) (node (lf 8633913991695749628042) (lf 1130525563267301412) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 66526963769417) (lf 3309863)) (node (node (lf 42333143932933) (lf 131953878499386) (lf 42333143932933) (lf 42333143932933)) (node (lf 12483674270) (lf 6051207670890045292552) (lf 12483674270) (lf 12483674270)) (lf 15101296856) (lf 3318163)) (node (node (lf 14295408787) (lf 123159664394326) (lf 14295408787) (lf 14295408787)) (node (lf 99740291233317385855918090) (lf 7969687071156861091852) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 15906726061) (lf 1026943869403299936)) (node (node (lf 6644097059) (lf 1130512367516958732) (lf 6644097059) (lf 6644097059)) (node (lf 5839151171) (lf 8191246166121964421146) (lf 5839151171) (lf 5839151171)) (lf 206716307161176) (lf 102262634922024))) (node (node (node (lf 1597603) (lf 1035944469373550644) (lf 1597603) (lf 1597603)) (node (lf 3288719403) (lf 1103489672254357546) (lf 3288719403) (lf 3288719403)) (lf 122610245001371) (lf 3375413)) (node (node (lf 7527046286980976582794) (lf 119854821228616) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1613893) (lf 909801896485847048) (lf 1613893) (lf 1613893)) (lf 195719848542244) (lf 3309935)) (node (node (lf 1220745) (lf 126458870415456) (lf 1220745) (lf 1220745)) (node (lf 1495237412451287052) (lf 7305793435686459179020) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 132507192090799) (lf 1008892084880736284)) (node (node (lf 88255274378863047984037892) (lf 1130534358286712852) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 48933972254741) (lf 972867685371478052) (lf 48933972254741) (lf 48933972254741)) (lf 3219847) (lf 14362001448))) (node (node (node (lf 11074183301) (lf 102262634922038) (lf 11074183301) (lf 11074183301)) (node (lf 11215841098488869093392) (lf 1103490773510832196) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 8265136760400524181660) (lf 3227973)) (node (node (lf 7600842271574581133446) (lf 963882478497087564) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 8412670172895966150788) (lf 7231889363602151653384) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 16577847527) (lf 3416479)) (node (node (lf 8043492070650799079562) (lf 1130484879457419272) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 778319) (lf 972858889278324756) (lf 778319) (lf 778319)) (lf 811091) (lf 837755300651417628)) (node (node (lf 88859811084653856798556166) (lf 1130494776270176282) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 9003002018649834291348) (lf 891806189405732906) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3195149) (lf 1026915279751774252))) (node (node (node (lf 79791760605864921497911300) (lf 15301640246) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 30239992635415) (lf 6124949611188743929864) (lf 30239992635415) (lf 30239992635415)) (lf 1004422578034032798) (lf 3211601)) (node (node (lf 1812111379) (lf 119860995244116) (lf 1812111379) (lf 1812111379)) (node (lf 8486466157489704943750) (lf 666609712812425228) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 61030076604459) (lf 981879282806915079)) (node (node (lf 120956816359564) (lf 1103492968507588616) (lf 120956816359564) (lf 120956816359564)) (node (lf 7583948873) (lf 7305604289999667413014) (lf 7583948873) (lf 7583948873)) (lf 1859795) (lf 128653330300956)) (node (node (lf 90067113590792198824411146) (lf 138001997414432) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 9076798002144061571270) (lf 3162395) (lf 116559775957036)))) (node (node (node (node (lf 1106053) (lf 442420) (lf 1106053) (lf 1106053)) (node (lf 24741897609229) (lf 134701314867238) (lf 24741897609229) (lf 24741897609229)) (lf 15101272279) (lf 3195179)) (node (node (lf 86321394720901) (lf 13690830920) (lf 86321394720901) (lf 86321394720901)) (node (lf 5033746499) (lf 7305586267904576503816) (lf 5033746499) (lf 5033746499)) (lf 7181492323) (lf 3391845)) (node (node (lf 14295408773) (lf 131955757547606) (lf 14295408773) (lf 14295408773)) (node (lf 120410282221763) (lf 891789696731185164) (lf 120410282221763) (lf 120410282221763)) (lf 15906676941) (lf 15033171975)) (node (node (lf 15235063971) (lf 1130534357749841932) (lf 15235063971) (lf 15235063971)) (node (lf 14430150867) (lf 891806189405683744) (lf 14430150867) (lf 14430150867)) (lf 2056429) (lf 589864))) (node (node (node (lf 1409359877) (lf 14362001460) (lf 1409359877) (lf 1409359877)) (node (lf 7449468971) (lf 1130534359763107882) (lf 7449468971) (lf 7449468971)) (lf 9224362949183415074970) (lf 3506485)) (node (node (lf 1302673) (lf 15033172040) (lf 1302673) (lf 1302673)) (node (lf 55531042054213) (lf 7231862342004387381256) (lf 55531042054213) (lf 55531042054213)) (lf 15369789637) (lf 3391859)) (node (node (lf 118757323341960) (lf 15033368672) (lf 118757323341960) (lf 118757323341960)) (node (lf 121509793849485) (lf 7305586274501646270484) (lf 121509793849485) (lf 121509793849485)) (lf 131407411994799) (lf 774704901304713244)) (node (node (lf 125355869642914) (lf 1130494776001740822) (lf 125355869642914) (lf 125355869642914)) (node (lf 1531272257522401300) (lf 8191237164420267802660) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3285391) (lf 14630469672))) (node (node (node (lf 73735) (lf 1008922871206674486) (lf 73735) (lf 73735)) (node (lf 1466419) (lf 1130514570432561222) (lf 1466419) (lf 1466419)) (lf 12913153249393756520526) (lf 3293511)) (node (node (lf 3288473613) (lf 1026932873280389196) (lf 3288473613) (lf 3288473613)) (node (lf 56630687899719) (lf 972852292208689160) (lf 56630687899719) (lf 56630687899719)) (lf 16577781927) (lf 116557292929035)) (node (node (lf 1286173) (lf 137997836353544) (lf 1286173) (lf 1286173)) (node (lf 7449731147) (lf 7305649324896429572116) (lf 7449731147) (lf 7449731147)) (lf 2023669) (lf 10469572636)) (node (node (lf 126455045701766) (lf 1103490770692259866) (lf 126455045701766) (lf 126455045701766)) (node (lf 52232641372183) (lf 972885277557686320) (lf 52232641372183) (lf 52232641372183)) (lf 3244303) (lf 11543167020))) (node (node (node (lf 79174032212100) (lf 983094) (lf 79174032212100) (lf 79174032212100)) (node (lf 11437512780695877238806) (lf 5534689829625983565832) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 53332690018337) (lf 3391829)) (node (node (lf 14161191059) (lf 123159530176596) (lf 14161191059) (lf 14161191059)) (node (lf 4899528713) (lf 666609713886167052) (lf 4899528713) (lf 4899528713)) (lf 130307900334251) (lf 125353386082376)) (node (node (lf 1302679) (lf 1103503963624030216) (lf 1302679) (lf 1302679)) (node (lf 6510157841) (lf 891795194289455126) (lf 6510157841) (lf 6510157841)) (lf 2007269) (lf 94562832187432)) (node (node (lf 102816082665643) (lf 138004682096672) (lf 102816082665643) (lf 102816082665643)) (lf 9076798002144061472918) (lf 3490077) (lf 117659287601196))))) (node (node (node (node (node (lf 155653) (lf 8855446056262632734764) (lf 155653) (lf 155653)) (node (lf 102816082649251) (lf 137999715532836) (lf 102816082649251) (lf 102816082649251)) (lf 66526426882133) (lf 3277089)) (node (node (lf 614411) (lf 963872582892437562) (lf 614411) (lf 614411)) (node (lf 12550824107) (lf 666607514862911496) (lf 12550824107) (lf 12550824107)) (lf 6510288929) (lf 3359063)) (node (node (lf 7748434236364146507923) (lf 1053958869091172436) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 5973286921) (lf 8191020978444014092300) (lf 5973286921) (lf 5973286921)) (lf 9224444023324234498218) (lf 1026932874287022156)) (node (node (lf 1297089471455658000) (lf 1130488178260787212) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 12396716473472877395984) (lf 747682203089240090) (lf 12396716473472877395984) (lf 12396716473472877395984)) (lf 8121147447) (lf 4832264232))) (node (node (node (lf 1204359) (lf 8053653556) (lf 1204359) (lf 1204359)) (node (lf 95119232770189) (lf 1130514568285077542) (lf 95119232770189) (lf 95119232770189)) (lf 52232909840411) (lf 3522861)) (node (node (lf 95118293049477) (lf 116556286296136) (lf 95118293049477) (lf 95118293049477)) (node (lf 15235326147) (lf 7231817306008113594376) (lf 15235326147) (lf 15235326147)) (lf 15369789635) (lf 3457383)) (node (node (lf 1252047979033059334) (lf 8855491117547673960538) (lf 1252047979033059334) (lf 1252047979033059334)) (node (lf 8634058124478226456714) (lf 7969732107153134878732) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 62129856897103) (lf 131950456012912)) (node (node (lf 15235113123) (lf 1130494775867523092) (lf 15235113123) (lf 15235113123)) (node (lf 14430134467) (lf 999907975236206624) (lf 14430134467) (lf 14430134467)) (lf 137455329968348) (lf 1008922871206674472))) (node (node (node (lf 4630683653) (lf 125352379449396) (lf 4630683653) (lf 4630683653)) (node (lf 1433767) (lf 134703730999344) (lf 1433767) (lf 1433767)) (lf 14832853149) (lf 3359035)) (node (node (lf 1695883) (lf 128650914381896) (lf 1695883) (lf 1695883)) (node (lf 125908377247941) (lf 747672308155727880) (lf 125908377247941) (lf 125908377247941)) (lf 9003074083391570215076) (lf 3408249)) (node (node (lf 120407194837147) (lf 128658296356966) (lf 120407194837147) (lf 120407194837147)) (node (lf 1062962225558880396) (lf 7231817312605183361044) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 925807) (lf 954848888547082268)) (node (node (lf 1368103) (lf 1103490770423824406) (lf 1368103) (lf 1368103)) (node (lf 121510599237781) (lf 909818389160394790) (lf 121510599237781) (lf 121510599237781)) (lf 3178761) (lf 15301640232))) (node (node (node (lf 1237127) (lf 1008923970718318646) (lf 1237127) (lf 1237127)) (node (lf 12550824083) (lf 1130525565817438282) (lf 12550824083) (lf 12550824083)) (lf 123710025162911) (lf 3342667)) (node (node (lf 3288604689) (lf 131955086458956) (lf 3288604689) (lf 3288604689)) (node (lf 118211393151171) (lf 8781532959386884407304) (lf 118211393151171) (lf 118211393151171)) (lf 16108011748) (lf 1008892087498440732)) (node (node (lf 1279038238836817932) (lf 1130496974085505032) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 14966972619) (lf 882786895388868628) (lf 14966972619) (lf 14966972619)) (lf 2056439) (lf 117658213859356)) (node (node (lf 26940786663433) (lf 1130534358689366042) (lf 26940786663433) (lf 26940786663433)) (node (lf 135804653084887) (lf 8191264204709729747014) (lf 135804653084887) (lf 135804653084887)) (lf 3227925) (lf 1008900880974020652)))) (node (node (node (node (lf 548871) (lf 125355869110316) (lf 548871) (lf 548871)) (node (lf 8633859947400709554314) (lf 1130514568150859812) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 53332287332425) (lf 3211559)) (node (node (lf 1663115) (lf 8855473085556978401338) (lf 1663115) (lf 1663115)) (node (lf 1126002723126591642) (lf 7969660047360073564168) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 123709958095064) (lf 3391835)) (node (node (lf 46732801122309) (lf 981902374564741206) (lf 46732801122309) (lf 46732801122309)) (node (lf 58829979639883) (lf 6125012663782550487052) (lf 58829979639883) (lf 58829979639883)) (lf 16175177963) (lf 1035944471588290644)) (node (node (lf 2617548835) (lf 1130494775330652172) (lf 2617548835) (lf 2617548835)) (node (lf 5704933443) (lf 7305658335394219212826) (lf 5704933443) (lf 5704933443)) (lf 16577781975) (lf 8053489704))) (node (node (node (lf 1597579) (lf 13690830900) (lf 1597579) (lf 1597579)) (node (lf 1062944631225090188) (lf 1130534359494672422) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 1558295504352788506) (lf 3260721)) (node (node (lf 6346382602072256233604) (lf 117655797940296) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 14161633475) (lf 74770012176392) (lf 14161633475) (lf 14161633475)) (lf 15772442787) (lf 3457387)) (node (node (lf 1237141) (lf 14630715482) (lf 1237141) (lf 1237141)) (node (lf 5167996997) (lf 8191102043237306908684) (lf 5167996997) (lf 5167996997)) (lf 13503521126143398363182) (lf 983051)) (node (node (lf 55528357437477) (lf 1103489670777962516) (lf 55528357437477) (lf 55528357437477)) (node (lf 8043744303020015894674) (lf 7969741127546529169444) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3162371) (lf 116556286296104))) (node (node (node (lf 10000375941) (lf 16107044916) (lf 10000375941) (lf 10000375941)) (node (lf 62125695672361) (lf 134705073340464) (lf 62125695672361) (lf 62125695672361)) (lf 14832804045) (lf 3350935)) (node (node (lf 1433759) (lf 8486457149184428113996) (lf 1433759) (lf 1433759)) (node (lf 954875284410613892) (lf 7969741112153366380552) (lf 954875284410613892) (lf 954875284410613892)) (lf 13208400242012121219110) (lf 3539321)) (node (node (lf 120409073901723) (lf 16107110512) (lf 120409073901723) (lf 120409073901723)) (node (lf 1695823) (lf 747678904554356756) (lf 1695823) (lf 1695823)) (lf 974947) (lf 1008892084880850972)) (node (node (lf 56628003282983) (lf 1130534358420930582) (lf 56628003282983) (lf 56628003282983)) (node (lf 9003002018649834406036) (lf 7453376409769309945894) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3293449) (lf 983080))) (node (node (node (lf 40134925950981) (lf 1035951066443415606) (lf 40134925950981) (lf 40134925950981)) (node (lf 1387137825643986964) (lf 5534653800828964536328) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 1008928926708973726) (lf 3490125)) (node (node (lf 9731932296) (lf 963886876543598676) (lf 9731932296) (lf 9731932296)) (node (lf 1035941177349128326) (lf 8191327221019652587528) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 1966308) (lf 123154362794024)) (node (node (lf 121506572181645) (lf 1130511267736879112) (lf 121506572181645) (lf 121506572181645)) (node (lf 16040845519) (lf 7453376399873705295892) (lf 16040845519) (lf 16040845519)) (lf 2056419) (lf 123155772080156)) (node (node (lf 58827831877675) (lf 138000118136864) (lf 58827831877675) (lf 58827831877675)) (lf 122609976631495) (lf 3277079) (lf 8265096202707324796972)))) (node (node (node (node (lf 548883) (lf 131952938975276) (lf 548883) (lf 548883)) (node (lf 1417261) (lf 1130534359360454692) (lf 1417261) (lf 1417261)) (lf 12691900407449987498056) (lf 3326247)) (node (node (lf 42334217805837) (lf 12483231802) (lf 42334217805837) (lf 42334217805837)) (node (lf 1597507) (lf 6124994647185017716744) (lf 1597507) (lf 1597507)) (lf 1859683) (lf 3342687)) (node (node (lf 117108525670547) (lf 1026938370838528086) (lf 117108525670547) (lf 117108525670547)) (node (lf 113813212455107) (lf 738667307118886924) (lf 113813212455107) (lf 113813212455107)) (lf 16175177957) (lf 1035951068658057312)) (node (node (lf 11208532131) (lf 1130514566540247052) (lf 11208532131) (lf 11208532131)) (node (lf 5839151123) (lf 882795691481792544) (lf 5839151123) (lf 5839151123)) (lf 2056427) (lf 12482723880))) (node (node (node (lf 7158066364012550996100) (lf 116556286296116) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3288719399) (lf 1130512369530224682) (lf 3288719399) (lf 3288719399)) (lf 9224371956933029675210) (lf 3391797)) (node (node (lf 7527046286980775231620) (lf 14630469704) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 46734143692867) (lf 972852292208558088) (lf 46734143692867) (lf 46734143692867)) (lf 1603336999258325028) (lf 3342703)) (node (node (lf 14563844233) (lf 128657893703776) (lf 14563844233) (lf 14563844233)) (node (lf 121509793849541) (lf 8191246158425383026700) (lf 121509793849541) (lf 121509793849541)) (lf 132507192058063) (lf 1026906483658653724)) (node (node (lf 125905692565667) (lf 1130488178931875862) (lf 125905692565667) (lf 125905692565667)) (node (lf 1531272257522516036) (lf 7305793448880598712356) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3227907) (lf 1008926169741606952))) (node (node (node (lf 13221666949) (lf 8053653558) (lf 13221666949) (lf 13221666949)) (node (lf 91882494582086001678942224) (lf 1103500669115629636) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 1826911) (lf 3162439)) (node (node (lf 1187857) (lf 981896877006602316) (lf 1187857) (lf 1187857)) (node (lf 1026937276964839556) (lf 7305676339897124077576) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 16040911047) (lf 3383707)) (node (node (lf 8043618172539944263818) (lf 1103464381204840456) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 909391) (lf 6125057704176870785044) (lf 909391) (lf 909391)) (lf 811059) (lf 102265050841116)) (node (node (lf 88859811120685952352403462) (lf 1130496975293464602) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1761367) (lf 7453376411968333201450) (lf 1761367) (lf 1761367)) (lf 3244301) (lf 94566053478444))) (node (node (node (lf 9740205152082650513412) (lf 15435874358) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 65424633159703) (lf 7231754255613330292744) (lf 65424633159703) (lf 65424633159703)) (lf 1843297) (lf 3244369)) (node (node (lf 1812127763) (lf 8412724220483030745172) (lf 1812127763) (lf 1812127763)) (node (lf 4899528773) (lf 6051198665889813790732) (lf 4899528773) (lf 4899528773)) (lf 1630363545429098570) (lf 981879286095626284)) (node (node (lf 10671579287) (lf 1130514566271811592) (lf 10671579287) (lf 10671579287)) (node (lf 6510190665) (lf 891795194289324054) (lf 6510190665) (lf 6510190665)) (lf 1859763) (lf 131951865233436)) (node (node (lf 90068884478223274941366282) (lf 138002265882656) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 8191327264458147414166) (lf 3195163) (lf 8043744281021662281772)))) (node (node (node (node (lf 1138821) (lf 12482723892) (lf 1138821) (lf 1138821)) (node (lf 26941055082509) (lf 137999849750566) (lf 26941055082509) (lf 26941055082509)) (lf 15101272277) (lf 3244331)) (node (node (lf 112709673787525) (lf 963886874261880904) (lf 112709673787525) (lf 112709673787525)) (node (lf 97322144410151951708749891) (lf 7969669054559328321544) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (lf 6913024067) (lf 3424613)) (node (node (lf 954848892909928580) (lf 14362280022) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 129207314784459) (lf 972854491231813644) (lf 129207314784459) (lf 129207314784459)) (lf 15906676909) (lf 15033491552)) (node (node (lf 11476983971) (lf 1130488178797658132) (lf 11476983971) (lf 11476983971)) (node (lf 14698586323) (lf 108856349163552) (lf 14698586323) (lf 14698586323)) (lf 2056413) (lf 954875276826345512))) (node (node (node (lf 2483101701) (lf 119854821228596) (lf 2483101701) (lf 2483101701)) (node (lf 7449468967) (lf 134703328297008) (lf 7449468967) (lf 7449468967)) (lf 9224371956382669815962) (lf 3522869)) (node (node (lf 1433745) (lf 1053967664244621384) (lf 1433745) (lf 1433745)) (node (lf 55531042086981) (lf 7305649318299359805448) (lf 55531042086981) (lf 55531042086981)) (lf 15369789605) (lf 3424627)) (node (node (lf 1269787) (lf 128658162139236) (lf 1269787) (lf 1269787)) (node (lf 121509793800333) (lf 7969669061156398088212) (lf 121509793800333) (lf 121509793800333)) (lf 1080995317913600174) (lf 8043555121041219354652)) (node (node (lf 1026915284114751620) (lf 1130496975025029142) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 121510599237843) (lf 8781532974780047196196) (lf 121510599237843) (lf 121510599237843)) (lf 3318163) (lf 1026943867054456872))) (node (node (node (lf 188423) (lf 1035944469373550646) (lf 188423) (lf 188423)) (node (lf 3691421747) (lf 1103500669249847366) (lf 3691421747) (lf 3691421747)) (lf 1576312652513853518) (lf 3342663)) (node (node (lf 139277) (lf 125358016593996) (lf 139277) (lf 139277)) (node (lf 98530627489893313900199942) (lf 7305793433487435923464) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 15503777959) (lf 123154362793995)) (node (node (lf 18143888236565) (lf 1103472077786349576) (lf 18143888236565) (lf 18143888236565)) (node (lf 6375989319) (lf 747678905225494548) (lf 6375989319) (lf 6375989319)) (lf 2056437) (lf 112160655638556)) (node (node (lf 126455515504774) (lf 1130512368456482842) (lf 126455515504774) (lf 126455515504774)) (node (lf 103367511432038939215151174) (lf 909835981346619440) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3260687) (lf 8043618180232095678508))) (node (node (node (lf 1138699) (lf 102262635036730) (lf 1138699) (lf 1138699)) (node (lf 1531963) (lf 5682263782215928414216) (lf 1531963) (lf 1531963)) (lf 794719) (lf 3424597)) (node (node (lf 10403111059) (lf 1026937271326900308) (lf 10403111059) (lf 10403111059)) (node (lf 48933166964745) (lf 7231790286609372577804) (lf 48933166964745) (lf 48933166964745)) (lf 130307900137643) (lf 1105992)) (node (node (lf 1826975) (lf 1130525561388253192) (lf 1826975) (lf 1826975)) (node (lf 7583899665) (lf 7305793441184017317910) (lf 7583899665) (lf 7583899665)) (lf 2007253) (lf 954857684640038952)) (node (node (lf 129204361732267) (lf 1103473179177041956) (lf 129204361732267) (lf 129204361732267)) (lf 9076798001593970114710) (lf 3522845) (lf 8634058105779951190060))))) (node (node (node (node (node (lf 286725) (lf 1008900882584829996) (lf 286725) (lf 286725)) (node (lf 129205167055019) (lf 1103489671851704356) (lf 129205167055019) (lf 129205167055019)) (lf 53332287348809) (lf 3293473)) (node (node (lf 1155211) (lf 119859250413626) (lf 1155211) (lf 1155211)) (node (lf 12550824091) (lf 7231790284410349322248) (lf 12550824091) (lf 12550824091)) (lf 794657) (lf 3408215)) (node (node (lf 1220629) (lf 128657088397396) (lf 1220629) (lf 1220629)) (node (lf 1663051) (lf 8781316788803793485836) (lf 1663051) (lf 1663051)) (lf 9224444023324234301610) (lf 1035940073541779532)) (node (node (lf 158336117121040) (lf 137998104789004) (lf 158336117121040) (lf 158336117121040)) (node (lf 1728595) (lf 882790193923620890) (lf 1728595) (lf 1728595)) (lf 7986798679) (lf 112155286732840))) (node (node (node (lf 1335431) (lf 589876) (lf 1335431) (lf 1335431)) (node (lf 130303739076749) (lf 1103500667102363686) (lf 130303739076749) (lf 130303739076749)) (lf 1558297154224275530) (lf 3178801)) (node (node (lf 112710479093893) (lf 14227767368) (lf 112710479093893) (lf 112710479093893)) (node (lf 13624729795) (lf 7305604282303086018568) (lf 13624729795) (lf 13624729795)) (lf 15369789603) (lf 3359083)) (node (node (lf 14429642899) (lf 1053962167626055770) (lf 14429642899) (lf 14429642899)) (node (lf 8634058123378647646346) (lf 8191093036038052151308) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 61030076833871) (lf 16107233392)) (node (node (lf 8338730055520019054755) (lf 1130496974890811412) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14430134419) (lf 7231871364596804927524) (lf 14430134419) (lf 14430134419)) (lf 991345) (lf 1026937269984591912))) (node (node (node (lf 9463472261) (lf 15301640244) (lf 9463472261) (lf 9463472261)) (node (lf 16040452263) (lf 138002265882672) (lf 16040452263) (lf 16040452263)) (lf 15101305045) (lf 3391803)) (node (node (lf 1302663) (lf 15704342600) (lf 1302663) (lf 1302663)) (node (lf 125907840311429) (lf 7231871349203642138632) (lf 125907840311429) (lf 125907840311429)) (lf 1892455) (lf 3449251)) (node (node (lf 102814874558611) (lf 15436021862) (lf 102814874558611) (lf 102814874558611)) (node (lf 1062970472097464460) (lf 7305604288900155785236) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 7584210993) (lf 1026906483658752028)) (node (node (lf 30239321546787) (lf 1130512368188047382) (lf 30239321546787) (lf 30239321546787)) (node (lf 119311307415701) (lf 972868784883105830) (lf 119311307415701) (lf 119311307415701)) (lf 3211529) (lf 128650914381864))) (node (node (node (lf 1368199) (lf 117655797940278) (lf 1368199) (lf 1368199)) (node (lf 102266595197074) (lf 1130534361910591562) (lf 102266595197074) (lf 102266595197074)) (lf 122610245099727) (lf 3375437)) (node (node (lf 270353) (lf 13691191372) (lf 270353) (lf 270353)) (node (lf 127008023044291) (lf 7453376393276635529224) (lf 127008023044291) (lf 127008023044291)) (lf 16108011748) (lf 94560953106443)) (node (node (lf 86322065875085) (lf 134699301601288) (lf 86322065875085) (lf 86322065875085)) (node (lf 16040714443) (lf 891794094777827348) (lf 16040714443) (lf 16040714443)) (lf 2023651) (lf 119857237147676)) (node (node (lf 26940786647049) (lf 134701180551200) (lf 26940786647049) (lf 26940786647049)) (node (lf 122610110881943) (lf 8191327255104513048646) (lf 122610110881943) (lf 122610110881943)) (lf 3162391) (lf 94566053642284)))) (node (node (node (node (lf 155659) (lf 126455380754476) (lf 155659) (lf 155659)) (node (lf 8633913991695816810634) (lf 1103500666968145956) (lf 8633913991695816810634) (lf 8633913991695816810634)) (lf 66526963769429) (lf 3227943)) (node (node (lf 1155085) (lf 126456320278586) (lf 1155085) (lf 1155085)) (node (lf 1532079) (lf 8191020976244990836744) (lf 1532079) (lf 1532079)) (lf 15101313244) (lf 3440987)) (node (node (lf 10182981046450943836164) (lf 119861129461846) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 99739700883462732043010058) (lf 7231817308207136849932) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 15906726117) (lf 1008923973335646294)) (node (node (lf 2885984291) (lf 1130496974353940492) (lf 2885984291) (lf 2885984291)) (node (lf 5704933395) (lf 7305793443383040573466) (lf 5704933395) (lf 5704933395)) (lf 16577773782) (lf 426024))) (node (node (node (lf 1335443) (lf 1008922871206674484) (lf 1335443) (lf 1335443)) (node (lf 129753983254668) (lf 134701583302698) (lf 129753983254668) (lf 129753983254668)) (lf 122610379350171) (lf 3309873)) (node (node (lf 7526974222789667537028) (lf 14362001480) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 15235375299) (lf 882780298318970888) (lf 15235375299) (lf 15235375299)) (lf 1876069) (lf 3244399)) (node (node (lf 1237129) (lf 125359358771296) (lf 1237129) (lf 1237129)) (node (lf 5167996941) (lf 7305676342096147333132) (lf 5167996941) (lf 5167996941)) (lf 132507192090855) (lf 774704900767809564)) (node (node (lf 55528894308389) (lf 1103500665894404116) (lf 55528894308389) (lf 55528894308389)) (node (lf 1744981) (lf 882795691481890852) (lf 1744981) (lf 1744981)) (lf 3187075) (lf 14227767336))) (node (node (node (lf 11074117765) (lf 983092) (lf 11074117765) (lf 11074117765)) (node (lf 62125695672337) (lf 138003608223792) (lf 62125695672337) (lf 62125695672337)) (lf 14832803997) (lf 3547567)) (node (node (lf 1695903) (lf 954875279242330188) (lf 1695903) (lf 1695903)) (node (lf 1026932878448541828) (lf 8191102041038283653128) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 13208400238163494748198) (lf 3187075)) (node (node (lf 120409073868947) (lf 1130480481410842632) (lf 120409073868947) (lf 120409073868947)) (node (lf 647243) (lf 882786895388737556) (lf 647243) (lf 647243)) (lf 974931) (lf 85769960472604)) (node (node (lf 56628540153895) (lf 137999044313114) (lf 56628540153895) (lf 56628540153895)) (node (lf 9002984002601856041108) (lf 7969885243834116915238) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3326217) (lf 918828887084269612))) (node (node (node (lf 9740061023700435124228) (lf 123153356161078) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1387137825643986964) (lf 5682227753418909384712) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 1008928926708908190) (lf 3539277)) (node (node (lf 1204243) (lf 117661971955796) (lf 1204243) (lf 1204243)) (node (lf 1035945575395639430) (lf 5534689831825006821388) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 1925227) (lf 126450682626059)) (node (node (lf 120956816408724) (lf 1103490769484300296) (lf 120956816408724) (lf 120956816408724)) (node (lf 5302231113) (lf 7969885233938512265236) (lf 5302231113) (lf 5302231113)) (lf 2056403) (lf 125354795368476)) (node (node (lf 58827831894059) (lf 16844718112) (lf 58827831894059) (lf 58827831894059)) (lf 135804653068487) (lf 3293463) (lf 8412670155297269645356)))) (node (node (node (node (lf 548899) (lf 11543707692) (lf 548899) (lf 548899)) (node (lf 26941055131685) (lf 1103475378334548006) (lf 26941055131685) (lf 26941055131685)) (lf 123709622509781) (lf 3457321)) (node (node (lf 81000833945388945089052676) (lf 981896874993221704) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 4765294659) (lf 675614714117668872) (lf 4765294659) (lf 4765294659)) (lf 6913040483) (lf 3514795)) (node (node (lf 10537312389) (lf 125358687682646) (lf 10537312389) (lf 10537312389)) (node (lf 120410416455883) (lf 747674506507845644) (lf 120410416455883) (lf 120410416455883)) (lf 16175177933) (lf 1080987064931844192)) (node (node (lf 11476967587) (lf 1103500665357533196) (lf 11476967587) (lf 11476967587)) (node (lf 6107586627) (lf 891802890870751264) (lf 6107586627) (lf 6107586627)) (lf 2056411) (lf 123151745351720))) (node (node (node (lf 1089541) (lf 14227767348) (lf 1089541) (lf 1089541)) (node (lf 7449485359) (lf 1130514568553513002) (lf 7449485359) (lf 7449485359)) (lf 9224371956933029675162) (lf 3424565)) (node (node (lf 9961593105863934033926) (lf 1080987063388209224) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 46734412161093) (lf 999873890375434248) (lf 46734412161093) (lf 46734412161093)) (lf 1603336999258325028) (lf 3482023)) (node (node (lf 1777813) (lf 1080987063925211232) (lf 1777813) (lf 1777813)) (node (lf 130305886871749) (lf 8191264172823892541452) (lf 130305886871749) (lf 130305886871749)) (lf 132507192058031) (lf 85769960357916)) (node (node (lf 125905692565637) (lf 137998775877654) (lf 125905692565637) (lf 125905692565637)) (node (lf 1531272257522515988) (lf 7453367401470543560740) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3252619) (lf 1080983764853276712))) (node (node (node (lf 13221798021) (lf 589878) (lf 13221798021) (lf 13221798021)) (node (lf 11216124826914795126800) (lf 1103512763743715396) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 53332690034775) (lf 3227975)) (node (node (lf 1140957193) (lf 123158993305676) (lf 1140957193) (lf 1140957193)) (node (lf 1630279) (lf 882780298319101960) (lf 1630279) (lf 1630279)) (lf 16040911015) (lf 9060024331)) (node (node (lf 8043618171440365453450) (lf 1130485978969063432) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 5302214727) (lf 738671705970737172) (lf 5302214727) (lf 5302214727)) (lf 679987) (lf 1008892084880998428)) (node (node (lf 95668720124038) (lf 137999044444186) (lf 95668720124038) (lf 95668720124038)) (node (lf 52232775720983) (lf 7969885246033140170794) (lf 52232775720983) (lf 52232775720983)) (lf 3162383) (lf 11543150636))) (node (node (node (lf 9740205152083120300038) (lf 15704342582) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 1396180759362289702) (lf 7305541231908302716936) (lf 1396180759362289702) (lf 1396180759362289702)) (lf 6510338137) (lf 3342673)) (node (node (lf 10403094675) (lf 8855446078252865290324) (lf 10403094675) (lf 10403094675)) (node (lf 40136939708425) (lf 6124985642184786214924) (lf 40136939708425) (lf 40136939708425)) (lf 1630363545429098538) (lf 112155286896647)) (node (node (lf 1302683) (lf 1103500665089097736) (lf 1302683) (lf 1302683)) (node (lf 7583932489) (lf 7305649325995941199894) (lf 7583932489) (lf 7583932489)) (lf 1728691) (lf 10469965852)) (node (node (lf 90068884532267569981440010) (lf 134705073340448) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 9076798002144061571222) (lf 3244315) (lf 8265105209906579554348)))) (node (node (node (node (lf 1204357) (lf 112155286896692) (lf 1204357) (lf 1204357)) (node (lf 1351106279510458404) (lf 1103489671985922086) (lf 1351106279510458404) (lf 1351106279510458404)) (lf 123159866687700) (lf 3309867)) (node (node (lf 95118293082253) (lf 1008922871206674504) (lf 95118293082253) (lf 95118293082253)) (node (lf 13356277955) (lf 8191029983444245594120) (lf 13356277955) (lf 13356277955)) (lf 7181459523) (lf 3457381)) (node (node (lf 1237015) (lf 123159932829786) (lf 1237015) (lf 1237015)) (node (lf 129207314768067) (lf 6125057699778824273932) (lf 129207314768067) (lf 129207314768067)) (lf 15906480301) (lf 15033171979)) (node (node (lf 12013854883) (lf 137998641659924) (lf 12013854883) (lf 12013854883)) (node (lf 14295916739) (lf 891820483057057824) (lf 14295916739) (lf 14295916739)) (lf 2007277) (lf 112158239719464))) (node (node (node (lf 4630585349) (lf 14630469684) (lf 4630585349) (lf 4630585349)) (node (lf 11745452199) (lf 138001863180336) (lf 11745452199) (lf 11745452199)) (lf 15101305051) (lf 3359031)) (node (node (lf 1695889) (lf 125352379449416) (lf 1695889) (lf 1695889)) (node (lf 97926681079912863791333380) (lf 7969732104954111623176) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 15906676933) (lf 3473779)) (node (node (lf 50031738724379) (lf 131956697071716) (lf 50031738724379) (lf 50031738724379)) (node (lf 130305886822541) (lf 8191029990041315360788) (lf 130305886822541) (lf 130305886822541)) (lf 1080995317645164718) (lf 8412490002516081475612)) (node (node (lf 125355399856260) (lf 137998776008726) (lf 125355399856260) (lf 125355399856260)) (node (lf 119311307530437) (lf 7453376408669798318116) (lf 119311307530437) (lf 119311307530437)) (lf 3326211) (lf 123153356161064))) (node (node (node (lf 319495) (lf 1053958868151468086) (lf 319495) (lf 319495)) (node (lf 3959857203) (lf 1103503967784779846) (lf 3959857203) (lf 3959857203)) (lf 123710025195735) (lf 3195211)) (node (node (lf 2214731785) (lf 126457528238156) (lf 2214731785) (lf 2214731785)) (node (lf 98531217785703672605851654) (lf 7453367386077380771848) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 131407143297191) (lf 131950455947275)) (node (node (lf 18143888236557) (lf 1130493675550572552) (lf 18143888236557) (lf 18143888236557)) (node (lf 7449731143) (lf 7305658332095684329492) (lf 7449731143) (lf 7449731143)) (lf 2007267) (lf 954848890963263516)) (node (node (lf 1035923583015338118) (lf 1130514567479771162) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 122610110882003) (lf 7453376426261984362564) (lf 122610110882003) (lf 122610110882003)) (lf 3293455) (lf 8633913990591875072044))) (node (node (node (lf 106507) (lf 12482838586) (lf 106507) (lf 106507)) (node (lf 172627285393450) (lf 666607513789169672) (lf 172627285393450) (lf 172627285393450)) (lf 6510338081) (lf 3473749)) (node (node (lf 14161207443) (lf 125358553464916) (lf 14161207443) (lf 14161207443)) (node (lf 5973286981) (lf 7305577262904345001996) (lf 5973286981) (lf 5973286981)) (lf 131407411765419) (lf 954875280248963148)) (node (node (lf 158331889221648) (lf 1130534357481406472) (lf 158331889221648) (lf 158331889221648)) (node (lf 12396644405983100600336) (lf 7969885235038023893014) (lf 12396644405983100600336) (lf 12396644405983100600336)) (lf 2023543) (lf 1008900880973791272)) (node (node (lf 102815948431523) (lf 1130494776941264932) (lf 102815948431523) (lf 102815948431523)) (lf 1777753) (lf 3178785) (lf 981879284820557868))))) (node (node (node (node (node (lf 548869) (lf 123156845821996) (lf 548869) (lf 548869)) (node (lf 129205167022243) (lf 1130511269615927332) (lf 129205167022243) (lf 129205167022243)) (lf 66526963769431) (lf 3195173)) (node (node (lf 1269899) (lf 123157785346106) (lf 1269899) (lf 1269899)) (node (lf 12550758555) (lf 7305577260705321746440) (lf 12550758555) (lf 12550758555)) (lf 123710025212121) (lf 3342681)) (node (node (lf 46731190509573) (lf 131955623329876) (lf 46731190509573) (lf 46731190509573)) (node (lf 58829979623499) (lf 7305586270103599759372) (lf 58829979623499) (lf 58829979623499)) (lf 9224435015574619766954) (lf 1080976069815566412)) (node (node (lf 1297089471455658000) (lf 1103472078054785036) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 5839167571) (lf 891797393312579610) (lf 5839167571) (lf 5839167571)) (lf 7986798647) (lf 116553870114856))) (node (node (node (lf 1597575) (lf 954875276826345524) (lf 1597575) (lf 1597575)) (node (lf 129753983303844) (lf 1103503965637296166) (lf 129753983303844) (lf 129753983303844)) (lf 1558297154224275482) (lf 3211569)) (node (node (lf 112711552835717) (lf 1008923970718318664) (lf 112711552835717) (lf 112711552835717)) (node (lf 14161600707) (lf 738665108095631368) (lf 14161600707) (lf 14161600707)) (lf 15772475619) (lf 3391851)) (node (node (lf 14429708439) (lf 128657491050586) (lf 14429708439) (lf 14429708439)) (node (lf 8634058124478159274122) (lf 7305658327697637818380) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 61030076833839) (lf 16107044875)) (node (node (lf 1351717) (lf 134700106907668) (lf 1351717) (lf 1351717)) (node (lf 14698569923) (lf 7305658340891777351716) (lf 14698569923) (lf 14698569923)) (lf 991329) (lf 1035944469373550632))) (node (node (node (lf 11074084997) (lf 15435874356) (lf 11074084997) (lf 11074084997)) (node (lf 1958063) (lf 134704670638128) (lf 1958063) (lf 1958063)) (lf 15101305037) (lf 3440955)) (node (node (lf 1433735) (lf 16107044936) (lf 1433735) (lf 1433735)) (node (lf 125908377182341) (lf 7305658325498614562824) (lf 125908377182341) (lf 125908377182341)) (lf 56631493189671) (lf 3473785)) (node (node (lf 120407060603027) (lf 131957099724906) (lf 120407060603027) (lf 120407060603027)) (node (lf 8707854107422429315212) (lf 7969687075554907602964) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 16175194349) (lf 85769960456220)) (node (node (lf 56627600613411) (lf 1130514567211335702) (lf 56627600613411) (lf 56627600613411)) (node (lf 121510330671253) (lf 7305793449980110340134) (lf 121510330671253) (lf 121510330671253)) (lf 3227913) (lf 15704342568))) (node (node (node (lf 1630343) (lf 14362001462) (lf 1630343) (lf 1630343)) (node (lf 169328347856932) (lf 1130534363252768862) (lf 169328347856932) (lf 169328347856932)) (lf 1008928926708973774) (lf 3440973)) (node (node (lf 401425) (lf 8265105231896812109908) (lf 401425) (lf 401425)) (node (lf 127008023109831) (lf 7969885227341442498568) (lf 127008023109831) (lf 127008023109831)) (lf 1884388) (lf 112159246352424)) (node (node (lf 121506572230805) (lf 137997836484616) (lf 121506572230805) (lf 121506572230805)) (node (lf 14966972615) (lf 7305793440084505690132) (lf 14966972615) (lf 14966972615)) (lf 2023635) (lf 8486511165991677591580)) (node (node (lf 1333088032240467976) (lf 137999715434528) (lf 1333088032240467976) (lf 1333088032240467976)) (lf 135804250415303) (lf 3211543) (lf 11543314476)))) (node (node (node (node (lf 548875) (lf 1053936878858616876) (lf 548875) (lf 548875)) (node (lf 8633913990596238000266) (lf 1103503965503078436) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 66526426865737) (lf 3260711)) (node (node (lf 42333143965709) (lf 128655343566906) (lf 42333143965709) (lf 42333143965709)) (node (lf 1532063) (lf 675614713043927048) (lf 1532063) (lf 1532063)) (lf 15101313240) (lf 3490139)) (node (node (lf 10182981059645083369476) (lf 1008923972329013334) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 99740291179273090748661770) (lf 7305604284502109274124) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 15906726093) (lf 1080981567373705302)) (node (node (lf 2886000675) (lf 137998104920076) (lf 2886000675) (lf 2886000675)) (node (lf 6107619411) (lf 7969885237237047148570) (lf 6107619411) (lf 6107619411)) (lf 8121147481) (lf 442408))) (node (node (node (lf 1597587) (lf 1026937269984591924) (lf 1597587) (lf 1597587)) (node (lf 1433647) (lf 138000118186026) (lf 1433647) (lf 1433647)) (lf 122610245066907) (lf 3326257)) (node (node (lf 7527046280383705464964) (lf 1053962166686400584) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8338874188302428700867) (lf 891787497707929608) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 195719848542276) (lf 3285391)) (node (node (lf 1777815) (lf 1035951067651424352) (lf 1777815) (lf 1777815)) (node (lf 5167947789) (lf 891789696731316236) (lf 5167947789) (lf 5167947789)) (lf 132507192090831) (lf 85765396955164)) (node (node (lf 55528894341157) (lf 1130525562193559572) (lf 55528894341157) (lf 55528894341157)) (node (lf 48933972369477) (lf 891802890870849572) (lf 48933972369477) (lf 48933972369477)) (lf 3195139) (lf 117655797940264))) (node (node (node (lf 13221601413) (lf 1026922976333217846) (lf 13221601413) (lf 13221601413)) (node (lf 62125695639569) (lf 138004682096688) (lf 62125695639569) (lf 62125695639569)) (lf 14832738461) (lf 3457347)) (node (node (lf 1695919) (lf 116561923440716) (lf 1695919) (lf 1695919)) (node (lf 1026937276495052932) (lf 765686706665242632) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 15504007367) (lf 3219847)) (node (node (lf 6862900449933387776138) (lf 1103463281693196296) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 647239) (lf 891794094777696276) (lf 647239) (lf 647239)) (lf 974899) (lf 10469425180)) (node (node (lf 88858040197222780681601030) (lf 1130493676758532122) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 9003002017000365523092) (lf 8191246172719034187814) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3178765) (lf 954857684640104492))) (node (node (node (lf 9740205138888510980100) (lf 15033172022) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 169328347742228) (lf 630578716770140168) (lf 169328347742228) (lf 169328347742228)) (lf 1008928926440472734) (lf 3178833)) (node (node (lf 1543675923) (lf 981901275053113428) (lf 1543675923) (lf 1543675923)) (node (lf 1035945575865442438) (lf 5682263784414951669772) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 61030076801067) (lf 8053391371)) (node (node (lf 120956816408716) (lf 1130512367248523272) (lf 120956816408716) (lf 120956816408716)) (node (lf 6510207049) (lf 8191246162823429537812) (lf 6510207049) (lf 6510207049)) (lf 2056371) (lf 126454307012636)) (node (node (lf 58827831861283) (lf 134703328296992) (lf 58827831861283) (lf 58827831861283)) (lf 122609976533143) (lf 3326231) (lf 954857687056285740)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8053506100) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26941055131661) (lf 1130496976098770982) (lf 26941055131661) (lf 26941055131661)) (lf 14564384981) (lf 3162411)) (node (node (lf 81000834017446539126980612) (lf 112158239719496) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 5033730115) (lf 7231799291609604079624) (lf 5033730115) (lf 5033730115)) (lf 7181475939) (lf 3375461)) (node (node (lf 14295474325) (lf 1053959968602800214) (lf 14295474325) (lf 14295474325)) (node (lf 129206509478091) (lf 882782497342226444) (lf 129206509478091) (lf 129206509478091)) (lf 16175177901) (lf 123154362990688)) (node (node (lf 12013838499) (lf 1130525561656688652) (lf 12013838499) (lf 12013838499)) (node (lf 6107586579) (lf 891803990382395424) (lf 6107586579) (lf 6107586579)) (lf 2056379) (lf 8053653544))) (node (node (node (lf 872488965) (lf 117655797940276) (lf 872488965) (lf 872488965)) (node (lf 3154468903) (lf 1130525563669954602) (lf 3154468903) (lf 3154468903)) (lf 9224371956933029609626) (lf 3473717)) (node (node (lf 1187975) (lf 123153356161096) (lf 1187975) (lf 1187975)) (node (lf 55530505183301) (lf 1071931485487104008) (lf 55530505183301) (lf 55530505183301)) (lf 195719848296484) (lf 3359091)) (node (node (lf 1777801) (lf 131956428636256) (lf 1777801) (lf 1777801)) (node (lf 112713566560397) (lf 8191327223218675843084) (lf 112713566560397) (lf 112713566560397)) (lf 131407411994831) (lf 10469310492)) (node (node (lf 94569074278532) (lf 1130493676490096662) (lf 94569074278532) (lf 94569074278532)) (node (lf 1531270608053633044) (lf 7969876235535350530084) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3260675) (lf 119854821228584))) (node (node (node (lf 1105927) (lf 13690830902) (lf 1105927) (lf 1105927)) (node (lf 11216124826914795094032) (lf 1103492972668338246) (lf 11216124826914795094032) (lf 11216124826914795094032)) (lf 53332690034767) (lf 3260743)) (node (node (lf 2214731789) (lf 8634103159368411021388) (lf 2214731789) (lf 2214731789)) (node (lf 47834058006599) (lf 891787497708060680) (lf 47834058006599) (lf 47834058006599)) (lf 16577781959) (lf 112159246352395)) (node (node (lf 8043618172539877081226) (lf 1130488177992351752) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 6375989323) (lf 7231862348601457147924) (lf 6375989323) (lf 6375989323)) (lf 1666396739890462770) (lf 85769960620060)) (node (node (lf 1035923583015338118) (lf 1130511268944838682) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 48934106488855) (lf 891820483057057840) (lf 48934106488855) (lf 48934106488855)) (lf 3211535) (lf 94566053494828))) (node (node (node (lf 9731907717) (lf 16107044918) (lf 9731907717) (lf 9731907717)) (node (lf 1396180759362289686) (lf 8190984947447971807240) (lf 1396180759362289686) (lf 1396180759362289686)) (lf 6510338137) (lf 3375445)) (node (node (lf 12013707411) (lf 1008922872817385556) (lf 12013707411) (lf 12013707411)) (node (lf 5973286983) (lf 6272559594774731063308) (lf 5973286983) (lf 5973286983)) (lf 1630361895557480490) (lf 112159246352456)) (node (node (lf 14966579355) (lf 1130522262853320712) (lf 14966579355) (lf 14966579355)) (node (lf 7584096329) (lf 7305658333195195957270) (lf 7584096329) (lf 7584096329)) (lf 9224480056518695862450) (lf 94561490010152)) (node (node (lf 96218878664867) (lf 138003608223776) (lf 96218878664867) (lf 96218878664867)) (lf 9076770979996205891734) (lf 3277083) (lf 963864886311043116)))) (node (node (node (node (lf 1335429) (lf 116553870278708) (lf 1335429) (lf 1335429)) (node (lf 1351104630041640972) (lf 1103490771497566246) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 1794139) (lf 3326251)) (node (node (lf 112710479126669) (lf 1026937269984591944) (lf 112710479126669) (lf 112710479126669)) (node (lf 13624713411) (lf 693629111553441800) (lf 13624713411) (lf 13624713411)) (lf 15504023779) (lf 3506533)) (node (node (lf 1252030384766599174) (lf 125358956118106) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 8043708269824413548682) (lf 7231862344203410636812) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 1957999) (lf 15301640203)) (node (node (lf 15235080355) (lf 1103472078591655956) (lf 15235080355) (lf 15235080355)) (node (lf 14295916691) (lf 909835981346619424) (lf 14295916691) (lf 14295916691)) (lf 2007261) (lf 13690830888))) (node (node (node (lf 1409392645) (lf 123153356161076) (lf 1409392645) (lf 1409392645)) (node (lf 1433771) (lf 134703462531120) (lf 1433771) (lf 1433771)) (lf 14832853205) (lf 3408183)) (node (node (lf 1302667) (lf 15301640264) (lf 1302667) (lf 1302667)) (node (lf 125907840311491) (lf 8191093033839028895752) (lf 125907840311491) (lf 125907840311491)) (lf 15906676901) (lf 3252619)) (node (node (lf 10404224881745549475850) (lf 15301804132) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 1062970472097464516) (lf 6051225691885624573972) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 1076488969238724782) (lf 774704905868115996)) (node (node (lf 1026915284114751620) (lf 1103489670912180246) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 119311307530389) (lf 7969885242734605287460) (lf 119311307530389) (lf 119311307530389)) (lf 3350935) (lf 15033172008))) (node (node (node (lf 581639) (lf 116556286296118) (lf 581639) (lf 581639)) (node (lf 3959873587) (lf 1130525565549002822) (lf 3959873587) (lf 3959873587)) (lf 123710025195727) (lf 3244363)) (node (node (lf 3288473609) (lf 1053954471044661324) (lf 3288473609) (lf 3288473609)) (node (lf 98531217821735768226848774) (lf 7969876220142187741192) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 9076870067985174806694) (lf 9060679691)) (node (node (lf 15944730714125) (lf 1103473177297993736) (lf 15944730714125) (lf 15944730714125)) (node (lf 7449862223) (lf 7231889370199221420052) (lf 7449862223) (lf 7449862223)) (lf 2007251) (lf 116558702215196)) (node (node (lf 26940786663461) (lf 1130522264061280282) (lf 26940786663461) (lf 26940786663461)) (node (lf 119311441748167) (lf 7969885260326791331908) (lf 119311441748167) (lf 119311441748167)) (lf 3326223) (lf 102266124582956))) (node (node (node (lf 221195) (lf 112162668904506) (lf 221195) (lf 221195)) (node (lf 172627285393434) (lf 6051198663690790535176) (lf 172627285393434) (lf 172627285393434)) (lf 794713) (lf 3490133)) (node (node (lf 12013756563) (lf 8634112170965712289876) (lf 12013756563) (lf 12013756563)) (node (lf 4899512329) (lf 7453151215494289850380) (lf 4899512329) (lf 4899512329)) (lf 129207851638955) (lf 963882479503720524)) (node (node (lf 1297089471455658000) (lf 1103463281961631756) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 12396716463577138528272) (lf 8191246163922941165590) (lf 12396716463577138528272) (lf 12396716463577138528272)) (lf 8121147495) (lf 94566053412904)) (node (node (lf 129204227498147) (lf 1130496975964553252) (lf 129204227498147) (lf 129204227498147)) (lf 53332287348821) (lf 3211553) (lf 119858310889516))))))
set_option maxRecDepth 524288 in
private def p22559 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x29840c4859904861fe411380810472325c02d800b0ff627545268a4501e60d7c21184f1062232140a047fb83ca08542d8813112e516c611c80810b2a164c1ac84f10ff607cc30c85b10bae02d407189cd084627da005ca03139e279c5088a0b01e6038c0054c99848631ea64bc59904861fe411385970522323e0168a61006216542c980cd02f605e419389bd136e26cc4e389c9042a13c421187fa98cf319c4dd46f18de21bca63ec59703d61e4a378c02d14c200c400f8599048602143fc82270b2e16542c98c5b052202bc05580cd02f605e41948159064e31f44de89bb136a27244db89b3138e08d404080e306be108c10a86f118d931f602d8c6718fa08e40408a45141627cc531821501c60d7c6364c7d8b2613c43e34c6793d628bc4e98a37146a038c11a807f01e6002e1af842300151fe62cb859318cd1bce2cc85970b261bcc64780850ff2284c121822718cf066c1084a2b82b205f2509c7f91426323c62d8a2b18ce07844be8061008a01e2633cc67149d16e62dc85eb023d319e3fc8a2b191e021437982130b32165c2c98227047e08440168a6113c601fc63389b101c627e2633c597047e164c64780850422009462d834b18c603440bd8a66936308cc02e8c6c8ff3323c3798213044628e4527808104621fe40bd817902ea299c4e589e313f2318c02d80e3016a31545158c6d01c6078c4be89b118f91fe62cb87f91897090c14847f9991e1bcc5278223147228ac02e87f9046202041098c668ff3312c0ac87f913c6293c62a8a2b03c625f44d8c13113f2056c4d84c95807201b2625c9f918f6090c5158c9512fa01740678c8f0de6293c0718223147208c40408595025a05f44e585fd189616b42ea85e5016a048463183d308e2299a64acc8f0de6088c51c8c7b048628ac527823101021fca649c6090b5a18941284c918d9a1822647cc8b0de517ce36785f2991b17fc0be4c8b8b32165c2c98229045a022411f8c86991308b4643c1950421194e36686528cc30d3c02f80b50baa17642d685b50cde19541be845505b517de36785d6801705042f985f70b6216e42eb8661016a002c1864c858bee1abc3304c838b5a17f40bf4c7d81e6016c63e4c8182fa02d4628cc690bf91fe62cb859502a7021c0a946f3949e31dc51c86f3042a284c10b8999009a02143fc89f918a225f4640815918b602aa640c05901c608c40408c7b02f605e40ba8a671396278c6318c7f81e602d463ec5d50bae17642d685b10b6a17f42f985e902fe050422a812098f7165c1484c51809a02142cd80e9036e02ac016813102da29860ba8c488ff31bcc63b8a390102166c05d80c1019608bc1218a2b149e085410b8a1313320134055815913f21fcc4be81b7026200b4624816c8fe7078c071805d02fa17f430086030b5a16d42dc85d50b8e18ac05a807506e2095a3edc11f00da179436685c28bc31b3c2f046f38de6165c148878118a2090c5158a4f03be06e450946f38ff2165437986f118ee28e42c9856d0ac602e40bd817902ea299c4e589e301e61f6c5328c1d14c20fec1ec87f298f31b4c35b47f98b2a164c2b6856302f605e40ba8a671396278c2118a65183a29841fd83d90ff131de2cb859318e702246394c4b81da03cc6254c0f8116303a353c6d10d4d31d630880b50b761772637c5970b2a31ba639c23f041906e60dc801f038131c60c781ce98a3317c6284c6f81f6055a636c25118d702d43128c698d9a1752633c5950b26039c12886250b5a175405a834d069e31823edc9e313f2319c631807f0b2e16542c984230ff61f6c0f681410be616c42eb80e50169319e0ac815b02ba26c44cc8c65809602aa631c5950b260d6c1ab8c6194c230745324c5f8b2e317606280c70521314662d8c5d048628ac527878103c631444be4c5d98b631444be8781149e078c0f28a2b18a6284a628cc5100f1316e2cb8c598172315e05d829098ab01941218c5383260752628c5990ad6156c02380490985313e033829d188931360108031036d312e4f18c498b2e1654623c08702ad31162b6856305d60bb41b383f4987330e432146c9833a067c2bb45c18b821b22621c6c318831b443194c3f982600ca31ec6d30c7930f608b816c987715ec1cc8417089a045c1e54c398da618c235dc1cd04e91a3e35d85568cf71b1433d40ff81fe15da324c68f0d2a192261bc6770d131b4c34446838da61a0a31ac6c50c6930d6227809f02dd30ce2b5855d17e530c611f8208985f08f41054c2d88961464161833e9857143c220831b067d30a62008c27870e0eca612c01d005e0b2a611c197032a0a2a610c28b183f02240ca823f04150fe615283f8983b022c1b082a5064d306e1298c198c121b34312428b8b2e0a2a60bc0b9017a11b226bc6af0bd5133e17584cf09ae15da60ac0c3019200ca609c197033215da608c06706c20ba2607c363064d30361b580d09817111c1a24c098aca15c41fa4c07869a0e02602c4470691300e2cb8892980314742d14bff8b26165c4474bfd80c201e25fdc6530d9a19ba1fcc08b06c20c7a1f9c3f90ace0fca5fcc59b092111ae4b9842312f5119e23580cd08cd2fde28e8bf58ada157c5f9c44f0b451a66368869897e315b42af851d17df111c2d14bed860e10aa5f5c10102a12fa61ce839f006507760cd823d03b92f9e22a838f0849) (ReplayFast.packedGroup 6 0x29344cb89af046609441098776996f165422a87b883a705d40e789d5039e037402c807f196e17942f586cd0d5e170c2ed860f03a6334602c81e1007601b23fdc7fb00e9264e09a8490839f03740f18233039d074e06680cb0b26280c0c78237016a074c4c984c50a7e293a667c5fd02f9282e23e83828fb7033406585930ef51cee50589ea839f016439d86910c22073c00880050fb51cee02c85cb0bda1cea631c35f18c5333623e8c51816a31440c24ccb8b2a164c1ab835b138e30744e24c8786a202d22facc970be917de00b80b50bee16ba30ec6910c39280e2c98597140628bc0448c8699930c9c52246518d7e1942663c1bd198b0654114465b8c96196a621cc4318c9196632c80b4998701341118cc1832a06da65fc5d7016932f60448bfe9977263c0be4cb98b6a174a65bc0f3023d32d62d388b899670e3c22a842683e302040f846338da218ca656cc4901ea05c25ffc5930b2e2ffa322c6d10c8916fe2df867497ff066c11e82108c2b1ad430a4943930a25222e0c5c10cfd19065ff85930c8221d2345c0091435190e368868a8c83097c65685931292160c424827f0c86191c36986c50c6219041338275035a073449d89430b4a13844a34cb18bba02d2656c5930f8d19e63688678995309741344c9584ba09fa640c5a5128d319612e8266933b021c2c98597133926c60ba8290933b083c106802d019631224c2c5a71265260e4e984f113b911ae23589568feb08c41198a168fbf0dac23646e58b2e05e4148460981d21822277c0f514c107062778009048e166c2c98c7b019a05d429f86e502da04543c081310012091c2c98c7b019a14fc0e081e509aa25820e0c2470b2631ec066853b0a7e1f7c4fe84e103811f7e123859318f603343bdc4d50a7d1b963a080cd017202fc37287770ef61f7c0ae84d513d11f7e26a89d08ef713544c54777817202fc63246e58b3616542cc85930ab602ac0588021009e0c9c19f455b8ab61b944c0815b13051b960b0815d1335156e4ce89cd02be2612277c59b0ab615b427782470fea04dc09883cb18f602e40ba816d0c121d0437280d901c62612372c7df18ee1b943bd89b10eee04244d247df8b2a165c0ef87df0ffe1f5460dc13d10191fd627782470b2e0a44123859b0ac6164c2b680cd02f205ec29f878103c625644aa897b09a625bc1fd848d07b211f43fa49b1848e08cc02e859313620d2c29f853b098a150460d89fe901b0974656461983e602d42fb86188c2f1b3430b44ef8de6164c2cb87810fbe20440ef87d9039a097c40688150faa099c31d86310c9a1b4c350864304fa169427784b1102613844054a338b2a164c51a8c1d146531f62c989b118fa1f1a515c089047e165c2c9820d042626c24f9c6bf0c19268e0ef81e312b9263e30085b58d7e171a2d6c5950b2625cc60e896e80f701740f18c9480131bcc11a800b06a616b403d800902f2263c4e889e9025a04ac4b089a300b2056c6404009801601ec2d6800880f7165c2c9807b00fe02044e88a1702ea27ca2d6c0e313d10026004800b1372016c3798353046a02d42ea85d90b5a16d42fe85e91456285c4f48ca900b616542c9812107a60614239846714520f6422a8a21124e30742788a229457165c2c98089047e08341088c8b003e00940ca89fd03ca258407480788013002c4dc805b0de60d4c11a85970b26002450b8089047e08341088213005a27a453080e313a201fc4c6c54518fd002600589b900b61bcc1a98235010207a44f480e3016a17542d685fd18b62634004898b0426085404289fd009a28ac0554ca981da03cc6544caf81ce02d2656c267187209fa655c6d30c8532a653089d0994f033414846338c66099a652ca23099229622e8c6cf0ba131e62ab8c790d2d182e040805d031e27fc0f9860b19471b3c30c4c6980ba27fa32cc5d50d9a173a304c085008a02aa2dfc0b50b7e177a2ddc6090c2216b42dd85c30cb231a2650c5d90169327e073823518ce28cc4b1835d193b02d42ea85d90b5a16d42e1865518d331a40384c9b816a0b742ec8c8f8d7e19524a0c05d00be2882445c081046a165c2c983530a8a250444581eb18ff31ac1294c6f8b5a175405a4c5386c611c2505c189042127fe0c781d093e7312411f802d0421264e2ca859306b20d745228c1d1481263e0438c6e931b020410b80d90011075602d85b880171bcc00581d48e7701b4001811e8b6331fc05a41d5991631dc12180650b36165c2ca85930522075405f80cd02f605d40188189032605bc1938c530b6227b44ea898f140628bc5268a4502ba108c10c873a8b63016c633898d132616c410a82171311264e11a89f31326277453180e302ba0d7c505498d8b3605bc2ca898d13fe274c4f58a35146e086c0ae84230e75314e0bc80bf18ee323c4dd400b84860194629800a8b7316e405a4c978d7e17a2642c5e90d7e17622dcc5b90bb531fe2ee825518db16ec3164c69800e0b72004c2350b2a164c1288c6d0c4a002402d805f0b5a26ec4e28617183a07cc27889c698cf01fc04089d294231b342f24a0b80b631fa4f3c05b007603744e7c06d0ff702d463485c28017002c3fcc2430de301940ea400b8b32090c04287f9044e1bcc2cd85950b26007c016803114c21bc464c80b9019a05ec05780ab064e05b41948159001605e4633400b805a)) (q (ReplayFast.packedGroup 6 0x18b42cc854900fe016405a80090b2e175c367865d06220b7c51743118b26165460e8a4500d201fc278831112460dd445749978b2a22ca316c62d1425264605a89890bad263e034859505f222ca4c6c23718e12626367865c8647022c191488b80b202d42ea86cd0b8601c400281d2831301640c4406981c201a23f9c5990a92288452081e30a8a1f223bbc0b5190a04820c4c06f000e0b6a034c59503120024034846d08e2166c32ac419092117662ca85930a47022c1934069831216641b3836b0de601a452085490016151451081e30f9101a60c4836b001606241b585990a921bcc034823906c60d9c1a5807f00b215ac2b184df0bb2148c05a45d980b229145118ca503c6222a291c5d90d7e19542ea86cd0cde0be402c859505321fcc16d84c907a6286c23385450eed01a60c4836b001606241b582f90de60d8c1b3834b019e030c09d85930b2e01a410682130c5a01fc02c8523148a288c0f1898c80d301640348a2f142e078c2648c9e911b0bfc1be477b931e0612306c5930c191dde23983828a87084c128452380fe016405a85d90d7e1954004859505321ddc50d8523019e11c41e985428a4702242ea86cd0b8601642c985970422065429189fc8eef016405a85d90d7e195426487f28c1b09143bd45dd869e0d3452c454385f20b6a0c4c5950b261b440c485dd183a297c2a180e114ce00242cb860d04720d7403f8059031e13243bb81d28a8706242a18a368eef078c52645dd8da206245338a630012165c2a18a3709e21774306cc4b145117760c48593149a078c3e345438012165c16fc23f0521062607086d118c601fc2ee89970de608e402c80b50bb21afc32a85d50d9a19bc2a185930b2a30742cd8597111e062404580590b2a164c17c82df0a42183216fc2f9011601642ca859305bd150e03f8239027a016405a85d50d9a17f42c98595183a1ddc02c80b50baa1b3433785d90d7e195404585950b260be42a1860d87060dfc22a832905b60a4c19242df93060b7c14984550c1a0c920c4c9f1091a06223bbc77708fa27c23bbc18313e1183e3bb83268bbb00242cb8c4b0c1e08fc30786d10de6265c07085dd0c5b08d411d8a1a8bbb16542c9808b0b2e084401883250652065410682130ac630742b584df18c601fc02c80b50baa1b342e7898b0bba0cdc446460f8f661b4451c8a170476183c4cb808b0b2a164c067862c911b166c2cc85930b2e0d242a480a9131204f4447888d0a4222424c4c5931311262e01b809693131dcc3b885210edd17764c5899113120be426481e10bb9265e368842318c601fc07087b3132e28d41218a23148a26660f18c7c932f318c03f80e100b208bc05a85d50d9a18940608a6517fe288c522854503c6095a3f9c34d00b20a643f9498380b21fce17c82dc8c5b0c8c1938329052618b23edc66f06fd1ece0048c7a8eef009c068473b842a0702368c0090b2e1ae612382908cc3165c044859304820844018859506ca0c9a316c07f01c20be433045df8bbe02d2308c5950b263182307ca33084628da306c32906f917ae02c81208bd319044c189e28bcb16d433945dd80b23272291c03b03ca01b2004c009019a032c2c985230a76002a291c5990a4615222e3c5c70d7e18a412b45238fb600260bc800888f3319c4e9818f03a5062623e8886801300240ba89b302f6272405f80cd0b2a164c2cb80cb031226ec1088031064e271c21189b9032a26dc0f0859b136a123423e87b283a731d40e84189801205ec4e48ccb137206240ba89b300fe033406580590b2608dc23c89cb0a7e131429181d10c221a442ee81d28a47078c4de4479801226e411b817b1392332c0ba89b30b2a164c23c89c7084613c4493447982ea26cc03f80cd017e01642ca8593183a0c9c4e28293053e13244e082f505ba195435f85d903a702d406e89b48313032c05f85930b2e06240c78211137501d660c8256801300240bd89f700ea074c23c823313d911e60ba89cd00fe033406580bf00b2164c2cb89ed01be11e44fc853f0a7613142a082570c521afc30681d113fe1cea23cc9ed06be28ac63e89ea83a7078c4f641c58da21ae42ab407593d200260bd8075019a032c2c98a1b001214fc514811d0b36158c2b684d3091a28841fd847d07b20be4453407582f603740ba80cd017e01642ca859303a6265c03a86010c061afc35785b30b8e17a430685db0c5611e403681e3039207144ea8a4d00fe03cc05a801706ae0a4c664447981ba01640008003024211e40f181c9190e293223cc3d3019a032c062805908f2280c526823713fe0f6426282ef148111e601b8005000200d406e80590466148c0ac87f280eb05ec06e8059030a05f40ac80750bca17ac36686af0b8618942ed860f0c5a01b401a8001000a00dc23c8523819a02e406580bf0b2608cc1288257016a074410985410a4602ac29d89988c5b05ec0f1847988fa293203ac0dd02fa06140bd817500ea078c4ea8a4d02b611e44d48135149101d606e817d030a05ec0ba8059133601fc0798777024218a43168cb70d7e1a4452685c70bba08cc03a836f0169266e4f08479196e277c09080ef026a266a4cbc59701ba05d406580bf00b2164c0f08cd10b86171c36686bf0bca1804314818502fa1ddc4ea823304a2084c10a820d13a51dde0ac817b01e6056c0ae8121196e) (q (ReplayFast.packedGroup 6 0x12c2630c4450b45312e22283c8988b0e8421a4c3181ea053a617c39b0791306628585a298230a941754c0d895e199632686a885a7199419842c9859200841694c05809e0cdc14f82ca97ff18ec1334beb88ba1222533c6690661299621f839b0795298e33c8699095e15441d94a5f87360f3a52cc2c3079d293e1cc83cc949b0e641e54a498586130a522c3fd091128e62508500946f110418d8432946b110c51946658d261992519c149086928be346867b076928ae25284a3006528a620d84889447045c1e54a218bf2285e0848162942708042814a0b826a05b2501c25d050127fe24b84f693fb0e2421549f9847e0a1c4d849f7803a06da4f8c441087127ae14e82e893d3013c05649e18646148c14f8c0493bf01440de431185ba0c4403849d78af206f24eac4a70a0125ce2248170901b10f42238151003a02b230dc0450159126e23283a1086507d60248bfc821f078c30d8237031e0164040803900f603bc2e185c50b56324430b85e112e631a40fa858704e2126c406827f021e191c1c5868e939b130416649cb874210f422e8432934b14344d249c9829e054c0808432895312ac25449c786a20d3c5f149c5889a168a154c2a9054e15da4e0c389084926f6031817901a117362e68675070526ee28785069373178464649b7851e03424dac17b135126ce29780d0935f14542d1455782fe02542e885fe8a7b0dac29e429b8536155a4d4c2471819269625085068ba7178c2e9499b8a16141a4ccc25d04f913962a084e4931f0cbc04a498d806e01b24c5c031037916de26b85b693070a741f082e88fb731bc3ed453d848e14f22fac1210bea05024bec44b0b4525ee05c829092ef0da4446c29d05d51b4e2de8630833306dc0cc85068d9f130416746cd853a0b3a362c5cb18da094235fc2a3054215da112c2250b451af619e85a28a87150c05546b58c7a18c230dc0df046200ec10a818d03e61ad430d46b787120ad41d946b58b6a01b2034c07d00d1074e02e81d2899f019c26745bb80be16ea359c0e111191ac61a88a0a8d5f019c62246ab869e260a34dc07d1315182e11b860a88d70024235469580a206da038c05900e101b602c806c80e70164039406f80b201ba04bc07d012d07ce04081f2828301fc0a042dd80be0b72187c083061d0b6e02f82da85c3017c17041d180ba0742090c05b0241048e02d8122861b020c186409580fa02520fac08103e91a3e362868e8c9b1b1434d45b38d7e16ca2f1c6bf0bc516ae36685aa8c77193431d46238c9a188a2fdc64d0bf519fe34a867e8cd71a5433545f98d2a17e214dc6b505351a9635a86aa8d471ad435146698d6a19a234ec6b50d3916f636985bc8d271b4c352464b8c961aca348c64b0d251a1e32586868ceb192c33a464f8d221ac2301c6af0c0516be36785ae8c0f1b3c30345578d7a155a2dec6b70aad0a6e327829a802f16f400b45b78b6e005a2d9c5b3002d16be2d780168b5716ac00b468b81ba0164345497380ba26324b7c089185d25ae0448c30863f022c18f40b3810a02ca057c085015d0c860458320864b022c19245038b26140a0ecc06503b1075e03281d683b701940ed421181120842104c0890411082e044820a841f022410743cb8af60f2a21ac5950869141e2c98506886f165421b44398b2a10e2219c59508650bae03382ea8253018c09440ad810a02b2055c085015502c604280b0898715e426143d18af60f421e6c57b07990f262bd83c8879f15ec1e745058b261412284c5930a1114062c9850092cf021c5f54151810e05420a7c087029d055604381548877165421d42ed80ce0bb2177c06705dd0ba603382e88b5b00242d64963854a30420eec06503b92586004897c92bb00244bd4959801225da4abc00912e52556004896e92a300244b5494d8012259a491c00912c522be00489608fe700244ae47b5801225623d9c00912a91bb600489508da300244a646b98012255a345ccbb00d904fe03f80f102b604fa254c4a90065198e28785a28cbb18dc310c6b50c4101ee06f807a8cb314642d146538a3a089a308c04501d22ff2178c06705e1183632586628be3173c2eac6cd0be10c9e0718083064e120464185d4823f03bc08f45e9890206122edc05b00ba26e22ebc2410a7d01e6030804700f111e61b384de841b02242cc85930b2e322410640b58bb602d2193c34d195d0b7e2d2892882af009400f807880d3196404b400985be0384004860d0015002616f808b001216542c9859700d2055c0178327019e1eca034c2df0b26165460e806900b215ac2b189d113b627540f182330ca61bcc26f835d099211e43768a2a85bf0b7c0048c9885bf0384004859705be08bc14842df85be1ecc11f85d70102020c51a45d780d219042eb87b3047e091c30886f300b202d42ea86cd0b8617a427889991445175e03489d513ba27441a681e300d2277404180090b2e28ac35c85d68c1b0d9430646538b26165460e8069001201641b286610bb200bc14f8c4913ae27544ed89d118ce00f417a80df03c601c42e186cd0baa0d3c05a4611948a28bc2788a4e8bd316542cb80870012055c07a8a2f134a01ec50b45d780d217a2188c6530b8501a6070806905bf0d3c1a9834d0da21842034c0690b2a166436885490016284c16f85450f6a078c34542df931e1b440058a130fe6) (ReplayFast.packedGroup 6 0x19c5ae806d03c62d92091c57b00ce05642e98afd02ba2d1421881c902460d122e9c0b700321af405643bd80220de41b985f50dba1724695841d075a0bfc06280b700ce008c00c803901de1c1c5d18be1077a0f042e98b330e4605640ad80ad17220cdc21981508e4700e44dc810c8ba705842e9470780220ddc1b985c91a5610742bd8d4501920314234839b087e0f3c0e481230b450726013801903920b322eac5d5170e057c58c45d582c2056c58745c98dba0c0c2fa8067026a12145d041c98af2168c28c85130e0d048e28a872280230f4c36e82ff0bea0dbc1bc806700ca018c0138019131e04fc00882cf024504fe0318061082e04e2008c13f004e006400882ca827f0f4c17f806700ca018c091cd3b16f62f1c07785eb09ae172403d8bd680230c0c28c857907a63514033806500c612e4695801116ee2f3c5cb8b5d07c60f7407785770bd6179c2f98023004a0994033806504f604fc5c58d2708822a72008c4c1097215e40338063004600940088b3b16e62dfc5ba83e307ba33442bb85c30baa099413d8285027e2dc2008c4ad07a6019c575821316c2019c02b85c30b8a2844303812102460034001801101de31bc5ac81c903612bae0338aeb0b862d866688b5900f62eba575c06700ae00945088121001a03bc0798c6f168a08dc6348b6094b3112c52c4abf863614024c7c6dd05fe0c0c2fa836f06f20f4c0338027003204d45ef8ba1157e0b3c4c782cc957f018c0338b7d00ca2f3401284ad09822efc0f0803b19a2062c2e185c51422181c2f581b1001a03cc10989e7171e08dc6348bd4931f263c161858b09cd1b762fa806700c21b742408aae8dbb35141bb83730bea01840338ae90dba0dbc1bc80c9018a2b9c09a8a87157e0f4c2374abf80c2019c0318a9901de0194563877704662b5a36ec06100ce25b4041807f0dae1b745728aa50a2a10c454e4a778a3a02a41a445f586ee1c8c17982f905ee0dbc1b980c9018a018453b8adf15c217d455f841708d12afe1cd843f026a0f3a188c0c9004e0c422fac06105e6018c17c8a9705ee2b7c20e813507a62ab469d80ef0242179c4c48abf083e17d4551843115ba0a641864abf819203142364a7785f20dcc1bc8d4314ee2baa54ec0c500462fcc0a84a77883a0f4c0138019059e13042bc82cb097a351403180611a922afc54e8135151a010407781210bce17442d180c500c2008c22784410676054453b8a6d012935260138019059e15e416584bd1a8a03240628d4895d7009c00c8d43059e15e416584bd05ee351406480c515d6352623684410b45350e25e82f71a8a350c575857b1a8a0324062846d1a8f10fc2d14d4581920314030859508da25726a1c4bd078215ec2d14a9f94da29f4534815d14f529b65368a6f02be2a7a536c16102b629b26a0c1af096d12f601380190a2a12f416647238b4e1c8a2e9c0950ba60432188c5150a160c8200ac015000a0c4269fc0c9018a11ba69ec46f15d134ee0338d3b16cf0be417f8b669a77019c0308a85950e0bcc5424d39804e006425e82ce9a6f146c2d14aeb80ce018457582f917c92f06033806500c22b1c5d3cba703ca2f0269ac06700ca018417b8303158d1b4e36982669a6733ec2574d3183be078456c4c639a0e318a4c7c06700c60e641fb465f8886168a0c4c5c90cae0be40c445f18466074a2ddc5bb03a103c606d815f0846263c2f880f08ca3194432f4d2f86d20baa67ac0bd017614fa65fc3370d930a7c18f40f181e2057c0a0442f885e311a305c6c90de1126e2208315093517d6079815b0be9093e02f84c9049b020c278818f049e074c0e8860b0c2609343258528849f33d40f9861f1946192c65f824f0a5133d6125824919ea14a2163c2c700a2130a696c63b0d961642695c06300c204e2694c06503ae00a40684d278b2e168a692c39d0599348e15c83b90cfa1a0434e863b096a154c1354d218572347e24b84ae9a3b15342a78cea9a3711242464d19856e12ba68bc2b914c534560b7816d009602ba689c31b068d19ae335869e981b125c60684f29a23125c34b869309e5343e28e80a90451343602780b29a17125c684c4b11a0f2ffc3504d03888e340a682c1ab096d16de2db811e9a07022c042850f0689340633f83b299ff144c2d14cfd896233ee34e863699cb02140448ce499f3096c1344cf7888a10545264cf58c9e32c2679cb4902ba2bca678c08b010a0d12677c497096133b6183842499d70ed41348ce98c761a02673c01b005206da672c5170451338e34e84ae99c306ac63140c1817e03041484cdf874210e213bc6b504ed33760428087089205ba58dc15f1635336e02780ae99b3152c2a883da834306840d1857699af02041188cb099ab064c0eb45ab80ba062c2d54cd386b20a6426482e0999703cc3bb4cc981060d5c6374cb782ea0a1c0a74caf86d20bba652c195041132762d288c69467018c64e4703874228ca37cc49709691bde37c86f705721c0a37cc2bb056a1be264fc32d06562bea64ec06707e53266211830c991b13c41874c89811208fc0684c878a1e140a642c0ef01e62bba641c5af0b891dde02d877698fb085c0c781f098eb1474050822898e308c40c6821503e5095e2a28256982305cc07d8128967b0d846084b3b96762cf41f08b3898d30a1c4b54c67889e02a40b84c63892a)))) (q (q (ReplayFast.packedGroup 6 0x1104033806112aa1c8c19f448780ce008c1198237196e2f421b8c15b02b2019c0308955016e00644ec85d5171a02b419d86bc8567071c37141f18e76019c5e081c583c22eba078c06700c204fc0788aaf038a11cc030806700c62a640778121192e18044b68955018a02dc00c80e502fe05640b0815b14ea2a9405680ab101a30020e2c06100ce018c54c813f01e22abc0778121192e180407281c702fe05640b081c514e9071e23e8010838b0394030806700c62a6407781210bda31b426b8065158e02dc02b80190156084c0e38ad3038a0ddc1b88ad70db608cc05a41c781ca01840338063153203bc0908c970c02179c6518065158e03140118081046e063c3bb81f106de09ec0bf814f02b62a920e2c0b7003202ac109806500ce018456381c515762b5c0ef823301c6094a0e2c0b70032088c05541918102063c2d740f180c2019c4c780f115ce0bf456d8491023f009c00c84450e1103c61fe806100ce263c09f80c9018a02dc01380230032106c08f8487087a111c2248ae902a20b2c18f80ad154a2b6c5728a75008603c208fc13f00c2019c4c78aaf038e25b44aa80b7003212342d184531a722b6c08f815902c229d4056851d0155047e09f804300c2019c07280631532263c23980ef00ca2b1c02b817f0c02178c64b810d023e0e1c159827104e60f6c34281c503221b7436f85b2838f01840338aaf00c2019c4b68955038e155e28a8bee839705842ab41c780c2019c0728063153203bc0328ac700ae009c00c82cb15b6010c37b84e103961b5c38286fd0dce071c15981cd0b6d072e02b836d056a1b6438586e9039607342dc4a338ae20f3a4c7c06100ce2abc4c7847d0e35263e033806107a603240628d3c8ef7019c03086e1955a0bcc55744b985e629ca1bcc2f315a904fe1bc813f09710d6e119835a897304d469d43c580c601841798a9686b708dc567413f86f2009c00c835b05960f1425c813f00c6018420d841705f229e43bd8a7c86b70de409a835a86f7019403080e515510d6e09f84b906b6018c03082f914f20f644c7806114661b84194805706f6116c0728a7c88b716fc1c0437b86f6116a519c07d010629a419b8a8888b71b8402b845b0bbd263e23e8a7c897304fc033898f097211f45a744b980ce01845438a4d06a203840328b5d00ae009c00c84b9146632842ef85b50cea29ec1668329070215042754a7b89822a2a25cc06700c22a1c526835100c62ce40328b5d004e00645a78a7b059a12e426086db16b207844f34a7b80ce01845438a4d01c201945ae845300ae110453d8afd066e2dac2198cc90736170c0918a8b99a22d6253dc06700c22a1c526835101c2015c03e8c50949b01940338b5d04662d92519c0c900ce01f40418afd197e2daa4c7c13506f1159603380630ae215941fd47258d0218ec1374723849e168a22dc69108b51b762d287248b8317041d94379827e114c03380250dba123c4c7872307ba0c0c5d082ff08fa0de45ef498f88a6123c17b82f9131d277e06f81e3046631bc3bb85c3000601b236ec0670dba0be41818b6c8dbb019c03086dd150d26e617f8a50931f114c519806300c22acc54d877b88fa0f64386472388a628cc033806300c22abc573848115320f54386413f8e460be409f41d3831e074a388c1af0beb09bc1c9ccfb096d04fe09f83930bea1c8c181806705fe1c445ef473b83c62f02391c5f5072604fc03380610e462b9c17e871115b51c8e03082f705e62b7c388c491004e00641e38709888e0b2a383c5170b4517c60ef85f086230194030823304622b02127c027003215ec2bc82ce84331cec4914097869e018402b870715a2020411b8c6f0b9e1c2404b84eb0a8e0c445718add049e2b5204bc0c9016e018401380190a32146c25f80af06422ae45398add04320cb404b4707818e0094383820b0e13142c28684ea8e0f146c28b84ea8def1bdc37e82b70e1117d609a813e8ba70be45ce43938ba61c6a1bcc3790e0e0e4a1eec06700ca34d45e6439386062efa09fc5d300ce0194030802700320f745ae8a871a7617d409f82cd09821c8a09fc5d307ba019c0308a87060617d438b86db05fe038469d806516ba015c3bd813f05861c341c987108ef7019c0308a871a7601945ae81230e471c1c5ac45f587ba019c0308a8706062db40708d3b00ca2d742e98b4f0836048c2fa8b58872716042c886c30d821a643418cd907b612cc1c883930076062c6418cd08973019c0308a8706062db425c8d3a8e0f078437543dd85f20f722fac77b19a112e6013801908360b2a1eec5d300c22a342fa87070db60f4c0318a79129e1bb406380c5004e00643708d3b069e0bdc09f8a8b059e0f741f18a7d097215dc0728ccb14f60a14148470780c6018420c81388dc301840328a8104662a0a36ec2f7151517d60308a8d00c6253c37681390bea121c20d8d3b0d9f34e42d145f580c234fc54645d388e600422e4c657191e135c650800d024111a62b8856507ed0ef627584e9093e130a1bcc4c113bd07262258a4c806f00dc4e74123804e0064367406b8782168a008c5f500ce018c008870716fd0046008837706f20dcc2fa86dd0b9234ac20e8d450192031403383bd1a762dbc5a783c108d2048c0338b4f00ca2d740138019004a32ec66881c916b201ac26081bb139a319c37041c980ca) (q (ReplayFast.packedGroup 6 0x7c00e82110196053a011c4410b2a008c2bc85a287ff102c20683ff115517062a4824109c214fa011c02308820d2418c82ce849f008c22083190b2a022c0a681fd0b46093c019834900aa08b2127c24f0691008e18a80a10116008a23ac475090227d2011c23f196e05d401180d08b77155413445b98b0620622dbc40b081a208a2d7c0551399062607081888b57039c12b4061810a018200cc5110031064602e81908a871104689452181ca1ac21d6c44307590c2621f830880d305dc03441cb82ee072a25ec44f14ed12e62218702893b035434d433580fe164c2ca808313ba30744ed808113a632f44e8866113c615ac2b18334890f16542cb817502a510be2868a38820305dc08043dd8b2e03021bcc379015e0f1600f8021077b082c0678320802b132400a43ad829210da1d5c5a1072305241bdc4350aea0a2a1bcc0bb017a082c018832086ef0dac1b8c24101a10cd626484df0e410cce1b38982862306bc10f430982920432170c64d09610b5e0d684b0856700b400e81bc8537064c0ec427b863e2692139c0df002b00542dd427186d607c60bd846c838f014408d41c585761be20bfc109057626aa087c10f16362e2209fc4450795048e460852111890406080842e80c3018407489a8823f03a430d410d873610d2078c28b0521036e2698d2e81af066c4b740b7974e078c0e2406986c610c4236406580ca01a439c81ad0e7901a60d481ab0e8901963968733035e1cba01cc4490e0d00661008226802f013c05540018072000400b82f900c6018417b8a9a802f018c03080010072005c17c8a8e802f00e417c8017000200e409f810500c60184013801900ca29ac0b080b700d20b2c15983c102e102de09f800100c601840328a6b02c2005c08282b3012b113c0b8406580c200040318953002e1ecc01c806901e2071c54a86bd00c2018c0328a93004e006416684c11522077c3754017800200e4034811f049e018c03087b3002d01a617c83c480af112c1e740418abe15641fd403f87120eca008c18b0be10006086813f01de00e40328061004e00640f88001049e02dc62f801100fa023401f80db0082168408f83c10b720b2c0918a9d0652113c53682b3012a2aa45588aa70b9e0a642d54041827e00e408681f1016e000400880db011a0d3c03080410836105c13880d700d22aaa020c02700320b2c69c8344802300e409f810d03e2000405b834f18be0194030801106f62aa45648a71038e020c561806100ca2aa40778023008204843bb8c97062218040bf815902b632dc550404181e20184032824f019203141e983d9159a11bc00bc41b0d9d0046000810d0022106c69c811f0002317c3914011807204fc08681f1000202dc1a780ef004e006400883d3082e0b2c194801701ca071c09087170bde19d42d28380802f009c00c82cb06520d3c07780c9018e018402b8ab101060a640918aa70082062c00b865b0c1a334c170830f156e1314276853e802300e408681f10002317c127806104f629bc078827300220ddc1ec870f097a168a139c1f10072018406480c50e1a0f641394271804e0064194837306ea09c4166427b838e1c6a139c46f156902de000810d004e006405b82cb059a106c20b803904e61c0437f83d9002109ce1b9837504e31c3438a82d909c21c4a05bc001004e03242ec824f06660cd42d14069807e01840328aa90466015c034821b016e2a9a0e5c43102a1035e09f803f01ae071c0e5417d81c61dda04bc1b7098500060008541007207c4138806106f21dec09f80ef05e6071c11980e300c2015c01281850c0a09cc636808100fe09545688aa3042631a2000c03903e209c4030837904661dec071813f01de015c0be84b905e6071c0c2827301020004568809719860ef20bec03903e209c4030837904661dec071813f01de015c03e816102fa09ce30085fd192e31bc16b812084e3019403082f3158907c617c8038839f0e242e041b1875615da087c16102b62c42086c13f020a34aa078c02700320cec2db40b78032009426081bc8073019c0878b9b027e019c0878065172e03c4062802300f608cc2e186170072056405b8b190baa32dc0a78b9904f631f205bc13f01e2043c033803902b201945cb807b0b9631b411981e301be02dc00c85428073019c0318b7301de04140328b9700f6171430385e10ba200e408683ad00ca019c5cb81e301be02dc0138019004a0bfc2e9812305960b3c5ca8329095a062c04a81b11632084c10a833b01562e64634816c821f043c078813f01ba00e4033806500c60bfc0e3817f0c0216d42f1806d03e209c403d8b77039e2f1a138c06700c62f5c5bc81cf824603bc1d6810c838f11cc0e3410f827e05840ac80f101ba019c05b806500c6006417f8371021e2ddc58380ab04262de4243807b03c61b12087c02302b2031409f80f105fe0dc40a8816100ce02dc0328019021e0f745938bc7015a0cf4033806500c225542dc8a1f0b45043e09f80ef02b2008c07882ff06e2056c0b080dd0072019c02b85af165e121c03d81cf0b8617141398271142232dc2f58b2d0102043c0c88c6f07220c2424e829a8b73009c00c84410b6f0f0416545b388820d122d7c0f10b5e02dc00c80ad01561474062802302a21104033806112aa0cdc4dc85a28b5f02dc00c80ad01561474062802302a2) (ReplayFast.packedGroup 6 0x144c45f47d182fe145c28a83790eb60714333817f0212145428985170e591d1608485550df1199e0bf85170a2a0de40e285170cce1d02380c2bb1a3d199e28a85130a2e1c4a1d5c1ad0f010716182817f0a2e14541bc83ab0e021d143a482bb01260cc4333864d038a06ac3c647458a2a20aa380c51310890eae0bf85170fa90de62d08379075512be15d84ae85c3125c0d782e085a7096c2c385bc82ff05fc1698441091a1c3a0bfc2d3088205fc354c5791a4d05fe169844102fe1c04336c48d0cd70f143ba417f85a611040bf89490b4e1234499417f82fe0b4c33586a9127e20540d78109092e19b443c470b87fa348c46446a98882169c3858745035e1f42170c4f305c21aa23e8c49702121f3667e826e8e8b110424688068e171234496466b888221342d3848d10810e46198866b09690dee15d80930bf50b4e169839106f61d7c1bd890506f61d142bc870b0e1d1df628f85488ef70134059474586f60c140bf8835119e1fc447e8093035e229415b87170df11cf624b81af04b634221bdc2d307220dec3b882d307220dec39e87750af2169c693843d0ed51cf60bf82d307220dec3a483910e821d6c3b6874f035e096c39dcd0703891cce12d82668723110c1c8437b86f61ccc4a485790b4e1c2c499473382fe0dec42483050e651ce61c383b48e670424470873312750dee0bf837b012e051c190466d84b633f413643bd857222621bdc66d060a05fc16983bd06f62394049871b127d19ee0d6877c8cdb05fc16983bd060a0dec0bf88148bf7042419886670cda19ec2fd83b7142e0e1409d843486f704242d387130e5a024c38d892d087a0dea38dc1af05761c6a1bdc10910e20dec67c813b144218e2396c8db092e06bc67e87388e27042440587e9092e0aec3ec8d3319f10ef61de884d0af2169c3858840812f00c401080968e0706ac3c5460781260cc223fc5a710810ef60bf8305108a125c3ea882b01260aec19886670c9a12ba1bcc379029205ba169c71302fe0ef439681e9060a0b4c38187710e061db44ff86a90c9a1d6c03281c4878b169c3b542d382fe0ef439683c506f207a4182815902360b4c084847f0c0e2384399c2bb10221ccc0498a670c6d1cce408873310e91c5631d826c88ff04240f483050e2a10f430389ff0d5218d4326867b0e720aec0e283b9035a06bc23f877c8e731fa442b8733835e096c136460791b6181c40580930e5f11ec58142d390920c1416947158e2a349a303c80b125a236c21e809312fe349a169c6071056211404982bb05a627fa303c7d10c0e1f321dec02d005e0ef2396c3c50e5a00c404bc2ad053e025a396c321182a068c0ca87218596130a375c04d015905fe375870302fe1c82392c2750d6a33e2391ccfb04d9155634f86a10c7619fc2aa826c8e43051c11382290642013401880ad0176152429f84e1037915562aa83b68e37071438bc66b066105fe375817f0e27051c19082ab0e1e10f4389470f91f217062d3890882ff05fc0a385c082ff1bac381870f028e0c840178021053e046c4a485a7126624ec42488e10ee205fc385470f8e1e10f438587158abe1c4e14384348e1f1bac3818147064200bc010811b0e1e213438981090ee91c4e190829f03d20c1449c893f11ca27fc15d86a916d219ec23b83b88e1f07a418285a710821dac496810913fe1aa431a8cf910dd1c366208cf88e1710f469347098576309a303c2bb0c0d1c16152836106411c0e2218701829217c2112c023044a1bae01184411a4e15e437542258b2e089c1148147067208942918561005e1bfe14586fd82ea0542375c441062a165c04585a318ea157c1138229086a029c0a5828d01a200940de46bd817602f435e46cf995209a412d884e897b162c26f43cb81162fa41e483cb053e044c01941f78d52193468f4023804612f40fb4649988e05ba25ec4bd1a361ba20fbc6cf0dee1b3c0fb81e9060a178c37585a5112624ac32487748dd71dcc494864911211b3e0fb86cf0a9107de37581f70def241c2d289088dd7165c0f481f7183a0c143748bf117de178c2f585590af2111c37585a512561dd449f8389021227fc354867b148a0ed2375c773129624a449e8109071227fc354867b076a0ff420183f112311ba637389370b4a24e2373c5a90b4e252a371c02103791b7e0168c468193009c06446dd874600ca25ec54906ca148c14f84bc8193032429146db8b160fc236cc4470919192609e89fd0c92280a36bc67f0d3d1b3e1b282410d7b084401885228d63103420788b481f705cc07d81508d371b0c620867904d215541da46858e4a0ed216bc49705ad101e2038411113519960198263074a15da330c38913fa30dc1d94607892e181c257461b92562514464891b05b211545f245fd81ce1f6a2f6c5590b4507de0fc81470a46009c01081f7045a07f42e081bc83ef051c04580a1136d051e1b285488047008c2f68319011602a42208c6702de051c33081f70c3617f2330c211032a08b230dc0510459185e5018c3918c9181e33284f68bdb11040a48bf70869008e0118441086a11042f646018abe168a2fec211018e00ca2f8c4350bdb157c2ca85a28bd732044a445e78b4a212a2f1c84b0bc3169442642c5858a0d222e8c41d02711716205840d0ead093e39283b88047093c2e280228b9f066c11e82108b8b))) (q (ReplayFast.packedGroup 6 0x2e4a24dc14905160f2c0d180d7051e30844878c3505c206942af849b080d29be28a834883ef07dc5104a6d81ce151411a8c7e94d7096c2de86c10b21299e12d86d294cb147c27a42e18a2a0b82531cce9076d274e4e98630875706bc1d54a4d99f61be2522c6d70df109de13b826694730aec1838bb4812b029404a460f8116183a51ac25b0b121a3a514c13b02d90eae1d587d49443125c27a44078886052451a843902f6101a265c1cd0995285e095816c93ff0edc36b8d1e903b06bc3994661857220721bdc307057600fc330867d02761a941bd828a93eb0fd41fb836708d9278e12d838919d5277605e846e93b70c14158833e93a71a2421349b98d1226e24d4c25b115519de33b86e9088626a24e8c3630641235e15a8c288cef19b433d86770b4e22ea33bc8d70cf624e448e8389128621bc45c88b70dd2096c2c1840f007e19dc2de849909c224c246bc8d70e1d27364fe88e5060e25224dcc38917d9239e00f8031059522de46a82b51171216e2c1857f10b521ce60e83f0858b113c28c80a5058920fe47c841111492086125821c84eb096c2c182748b6f16dc411883f081620ca2dbc8210b6e104440f48219042103c416440786c611ba1ffc8b707fe101c43941a5804a069410180d0916f239c45388b691cf239c47b84091139229e201840f114d243e0438029079522de45b8401121d21ce4758405114515962c1857f10e50316062846d0ac926a62bc85131a4d263e3fe8cb30fed260e13082630065218e2c0858310c525be2bc8cfe91af11342bc85970b46144c37448bb91ca0dcc46448ab8352099a381c36905d119ee2bc851905c111ee14f832486f3160c43a43098a9e341a064c04b0155008e0118421115603241bc42ab8a2e349a0dfc1af0cf5032601184210cda0c24455832306ca1d1418488ab064a0a7c15580230e060c2445583250042025c01881bf064602f405780c9127e23943358815012606bc23d8b2491571c5c01140c98192008c210866c87970a2c11f820a81930c2401184210e2e0c94018832306ca1d14010880d019222ac22683cb07fa169c385880710de06bc12d8583116b34b413348ab8e2e203419183650e8a0c9401880cf041600bc0668151051609642d3870b100e226e24b81af1a111c5e2bd85150896349a381c44d022e0f3a326c0cd02a110862228a288613008c2bd8305087e0c2469385170a26145438b842110861d1c41487d3092e024c32682b71045193638183908843008c184864d0cd615ec21f8d270a261454210464d80461c5c21f857b1a4e145c2898515113505fe31a864d04da05fc25a489b860a2054472893f035e024c24b8391056e232238bc0230612226c3a4889b004610fc2bd8d270a260c1442284970a2a145c41587d50126209415b87171a31226e011889b087e15ec69385150a260c2421083c49137008c21f857b1a4e1454289889b0843106c210489b887e15ec69385150a26145c182870b092e169c46a8807012606bc1c8884f856e22e2210c43f07360f24532829f00a60b320bfc2b1020a0f3a04bc513012d008e0bf8023120905fe011817f084215e42898d27101a111c387480d8a260712210c02308421b643874421804605fc1918325006200bc010890906ca20d405e8745015e06fc066870f11e223f446787f110c2346c24b81af04b6160c0a8875f04ce024c3188b09164a10842de47a583521e923a2c5170a911a163428d1e8e5b0e1c38dc2b91a421a16680869e8047008c2d0848d1286008c28b817f0a2a144c34247138de2137a385c93f08ef169c4964379926623841b988c4804711dc01183791a361dc21bcc02312850b862cb8bf2804711dc0bf82e10af2008c04b83251a4e1b64227866a85c305fc01183790cda0c143be870b102a0b8449f470b8b4e24b417088068d0b19b4192803100420a7c0df8685102a239449f82bb035e2ee423dc47b12711a162d3892d123a1efc437880711aa125c15d83891a0a096c2c18c788cdb11fc426402382fe051c01183228ccf015416742258576298a011c2250046343a23bc17f08ee199c3368097064a1b644a1466d88ee05fc33388490212056449d88111292169c49986d906460c9447080bd005e008414f82bb012602c408d8afa88ef05fc3338477012e17ee0a3852288ef05fc34286670db219b42fd8109060a24ac40a893f127206bc24b84b107121a5c34f86890cfe109423b83b48d0b199c33685fb02b205fc1918325019e0334018802f012e082c0a8828b0ac2349c228848f02121f2c49f881503521c2a336c5fb021205fc2d386670cda1b64403891d07121efc45c81a9081e1a12336c10902b20c141918325017a00c40178021012e02c40df811b0e261cb4049871b15e606a43e1466782b205fc11281c48bf721340bf85a710820de636c81c5828e0c8a0bfc1c5120a05fc28b851506f207143af85fb02fe07141828667092e19b40d7874501260e443e8c2b711491d1628a88ce8cdb145c3f846678a2623f22fdc1c510690dee0f489fe838b05fc28a8517060a0de40e287710a2a168442486670bf60dec47045fb8a2a144c2d088d7012617ec15a88ba8ccf145c40841c582fe145c28a8379038a199c3e8880d035e0aec3a285a10cd920360bf85170a2a0de4289876d02fe16840e286670fa20c1404985fb056a) (q (ReplayFast.packedGroup 6 0x26f449782650aee15f435d86450cf2189c4cc890e8be7144c4818cdb0a0e20120f9c51309c2130c25284a103e60fee113820f847e08420f9c20f0ae615244db8247019a03c20c1c5650283164436186790b4e22da07ec51309c21844042854102b215e42d1856b18be1fcc2618c05129a1ed407380fd02da1ae409587b301e607cc23981830bfe18142f98c6d028211ac10c8213013a089c12a89b503ba18b210cc59318e608620f9c5630ada04d44ac83ff189e0fda07ec59314c2249461280a9041e0862021c61101fa112426089930085064627881f281fb130430885130af203f40b581650b4616542b1856d026a285c4ac83ff13ea05ec1fa40fd89c2330c0d3861101fa010c221844f03220e942898291019a05ec0bc81390a920ff420e853f134a2cf41fd857d0d6e1aee31f86c30b22224c42687cb128a21e412e86ba8d6f310433c862718ca243c41a8825056a20aa313c881110a21f435b887e874b091c3a24191809a144c0db84a50749010e661804d0a2615042bc85a30b2616544a889230dda010c4ef81b7042602a4406894d12ae08c462a8297115e05b40738a6104aa03b40c8862693bf05b4492c02d14c103f628985790ada2fd42d181691986184407e43a5998601340db80af00621524492850719e903f62ba804d010a277c05781b301fa04e420e83a3074a317401940fd80c605e407e86dd0251277e05d89cd817203c2347c0b90d1d26de123853e931f0d9c17548eb91d62052497c3fd07e60ffa492c0af017a0c7a47cc4a10a2610bc283819511bd22de48e88f9116e00fa062cc15018a00ca21ac9d10871050e0a184348c37119c30d40c784c6031c4c147bd8f2e1eac20587bc818f3054063853e921f20d401f883c9207144c10788df085d23be0d48c6491d725240f5889291bf141c29882088fc31f8c20687e091a7106c248480599ea15223f2c7e5100a102c3f748b9848a075a126c23b0499153602e89de876715341d948b591aa0c1c48e487590ea20fe431883e8c37186c49c487591922424205893890c7103c20688b881ef03dc07c8576906714442c985a2902311340b8480f8f7a073449747fd8a22203c3fe82010a2202a4227822b09820d22407c5790886349a3fec20109421444283850306ca022c18f802704021444389873d851a26da39dc5110b261c8e22485a28e2702741144313981627841898c0e8dcf05fc22480a50da70ff424843938726099a342c5a510ed19de54b82f916f5183e2c18876897311242444465892e13ca1bcc3650c1d069618388d0814b02940bf84490922106c0bf40a5834a02941bc8849102221d40d7825b116906960528723097206943ec8869103206bc38982b910a906962328389034a1a1415c882488cb1ffc41e81af04b6119415c88b2897320d4430873d0fe10e463618590834b125c51c40a582fe029412c856109720b840d28677109a0e4440788df124a06bc15d803f17fe1a021c8c391080e1c4c24dc1af1029101e15d849a87231ff446981af0e7506960bf84490fde240c4668833035e125c33b88ef060e228c15b81a50722041420344b98dce1bdc2f5817f097224ac1c486d28973117425c40a590c60292453c1e903ed218e0bf883b88921952389ca45007d0dee2248490814b02943898723129224ac1bd88e48e4705fc33bc449029219da389c0a511d6240c46684970e2604ec0a488ef03462fb4346885f146a20ca389c17f0df3112433bc99302d902960bf84490cee1b9c28a848d02f611c4067836306d60d9c19f83450a2a0b842ac8c33014a0b3c27380310e251b9e2f5891b12120e1c369c71b11911a3e05e84708cef0a34147858f921e05fc0a483cb186a0094068831508be0eb224dc2b9112d121615b8d0483470e241c788ea82ff05fc33b892d0b4e068a203c08d02e1068e0bf8677127d05fe4a1840702fe068c12c866d0dd2201c38b81af11aa213c232ca4d04cd101e336817f0346158412c870f0dd2201c17081af0e7623520bfc17f128506960d787230df105fe2d381a5187606942268497034609642ba840702fe1f5c3fb87fd0b120e3c347868d08ca263a0bfc1a304b2125c0d28575080e121422681af02fe1a3449586e712362f9c38b830711c912162268817106e162441d838f0d1e1a346598465827630f20d1c943034630ec24d88070da606bc24284970936068c232886312222474437838f14cd0c2618484b08347250c0d286d30936125c4e681a30e1e24742c78807071206bc533886e834727340d2849b0346229a4e6c497034a1b4c24d89cd0e1e24741c4886f1473160c53549cd892e0694369849b0346101c431838514d621ba453c8a711f111960d184648da7210424dc5a7090b069461d8485123621344a4881510f20e3c24b81af04b616243694485890a24ac0d1c90f029230841e5828b01ae068a242c1a5125611961cd8406834b19dc49f8939090a20520d1c1490516068c018828f088612e41d084650872069461a8320890b1c3c24282590ac219b44a186e7035e0b8439d88e4890b19b40d78879093624ac373866d0e1e19dc12d8a39027606e41338631090a1a244e64a39893624ac37389430e1e19dc61083cb003e00c424288e5064a0b4451c448585c212144f2449b8dce1c3c33b814918420f2c00f80310936239416882bb090a) (ReplayFast.packedGroup 6 0x2c4c5c0815f16910876477865d043916de0af8b148b571754530449d806200bc132447588960b0c51986ec8763045c63342fb894200bc1008263110a26941458365029a0c7a168c089011626920dfc4a503661bb20c4c5790af628ec3668a3e830f32e424e41738af213aa085c2f914b501ee06f81e300f608cc2e340c18eda06b439b406990861e2c0d587d280c70ff42cf849100c5015602a898b059d018e031857b0b6d018e31f83b107fa04143aa81390b3e15e42bd8109021603042e2817114f230442d5806902e6319c04e80a300c6061c14e82d0830f15e450289ef12d206f451d81930d16078c50e406380c60ff42bc85590abe0fc40c38a0513de25a45288cc3037a03745188a3b03260bec11889b5143a1da452a41878af215ec16441738af215ec0dc895b13ca281406e804f0d9a120450481870c060622034c3fd027229e40d3859d00d205cc4fc822682e715e423a81bf100206a43dd4069834e05cc2ae859d13f201a4113850702fe0a4442cc2470a921ba22e2c63f07fa16ac2e2482d8aa6099a3b4c1e3002918fe1fe81050eaa04e4554863f0af6170231fc11d0af623dc41688f310b2096c2c182768c6718cc31f475587fa1d542d58a968eab0ff4082859f0c2205c424885c58af616dc08485c50ed2103c3aa4aab8af2011c0de819503721674308822895530ff42d548f38af215ec47987a3035a20b244ec23303a11d5644e81090ea92a9e050822c954b0cdc1684aa1892a0b4a54ec0e10dc92a6e2cf817b09152a5e2bd870e952b1da408488f694cb15e42bd86cc8183158413e80c08b57167c248428181ce16aa0f5c25d03d60a02265c5870995124e2498a64938b15ec4e24a93835a096c6854a91809602ca305c2430c152a3e17f8bd8951b112c16183c8875b0c6c1d649d586d60d8c4ea42178b32089c10b4a8b80b2037c11880b48ca315ec2ca8d46857b168411440e9852e0c3c32882bc808b01140744a8986d614ea150c4a70541036610d80d9192529f622683ce94f714b44ea4a798b3e05b253bc16102b62c2a00ac35d002929d6120821094e7112c1e84a6b94d6057c0ad8b1694d72c340b08b8494c3298457e4a4d949a2bd2533cb01168e05745a84a61969e05745a24a4d968205745a54a498f821e2c0d7877e948b06a40d588428a77091c29d462b8c0618aa51cc5a50ee503ce0798120946b068410449c982ea0a1c4e44a2386c61b2250bc19b142713540eb49f788b203b44fac41f02a10a8e15182cc93c3121c35c427f803a278212fc25f04fd16ae11a8c6b0b55278601782cc8ecf111446947318e961cc40e6876693bf066c11e86f08df7143437d49bd8a2e089a4ccc31b13e1260e12281da925f042467c43098a960c221bfc34d06fd243e0a3852f0a0121ce6078872921701540a04273846609ca0fcc20503f205fa481c4db111918be073825306fe19d431746fb8942140a086c43f0219195e25388848003000437d44d78cae135c09048bb8886052450548b7889a288a442c51114251ece26e88b883130d3c0c445ab846a16aa092c45302490a8628582a08ddb1464524406182f601822a1c50f0a85176e21e85da8b9310fc617434380b617221a0c3430b420d02372c2ff007a01ba002c06d000a074236fc07f19951b462be817e8d770424654413f883604fa35bc09d04591abe042808b068d189e043808b0871186e1fb898f07e903a607480ae8bff0e241db439f87360e7c62345f38a5a14d410840c5894a03122eec5310a9108760f5821c8bb7117462241c1929a0704368457d8b2e1c8a277c2d912350e76161834885c70b041ce83ce854314b42814043832a010a13ec08701120a2a062c5130189086636f82088283022c0a04217929a08643f941f38b4632b40b740c783d609f2013c0270a26031c22481f2818f009c0638513089a07ca0e0cc770382085c49141f38af205920d2c1eb0c2d060e0ba8c4682d700b44fb41699216069448b40c7804e144c2bc80c702cb168c0b784ef02e1050614f803281fb0c94251829f0985031e43a8443089e13840c180c6818b007c01887208087033c104400d8242003463740278a26009c02185791a4e0b8422684430b2e1c8c06284a10986013c60282cb0a0e0a8414180fd0aed04961ab89c6818b010c28985791a4e0b84013844d0886165c391817f0146089c14180c505961afc07ec8750afa0504063c8bb12710316021857905c2144c6938169004e165c391817f044e0a0c0fe80a309c205ac22684430c22021426185710946031c20e812f02060312063c13900c600cc09282ed07fe060c30d40278086144c2bc8d2702d205ac22684430b2e1c8c1708611010a01346618c23051606dc2ba8573051a0a3c04e87fd101a138426080fd027210740638027055e0b8c39e40c7818e1d1207ec2630ae615d403189bd0252260c17182ae808715e42898043089a168c2ca85930ad60594524880d0af2144c22685a30c22255c041856b09860b043f984e10b2615044a680e70432084c11383fb074a077449286e5115e03f42ed86af046617742d841658af2144c021844d0b4630f42b6844d02ca13041e740fd889a282a021c0850a2615e402184e101fa166c2218449089e05a40f982b1009e30141658c250062128c14e82a10be6027411383fb03d208fc217852f04e2))))) (q (q (q (ReplayFast.packedGroup 6 0x4c57e836115fe078c1b38b03199218941b482571609005600a801315fa2be40078af50466003453481e301ce016404081d3194213142da802515f60a7469782811609009601e82ff00e500561a88b0300262bf40338353069a2c1457f808b1369004e16a8af9001e2bd4119800d14d2078c0738003002a068417c834f160a009457b80890482034436a8012806b10b40a84025801e2bd4040834f001a29a417c8af90466078c073801380b21fea007caf9001a29a4009822f048a2c141a98545001e2bf42948025098a14aa012c00d14d22be40738013045e08f457b800f15fa0be4012829b15e500a62898548801f004c11e8af7048a2c140678af901ce0034534890309b62bec59e800f15fd009601d81e5042a1b14038401395f20034534802515fa0d3c00984c509aa2c1411a85450a5214aa009c02515fa2be40068a6900063354579803b03ca004c2e58c6d04a6066c694402589b601b426d800306d234a2009c2f900e5003e2788359007a0bfc197829701d20dfc25684e4801b0034582800f15fa00d406d400f95f208c40968aed05e216bc1a782f707ae00a40078012801b2be411882f115e204b4576805b06a615140128afd026e2c0447983d7001900a617b806e804b0094040807f15ee27e45774025804a0bc41a9812d15da016c57c823115e2177c348851f00522bd42a2847d08b60ca40c88aff12c604841fc419195f204b45768af1032216ba014c4db00520762012c025160501be1eb806e83432bf457a861d0337066c582406d805201b20cfc4a10985067614e80da83370d941b58aff0c962c0a014c1a1130225fc0ce819f07be2c040cd8031003e0bac5828af7017a0d8457f850909e200a418188c4834300c4176419187aa0174041835109020bc40018233064e177c665877702b21a444fb8aee82430f4c20f8458800f184c648865b0b860b740038072816b08e40c8406f86860b6a012c025006b2be41188af101c60a9457f8083053a2bec1a0832f069a04dc580848105fa0df437a85be804b263c01284db15e900961b382e907de2bb41f583d3131e2bc4001898112fe009417884d3099e2c1411d86df006a2bbc355828518ae2ff201ac98f098a0d9c17483d307de2bb417881d30dbe2bdc05a8aee804b0d4c06d8b04800700945348003017204dc58081f505fa2bea012c00305e2075c57e802515ea033418182ff16022bec44689eb0666134c1e983e916062c14576835104761b7c3bc400380060d44108400395e205e40ba817b15da3214581847d00062c041ea81210bde19d434385210b4a104a001c003026e29a2001c00300fe1de2001c02515ea068406681d715fa000c58284d3111a2bec178802515ea017465085b50dc9000e17882a703ae2bf40128af500ba033411d8ca1111616d40f086e500de2bcc57d803500060a7426082e90d9a0b341e981c90eee0fa457642f181ca2bc2153c4c503ae2bf406682eb167a0a741538aff0682327c0ba817b15de10ec58184231129075e39781d707b208460bd8b0283af2bc4072834f02ea2bbc36f802515ea06861198af882af0684108402582f2055c012406d89b6075a012caf115da29a435e80dd05e22c14356819315e600ec03685c3142205d40128c8502410bc635e82f08ef305d457741578172032c0ab86f08d7b032c378801f01722ff435e472f82f22bb235ec0cb0de2064c5798a6903ca2be2356c0cb14250bc64ef8af70472020406586f103262bcc00f81db01722ff453489e706ba136c57e402997fa29a2012c4d507a600c4014802505e22bf41ec8b0301d626d2178c36905e117f60bc81288bd3135445c44ff848e036c1b4802b01a109362a285fc846f0d64126418d83ca1de207fc18d046e07840e840b580ce0a1c080836702f632244c0897f016a2bfc4b184310d7a0fb462384ff01fd02d6143836702f63224069823f00b6020c1a685df0c1a02d4580833307c22bec64f82e9052e0c3c01884ed042102d6069805b069a020c05a86030bd11aae0238af303be2be2006c6730cde325c006464b81062be41188af101ca0d3c02f864a846308bc1188233046a2bdc57a8a171609192e6668af084a72be40f280e7046a15140ee8253042a2bda294c61d15ea039c3568c8f0c9e0d7402f8529098a077466b8af68a530be429486aa83a702040e9461d89920d740738545002a29a409b8b0115e223cc17b8673191e14a416e45af826e2c0200ac0e70476078c17c80148a530a5457d800f052608d42a280e7069e017c2ef8cb10fb619d4325861d06520e0c3978529098a132457a85af15e631c40ee8af68e5f0ca414c8aff052613b44e8872e943b0bcc17c8ade93df1c3c33681090cd5262e5ab8b5f042a2d8a1efc3e707be15da47bc8150f67169c40341438886050a197c32f06562bfa26ec3690f66137401882f091e70d3c24082f70705075607781d48bab013c2bc857b0ba90dfe195837f09e219c44c4830e91df014c08d45d5853e2a921bfc32b06fd08ae04285d50455210e0708303070617940374801809e2992009c7770686004c16d47bb8b2615dc14185068ed30e24517842487b70e3c1ed4755811602244cd468b870e100c1da463f8a3218fa087c10f14cd19760428087089a05ba31fc44b05861aba2eac01b005206f22e3c51d17e517166798b3e82bf) (q (ReplayFast.packedGroup 6 0x11340b649358c6a26a2496c63b13511a5e2cb869683a7074c1e64921829605ec21b48a98a2e22a44de45b7949a29dc2db8b82822715c408987fa921f0e24676490b90de103443049039152089a47ac41b07a9093e15a824e91e7169c43748e98b4e1efa345c6bb02121a2c31c48df8812103c47448d3809a01440b845bb8c7616ea2c4c5a50f91150e208858888c310f4230413f8fb6150c09f446188c21232089c11314f922f60ee88b90a0522de29786c891531bac1144469894611a23e6c5970f99228e21e85a2913f02e44ee48958af616541cd85769037089c40d8228910b22a4201889e8c8f169449e45db88be346a136c387021209b41da45bf8c7a09d220ac25f11910e4620a85be84bf2154442887d04be1d9c65a425f996a22943ac8391080622b42ed825f0c8e18d444a4391914a1d642c183911882225649788248bb704ec09e85db1165221665a88550b0621f445f8799110a222e1fe837a910b20940d6865690cf02a4227816e8a73327446445378a6e14e4068482d8452304c40dc04d03791c8612d8c628d2f116c2bd844d0e411a4e34b8693144120460ba816c852b1134469400180020a521bbc00106ed1a4600086908d5b000435641678002059a2a1c0010a850dc6000837085e3000417840f9800203e20cdc001033513fe00084fe8ffb000448547fb800228aa332c0010cc9050600081408e7b000439e47e3800232223efc0011369034600080d08067000401947db80022fa23e6c44900720724052468b8cfe1a2a112c22507211de60008999029a28dc18d850b050e0bc428289b5013616ca29ec0b31a1a01340cf4015802a0a1c4cc40158a1e0c6c00a8505094e14f21d6ca37075a15c4220831b002a272421b44079146101c45e44a9800212a23a9c28702a51cbe0ef895e8e4307240bf470996b62a0c0f08b548dff2ea45e181e515911bd604982208dcf10f424846e5887a072236ec43f14bd1b5e20f831e8dab02a4363c51d04591b160f28aca8d7b081c14542898aee0a2451a4157847e055a2f9c5f309cd0f4622683d08d6b1ad413c45c58832123a0afc5c502be05840ad8b088b1324d435888f48a570e4c084826c879f14542a4405f85e6017a1a9c353046a1514295400d865200321aec5810b110a565f483ce80bf0a5402f835d19351ab62a183cc8d571694471469187520e9c019468786d611c233ac1c711de130a19dc33b13d1196e0128365110912ae28884ab03fe140a1bbc08906ed09ce17c82728caf310c2c8464b8af625f2234c46918111896207840d0fc518761d5878d035706ac0d687d4849b0d4c1264017868a005c19f4619951a15c437646138732105c1e444cb8932132a2f7c365063d177e12285488bbb1d7c207875888d3263c23445cb827a0e244e98ca88b87206c3a981091101035606a898c8b7f0e64625407f84ba01fa136cce904d916be22e848c82af15a42b0856f0aea055a151c2a3087116262c188668a9f15ec22589ae8a97162443c45438222046401942178b2e085a040c081151514a6285890e8a4312b437340a5895a02920e0cc8b0381139628b822c899f142c53d43fb8a2e0fea259c50b11bd12c61a98a6c895f144c390449d822e204211bc05d046d120628585dc86e31404283836906e10af60dc81bd032a0af20b3c051187d00d60bb80f502ce00d223ec431181d01be03782f7143901be03782fd06062b6a037c06f17bd11ee36b8c2688b7145c4e243278a2e0c9c11644598c420882216c09d01d5108e20d88b68827041451443ef893e1bb21f5c51d1a4d0f5e15d83d70e110f7e2bd8c6087af338c33e43d5888e12421c9c109077101f616482cf009e302a01bc07d00b2035401b40d983be03621bfc58b07ed0df622583c886c7020430c434388ba123a19bc16b038d0aa624e82a886671254257419f8a1a067a197c1af0d32310441684b0865b00542b88998864f06e40de851719890bc6254899a85cb16943e542dd848e05ec16e816f05e20b943ef42f185ba264c0b842eb88e20b960a4829085bb110c2248270859b09741c940138942005428c819f0a860654026822300250a9e26a898280e70d8c03942a3829e05540bb8432801b0d640064297865a2b72142c2bb103d093e084824e85030d5c64c404b82de012c0b64257857627fa07cc0f90db9094e10082fb0ffa1bfa11ec5170ca108e607a81508463012c05641d383a6112c47281d31192074c22283731271074e2228943087e112c22281d30b4e22d20e9c44503a632d2117c1ad0f99074e225844503a608462d388d483a70ff42d384450b420dd449b81d3125a125c68c86970d261df427941d3888a0dd449b84e11262126422285a10f7e15fc2c886c703a621ba0a1c4610285082e2878abe832306b40c8826e83af12ac00a41bb805a00740dd40e981d216420e9c6a30efa132a0e4c593183106862968656833714c44d940e98a9e152c074891f107a1ee40d68d08832333ec259412187460b941fb40e98afe248427082de80ff06b46854073853e148a038c5791a6d01be50e82ff15cd01b62c98a890de5019e285842f0546140201ec51b0985009628882010a0d005618d89ba802702ac05d8c2b0415003e19b847a801b0a5c6464003801a03ac00a8af700262bf4033800319120034534805915f2039c0078af50466) (ReplayFast.packedGroup 6 0x243c494438d836209421c5c15703621ba428685930af21c8a1a1c40d10d50b4e2f381b1804e055e328815710c2055c32887ad0d960b4c272811f068606c40ab84e10ca203140ec88cf09c2144c2bc8901120a21d40e6864b11e2203418386fe85a70d0c0ab8651071a1b2c27080c503b2144c4fb82d286870e340ab86cb09c2194406281d9033e0d0c68682d38f5a233c3af87f10e1a24020d8c6cb071626f40f4838d03621384328815710b61644360863d0d861a9c289857907260b4c2d384650f4e1e8c24c864b09ee0c1c3d0446584ea073448042d38f360b4c465439388ca09d21c5c38d0d961384328815710b616441c586c2871b19440ab883483631b2c270865102ae216c2c886c3018a0764289819f09420d0c686897703620e2e620898083631e1c4188743104e207c3e781cd01262ca4593813705f229c20abc1b1081e055c42a41b18362055c3a782798212347434d8590836320640abc27908fe09e43a4865104f2160c36584e1018a07640ab819f068634341c585910d8619e41c6878c82af09e42c186cb0a2615e41c585910d8619e40ab87850f060ad4325839282af1b2c13c8651018a0e2c2c185910d861a9c42484e103b2144c2bc84cb09ca26f4325811f03d21b1420c83fb0b1a165c0ab81b109261522265c5830b221b0c33c89f7071b20ac3ea8825108e235c04981cd10721064594438b881e20921a1c01909ca26f40fd89e884f309e42c188630b221b0c620892f078909e6365865104f213841c5819f0562177420783fd0f120e244768343116509e636584e10ca209e41c5c5830b221b0c620892f0d8218f439b876f05a7073413a42798bba103c270892f0c6e18c435188c50c7a100c207825b0b061e6446081cd0932132c16984cd04f214941c5838d09ae0b6a365c5a510ee194436586f68b5f10f42d746cb8b4a212c2d287730b0624bc31d86cb116a164248cc43d17d6246245ac40f1939073e0e785908f130424531892e8e1b07340d48093163914e62d286f70a72178c207870c8ca31e2428d87670b4e194450884e109ca26f430889df0f7e285c07e88f3128624c445a81cd0dfd285e11f819f040227a64bd89e888b3116431b486b8b0634b44d447898ece169c4038767196a21ac50987890ece28442d388f3035226a431b861509c20c0c0f381cd126121ae3b387b3142213843c487671426169c43585910d8631044d488f290d715fc2c1886a94271d9c23f4a118ece1ba23c4c76711d11c362c8877310ee1b0c084870c830f04243a7403f807e1d9206ac18701a90e4e01f83930f1127fe2d282e293ef201405849f38b4a241c11286aa9393169444841b18a2606c461284c291a3105c527479d8e6a1e74049877e919b02dc56381df15ad19662208658862f0c5c06846938d2633ba401c5a710051fae0f48305134900063f5800091471fdc04988d08f532eb45d281e31571053e066814e8ebb27243d444ef89de23220d8c1b10985101e451840682a703340a946bf8fde2334049875c83631afc0d848c3900a02aa3aac19b0a05189e31387548dc300cc18e82f08c4f15c431344b38a1e12ca11cc28b051e08e22e9c6e105fe174a44bc8c3112e0c1c4584143828603424bbcb3d12ee140247dc4010eb90abe2ba82ae91b301140b848a3914623ec15a82b911b1228e15b82b91199198e2c986628c97165445144b38b26192a033c1410966019a4f5c21111c9279e49c892b08aa246a4eec513098512a62878cf10951276e47487ca935f05ec14847058e0a0a8459e4629935e18a24e9c9d306060bf456a49d3951e2b624e3c2511029057e0af8a9e8c7f18fc3e242f58fbe15220aec5ab153e0bd45358003138e05745a149cf967a34bc21749c985fe0be45eb49c7969a0bd45a749b594fe077c5404243805e0b3a0edc24303b526ce6458c5b0dd516de4d188ae82bf057c0f085b68cef19dc17f82f315310d1e2258346935f0c0c17e8ac493370a8437d84e6933316243e548ff869a271a42ecae105e62ba2409c5030a0a022c25446c58d8a34c455e81e317611b165e286c517551ede65a88c88c532b2c17f8bc88b6b1edc42e42518b4a204a002c0df0466094431485b513e6001229dc5430a7522866888cee90bb2b141798ac68f6f0bfc17c8bc68f532b541798ad68247048c46346b181ba061232fcad115c613c456e457392a20bcc4aa42af8ae60aba31fc79d060e1eda2a1c0cf194d119642e87a9039a23fa171c6b10a8622820dfc5950cbd044e31f82c30225000623a863f0586112c28c82e30692013400081bf015602f42918c2c87a31a643538d1f13b6119208cc11707a1044631f84750dda044408c87fa932715c41e643b78aa20eda1bec41707320df24c7c41907a908ae28b80890455263605c80ac8cbf146c2bc865e9307165432f49818fe226a43d648df8c2208b2442c8df11091fae16186dc8e5b10243964423886205dc62943d1889205c40518c670846106c69283d0886b0e6c21a810c875f0ebc68f47e5835a1cca24fc9830a9111a624f84688a9716042a5475382ea1d4a3f0c4630b89055e141815681b308cc06c466580b2273a126c5970cc908d611a824c8c4b1f943f0862508221faa4bfc51707bd029e0538053069123b647688ad08062292476c409081e23b24bec44912e603d40b74937822e))) (q (ReplayFast.packedGroup 6 0x1dc41fc87170bd50fe62bd888f1286168c3258641027a249a1aec2cd09660302166c20b07f20b344c280c1088e24143b886d304f1061e2c9851d088e340c2d1855d030d0b361de80c106ba21d416643fb8e9e242c13c886087f3082c42485e7018219b41aecce5088e07243a2855d0a62061c4d786d88417082c1fd86e884170d741fc83fb130a030438b80c10926169c253852d0542221c474820b03d2122a1fdc0c111ea0d72184c1af06110fe6509835c877b1694307853886bb0d74142c28508fd0d761a1835d0e821fc40c087e686bb0304223832f0d860d741d685830da616421d6c861030221521aec32f0d861d3c2c185dd0b210d0e06084470b721b4c41a85910d86345c412428591e61ecc2c1832f0d8620fc2c842258a5a139a00ac31b004a15c400a41878402196c63a873c818312b40c380c10d55061e1128187018204640d3885704b6342c4704225823208942968745037108960c380c10232069c42b825b18c623720c3c82b0183046411280c1034e169c47987330c6e1a7442784b68183046406081b90726061c0d0c5a5050a16220c3c3430371030608c81a703720ef40c388610f5a096c5498c63120a24040d080c0844b169c4208119037208942f181190687145c4d983de844b16e441a8225104a103c41a4311883e0fe2166c66b04f21c3a144c43f086907ee0f181fa84e711240b64257933a0a2200ac779002a0eb20fdc34f04e503d60b880f503050606207827882f306044744119823205e41fd88e9007a11dc0c0c5a712862a4c4374119830200f412b811904ae06040fd85a506ba1f220fdc2cd04ae07ec1fd818106ba1aac1a189c8859b095c0fd8179059a1e7c3d687c70e021a7c33f8310859b095c0fd817907f6060416689bd050e1be212bc1fb02f20fec0c08257093211943c985890e6e145c27283df047a047c4f0813d0f7111961fd818102f207ec12b8499035a11944e4825d1a1617aa24cc4450af60aac2c484450af60aac166c5a5050b17ac549887684af07ec0bc83fb050a1e7c39b87ad0f8e042438082570b761a82142c28505990ef60c386f6859b1d6c46788e10212125c1174285835a061c4828a9310c1061e15d84b70d4218ec399818704dd07ee0c083fb02f200f43e181fb06ba191a0fdc03d0eda0a142bd84450b4a24f4155846482f30fec0c085930a2205e40fd83bd00322714108c21111d20b3421b43bd83f61ba40fd817907f606044de801903d20ef411e843711d2122e0d686170b4e0f1409e891c886f169c44343bd842210dc47482cd835a0b3415d870e83f706041de81fa868706b416682bb0ded07ee1fd81fb03020e4c0bc803d01821e7c3ad887f119e06b435d8cfb0685030621b848b035a03043d68279081e097a245c4cb059910de3c985c3110208c60d682bb0be907ee00c818082f300f4385803d0c8e00f40c085110b2626f427283df003207ec47e83bd023e10dc118829107fa05e409c414399ba176c0a14485804a196c18f423192f608c21fdc66d07f606041ae85e287f719b41fd818088cb145c4de84e507be173c08f85b712990fee232803d108a178c424882b137a13940f4823f090a0fec148801f1319121628b859707be20d43a282bb0a3e07da1c9c57b072511962f185110b2620ac01e8845137a13941ef801903f6047c41a85b90522089405c817907fa08c409c43bd8e7614442248019044e08fc4fc829114162a6a1d9c30712ad0e4e2c9851118c10d762248cdd0a2e123435b87df0e890d4e15084e686870ef425b431191160aec1d98224850b23f4242827883030604474803d0726060414284770f66169c42088d510de26a43748a930c6e24cc31085930542142c0f489c50622024c3b54285830223a40c0803d08ee1ecc387828511aa215c1a1882a850b0aec2d38d05108221bc49686a08303060401e87670f5a1e043e1879f0f1e1e3415d8465035733ec6a041818ece00f4142835d03560e4c262848b02b211cc01e82c9099a132c5038a0517261c8c27581810a8e18145d68bbb0c9e0d4a245c7d90fd21fc42c18225081e1f9a1aec84510e2202c445886a850b00f424c84b903560a1436184cd0996122c1fe841906ba1642266c8571056233c44c840f10d5132e15d87d0891700f416484b903562edc5c985dd09962c7c24581610e21132e08f80b30f52007c3fc42858d320cbc14284b689731d043ec87e90faa1fc408482bb045e15443c44499908a21c440588fd10d6121620788be850b0a143308826850b121414244938b4e23cc336893107561c82245c749012620aa232c7810f8620743c644378eda103613c88448807103c37b4393807a139a043c087011610da1c6c41909150e2e1cc84170d590b8e250850d0a0e22dc37d40b7816e233455d42d38b4a178c37b82790ee504ce09988d8836311244be864882af169c65a8409122100f601e81b10d0900f60d8858902ae06c401e82950dd100f62d281b1007a0ff40ab837b05c500f60ab838b0a3615e416986b70b061644360863d007a1c8c1c6403d8ad600f40fa8275134625321c5c38b071b06c4374438b871a055c1c581b105a609444d4886b0c620ff434484b90b4a114c1c9438d83620b4c1c6840313fe21aa201c38d03621694401438d83620b4c1c6886b07fa1694483840312310e4e4718907128e) (q (ReplayFast.packedGroup 6 0x21e00a8515088216542188315010e168c2b0817b05161f8c05081fc810f005418a84310a2a098c0bd828b0fc6028411684410b2a25bc15940158882021c00a84410b2a14543008432802b005401141fd8a2a08a41168a6f03fa1ff2171c17b05d50b762508025036606d417d831d00650b563b082d90ead0afe223811885331dfc3e2879100f606943c5428189221ba211ac36b136d083e143820e81cb047c01c804481ab2a742f283aa8113086c06a405f8c061ac2007c25d1135002e2cd851b0016003c26082230691003e0058165090e0cd42b7856b0ac615b428d823b057e237c4f087f3045a165c2c985cf115e017404485950652084c00780a112ae25341a680e703be08cc258896101b61f7c4aa895d05322644140400b8ca6166c28d84c1069202840b282d50a3616542c9859b09820cfc60e8487066a0b74379800b0c5a08d452089ed147a286c26480e500bd08d611a86f285bb16542c9824706f108d62ca85930b36130419f8c1d1282121c19a83290c2215cc11a42d58a36166c26085950b26033416a802f0a460cfa16ac51b0b36130435780090761059622785790152146c0b242a78d7618c43448cab13fa1fac501429f8c220eca0a6c14d0dc1097e12589a903521162128c4b5048b19fc1db423f889213944698326847715e426185990aed08de2c38878834313541228cd4831f1d34084885e810b1f7c04282dc8283107c233412384a21f4a03dc07b149102d646981b680f701ec522849b0fa501ee3e08a45101101a6060849b00d100ae500895b13f601ec11f400d8b66302c60b4009804200ac01885970b26002410e81230342150411b88af00ba05044ab8c5b041e020c4a6892306b6085c0c78211189a084c00687df12ba039c1ab85b0801b084c4918961016a130430f8951004e183400688a8846f16642ef86f08343164c2cb853b004208740d088af12c208ec02e81230b26165c018894d0282255c10783591246085c073818f09e231341098362828316542c98021005e00c40a041a180621fe20a0cc1d028215ca091c021043a06844638123054e25842a2894c8247164c2cb853b115e15ac2b185930b2e00c44b08123098a137c16a85ad041e253411b89228343097c01085970342105210ec59718b22ff20d0c5950b2e22c401387570342087212fc5970042097c64e8027043a165c43e859704be009c4cb813d0eb108762c989e100522ff42708cf48397096c0e686b51351054e0d4821c81fb00f4464406b804e138459e85130af2121c07d81cb01fa12840cf86c914460a7c17180cf019a054c0a88967184a095c2c6806b07e5072e25d83c902a600bc0a8815501721bac1e681cb00450f3628982010451054e192831f090a054a1e4cc4d02d6193418f43b1836a06cc01940d9831603640ef889c875f1fb43d2882e870f15e41c343ad89a632ba1d5c34d06561aca121c01d04850e7e3ed83cc870f14645f74371953e0be42d5436186d611e21aeca390ee90d0e42e82f905fe2f8219ec51b094a06cc261432f8daa00f209fc445083604fc3ed82c107910c5e2bc81c880cf128428980c5095e130c0178066862732943aa4309822200f2178c5410dd10ba61b083708327064c45e42cd8eda211408488fc850b0c1c59a42518fde042439f423f96aa29fc5ac81fb16a508665b38a8483f30e1c200871a834304f443d414389de251204fc515013e0c4a08bc6110691006e00d802b059e1aba065c0cb019a14fa08ac11500650276060809d02860ec40a180c1052a045a0c1c2e906ce346a08bc1430182197404e844f022e127404a816d1022027c24981a10a42051425481828343030404e844f0286045c408829110b2113c08b849d02da0cf41cf80568287030404e81430152113c0b789f91a1d050e0a18284830f158c2f641838a6e060a04ac1150129060e2878c870a0207e418b4143818202740a180a90a3a060c68d8313089e02a40b7851d0862302a0c1c44f01521474619816f12fa2fdc0c381a1146e060a0a1c0c11116050c10c81430bcd086616686c3065e09420d0c17b052208fc1238c868287030404e84ad07aa1b641fe821903420b34361869918820cbc0a180a5075633bc63287dc859b16442c183090fb1086605482dd0e890686060809d07aa0ff42dc85910d86145422784ad028621243be83d082870f5428a8bf518661b642278481028605ec4c788bb08e22754273414399ba31640a18a0b02ee08643aa409d813a1ba40d083fd06f603020d0c09d03421ba2108c0310dc50686256820b013a08442d281a10c1e0e4c4f94211813a179a0ffcca9082632520bcc1771a35027606084ad013a15ec226811904160acc11e82ab030624da04ec1ff013a05e423f409d859a030408c84ad045611244698327013a1d143ef8d1a83ff12b406082cd045604640ff82f10e8a14bc39e821108fd0bc628b8c5904021c4a0ffc2b30b2608ac224803911a6157c2ae89d7064e14a401884ab03fe027429882f102860c7a166c4ad041706e408c40c18416030416685a711e62a4c3df42cd88fe030606088f5059a082c1a1870f07f60d741e2434388fe0b3616683430416218454987ac859b0d0c10583ad059a1d3a1d6c3ad06bb096c2c18497125e09e431b86310d3a0ebc2de42cd95261cda105c0c104161474166844b06ba) (ReplayFast.packedGroup 6 0x78c5a940cf84b61c9205bc4950fca06b467e409b835a09bc0c882450c71025e30c803c807f0b4401f40538afe014a002c1e30009024664e80151969023e00a87b68107203c436407580ea24e2040c4c10676139203ac4e100ea210404081a7004e1d2c398825b0c6609d2040c075065e1daa03ac841126221bc03a870f00e624bc3ca8631039a16fa03ac25b0612069c3198275039a1efa039c1810e1d01ae14d81dd1379017e183813d195218dc31886390d4a1a2465585f917da10a450181630aa20e541cb81ed03de024404784f306be17da02cc4a10a1a23e404b831f019e02f40668312807f0b7400c403b91461d8201bc6ed007900a622383ea8047277c62a8226802b15e4289864b002a026c01d802700461dc4424890503022312011c0230076026c2708037005200f40d3803f104a211c41e8835105615fc15a81ce807f09e4480857f0b221b0c620873310c100de03980368053026c013875f004e008c01d803d098200a404d8075002a00fc33e86690eb601643ac8765060e0cc417c880d052d00fe01f875b00b30ad43ac403f8bba00fa01dc02909c201cc2e28142806f0ff42474029806e00a403985c5075900de0398023002a00dc1a5832311fd00de2708037128a026c03a8073004600540148059091e00ec04188970c7e017c3ae806b0b6a04bc09a81e30466073454c81d5150d01ae27081a1018a22e202fc4c111ce22e405b403b80ea01640118513002a071401b84e10a8211cc5ed8ae5173e03ac02f8bdd179613040f18233177a1bbc01d866480bf07745e9805f0101016602c8aaf01c62b5a02cc0df01ba2e6a01bc0d700d60164011803d098201cc289854108e6346c06a81250a9203840d080fd17ba2f5c5e3808303c608cc01b8c7f1662084c3bd40fd81c20494075ca9d05fe173206acbe101aa2f8a06bc023002a2032035c023002a144c0e2807300ea01ac5728023007a130456d8ae9155e144c2a0847315ae038c2a4832b03420e04563866f00ba08cc664409b80e6108203ac07300e9021e26082af076101de343854880e7138400a8513046a1522011c0270db2111c00a85130af2008c270864b0b46061c2b6856b0ade002c11d8073010d01a60c788168047111c00a85130af2168c005802280cf002c03840538b0a246a012c4a30985005600a8579088e198a00ac067002a011c026809b05a200a4075819b08c201a200ac02509c2128429482ef00ce00f400f8513117a25142618049004e01dc2a4804f00a60b44075801502ea066a00ac15f002a16aa04dc067036a128428984c3009e08b2033c06717fa009404d868f026e1b9a04dc06700eb04dc24740678136009c29e85130a92019c27084a10a520b4407e80750cea03fc075848d033610f40ba80d7007a03143cb8757117a057a07fc0eb0fbd03f62c9851307bd026e03385790b2600e401288ad0a2603f40d3809b18c203fc081875910fa2294345882482071d5c43d8823183622c207fc5130af2164c63080fd034e00e401288ad094214a4129828f04b211c424783fd114a1d6413688248137164c2bc843d0e0d019e2508513062e1124222809b0986019c00c822d18b20cea033c5130a920b4429e806701d60a3c0cd409b8a260c5c2a48025087a112427084a10a520bbc16884c10eba174c073809b0a7a03ac034819a81af3134660827a80d31284294828f00d1026e2708025094214a417784c10eba144c0c985b5046615042398213030a18ac12a40778e6a0b5405b406b95d20d5c572402b827a0a9a012c5790a2600ac2be84a10a5200940358077063e008404b80ad079901de2bc86e480d713840128b3d094214a42bc8513005615f405d80b90a9213f42d7831f0d9201ac078802f012e130c1c88259038e0f340d3811f083204e4037811d00ee25144118853046e09da03bc56510aa09dc4124025885e0b4401287e1033501d600e802f02d612ba012c57905a2128401585130afa272c2838207004a14f4075807501a60f4c2a084730ea60a0c3dd8131025a04dc03b8103091e330401983ed007a0a4c3ba85ab021e0d3c17b838317f60b6a03ac567074601dc126406991f2313418f402b890217142318290802b25143d782d90f2d001e00a80070a2a110435481b88047145426084e114de01344614007888214543548006801b18743e1880b03522112003c4410a2a00ac006800700460c6423e80651a4d001e28a8441068a0cfc027802b002a003403480170a92021c26a84c5033a034c15886090b2a15042d1809b00ea06245218a2d143225941aa81e105f2001c07f407580ea285450f895f042a0be40c6407583be062c119807503a1026e4ad8a01141207ec4fd400d8a2a110418d8627065a075c4dd8505029a052c2b8819b0866026c00640878a2a201400b406982921b44032c561051500ae2ca854f08821454043831b002a07f42d185610796007c01682030be205ec2c7811b062a035c18c854104560f3c2eb83d5098a134c1fe81370056019403d8069081a0eba115c3cf0ac20f2c00f802d0236035c2a085d7098a134c1678a6f0c1200ac03d806908ed07f62188022810f145404384411a4d021e2af828713e1005628a8441002a021c49081fd045a089c05083770a9107f60438515088216544b7801503fa088c2d941fd8456145411480a105e9)))) (q (q (ReplayFast.packedGroup 6 0x131426a8995141a036451240418812018a00dc0110b3e15ec0488137026226b424880ca802300440488303002202440b9859d0a920bdc17e896d033a25a2008c091003625d403e896d00220bcc4b4401181ae15e42bd801b002201542bc859d01ea256a008c4c50af215ec4b281730b3a013c2ea8549059e25c426a80e1069a08444af801112b5006e02085790af6006c1b3807700fa291c52982c910020a744468329132a199c02d8089141901f602081730b3a0f841d6854880ef0bfc048401b8122006c17f80910af215ec164807e8037024400d82ff00fe024200dc0ed14b628fc2bd85790b3a167c00d804102e6152403b841d07a60f944e1807d068a295c027834d059e00c42f481ef143d01f60b9859d0a9201f4020407782e616742a4857b0af2167c00d804100ee295c03ec5d501fd01de020847302e616742a48a3f01be15e42bd82430b3e006c1948541060a0d34603807d0ce619c41498c9713120c34187841f09da1f7c0bd8077013e05441e983e513b203cc4e1405b89b603ea020c04100b6254c088812f12e9010604881730b3a152402d810b008204442ac855f05fe046c0ce812f07e1046e52983e900fd01060208091033a0bfc4df410b822205cc2ce85490b3e15ec1d6810b023625d2085c0910b3e15ec085811b891a107203fca5105f225a202dc11d02e616742a4857900b60104032c4d309cd016e0b9859d0a92147c2bc811b034e06e4159805b0f62051c1128579122620dc2cf859d0abe245c03f88a10d26220c18281e900ca0a3c219822902a202a40b441478af2027448a405b82e616742a485790236084438181b90426068408885410af6016c4bc8a4b14ba289c11982f9069e078c0fd862f028e131c0a583d70f55051e2bc857b0b02164436186990f5a0ccc3e1405b80b60f640b98541147e25b450f80e106a208cc0f181de823705cc2ce85490af2046c0a380fb09aa077426e8227001a283c1ec8a08828f15e40a384e6829715e43e141478b3a15242bc852d01221f0c2bd81470f5607e43e241478af61eb439687c6823705cc2ce854901ae135407d87b08223167c2ac857b0abe0ff42448111023a0fd41ff40e181c2039c4b241118b3e0ff424480fd12a60444095894e822315ec03183d307fd03f6181809081f703ec07e895b03c627ea07ec1e50e5d03ee4b28a0103c2286207ac22d001903b617c809081b70ae404840d78af2139a048c091117e0274464409181222322069c2610d79032e207870e815b0f0420e408f81ea05ba040c667029501d621f839b189a05ac07e814f051101ae06b8762807f044420e4019920629d400f80ad0311002e3a284e1001615e41208019039225bc0658c7a803300fc260802709c2146c04088050032316201fc51b001613840a38241004e00fc67280150af20cf4035813702621844272820d068206d42d1839f08a101ae047851b001613840a3824103ba005403a803f0a8215e4109806b195e036c1b480090a7e080415483e70c52274c02e80e704660dbc0eb406b8a82084c2da875d00ba039c1198271068604940eb402f8c221392005c01500ea00fc28d8213137a08a430884e100d6009c260800b0dd6034c60b8805134a1c143db85410eba16d41a1823300ba075c22b80c08017138428d82290af2002c63a85a30a920ce44d280cb09fe00ba043c8f310f100be01f851b0af208a4005854909c2168c19c89a50196009c0178151137a3394043824701e100be28d85790452002c2a48015007e13842d18339134a032c4de84c10976009c0358611005e03b408d8247052226dc131834b051603ec4b385770b1a0f4c3db86770eba16d42e9823302f900fe0df851b0af216541d28659031e22a427080b9007e20120c7c7450a3606fc11e8015046e138427282350c2215c41d083a9098617f40c742378e8a33940da81b30d22138411ac9f90a3615e42ca83a50cb208d421d8147828e13f44db4235846a05ec01fc03f052107d603c81f513b900961608024845704d4037420388fe195c21b41ff9882113c32281fe80cf111c03340b58e4605b449280b483fb14641ce418f91de174202fc18f00bd00460c7801082fb063c0be41ef831e15320f6c18f0eed077e0c78c7e83af063c2d840e38df6038a0eac6d90fbe0f3a0d2c1a9034907464368865080a214a0e5c09d10e1043e04e864681d706a407540e98c22043a060c8b31256030404e891e818324ac06080e90d86310443481cb034e1ccc41e41cb90d21ee449580c101d21b0c620803d107a26a43ff81650eca09e408888f082270b140898036818324ac2078411081223c448e890d187603040e541cf89fa0d020e5c91f002a0b7a0d8c2a5055a137a07ecc4d02d603f20bcc44902de05e40d841c7815225ca0d5c50b19c225140cdc52d0a91064e0d48820832320a43a380930fa5063e0c9818f002a0644395418f831e1caa0c9c72b0b4a1c9a0c8c5a70e39063e04e871e831b027423b418b905a089a0c4ccc50459061628185ef0a0d06062a5891a82bf1bf461140d781ae1daa0abc1cd179d05360d5881c82970b24167804f0d8d050e2c381ca823f0aec13586370c721a74128411b81b61d12087c22d008e0af2081c4010e7103f619082a281d7092c37a40e386a613aa06ec8ed0ece055a06bc4550ec9035638489b503ca) (q (ReplayFast.packedGroup 6 0x15041098c8b0a86008c3088523129a22bc4ab823300ba0c2c07381d6803308f406080f30016145c2a4824704e2139c29684d30a66006403b80731362002464585d902e50066138844b01d204a405c828f003104a6225809102f2051c1a183c1078e09fc094813882f30e6420b86da82e718442354007800e2a520b8c007127d05a600387bc82cf001c0c84165800e06aa0b0c0070d7d01a6003806882bb001c0e84159800e0602041c007010500ee003803a8247001c0914151800e0a620a7c0071289052e003879c828f001c4f3413f800e23aa099c007034504c60038c02825b001c394411d800e217a08dc0070f95046600387ee8227001c4a54111800e2392087c00711250436003891a8217001c49c4103800e242207fc00710a103ee00387d681ef001c3a840dd800e1dd2064c0070fa50296003874c80db222c052406b800e148433d893e80b3001c4a44057800e21e201ec007102900de003884c8027111c06440118c22011c6634007800e004c27440078022001a00dc44700e9004627086e901220164008850d09c2164c03540118022004c37440118036001c01b82c501ba024400d8007006e016401e84470a32005402b8bf5014e00440988c4d198216bc20c838d030e248c4ac887300da103c4ab84f11209037601b803d0036111c003851901ba015c0538011026206dc4ac8925141500f600d8067000d006e003803d01ee006c01c8007002a0ef207bc0370892001c01e88d301ee12fc03a8073038202be62c80ae81ef1124099837a806f001c00a809100b200da07ac6dd018103ce031845a815300e4374408f821a0302038c2b50121018e01c85970b2616642ca859b0182018c36a82270a8627e40f8832302da04c423540638b3616542c98597007205642a18c55011e07c405482230646018c3da894d115e25744ab80e70fea01746648cce80c7166c469821c80730a5403880630072028e0038406807301c414a8063059200e4275407181220a54224851b00e205940df807502f2028c308800905962fe42b98419030500e601c823f0c222542078c6390cfe040c04840e58a2a01ca065c5170195038628e844700e502d655c821515a1004600880b481bf00440c540d98022039206bc0110c95032e00889828193004433140a780221c8a04fc0110f9900e60088038813b00440b340978022155a04ac01103910226008860a80ff00442e3407d802215f203dc01103e501e600880f680ef004415540758022349a039c0110b4501be008857680d70044391803680b70b0c1be8091185a258c11540598026284202bc007007a015c089800700ae004c048803d0b4a178c37b867b0c1e103c448859103fe1b0a02bc007007a004c02b809708ea0fbc1fe81050aca16443618c410b4a178c67c887680af004c1de403788060b4a009c0070122005400980270cda01cc1e240298882030200bc06f0121004e00385130122005c01384e10052128401b8c4d0982273c0098057058e1a546608197030a22542e484170b19015e008877b0982313425082d109c2144c00a86dd030a01646608205008e01bc20b8d270b1a119c1dd834304ae0dc40354013800e00a42708017094200dc62689cf0982069c2b280270a260054048844b0026045c1be858d00b629cc02b83fd070a16443618c410c8601d46618347060a01dc2d388410e661d2a03bc0c1085604ec0ae4075802a119c06089a5060a0d0c10c85d300d6056c215405b802205ac62682d10b26059c1df806e8053001c00b802700ee00a42258001019207f2014c007002e009c2898015012200f46738c4d0982016c060802907fa104406e8841149e0e2c0828195032e08e444388d50e321dac02f89328053001c00b803d183e001c00a84e10aca00f40d38203051a001c00a84e10aca00f40d38203051e00440038017004e00f40b5851300b601dc03c877b038213046268ce700ea00a42ba819704ca059c0e98d2680ef001c2708513100901d62b4802880b7004421f8d2700e900a60a880f0802f002c003c07d002e02740488007019616bc4424007802e027403d807700b6072c2c1810f000e34b416686ce802f063403b898f00ee01ec04e807d0052221416684470182027408785150db2114c3478017060a1da447e407d80ee23d40c6407b802201dc2278095005206e408785150b46087400687f280ef082c014c09d00521c2a031c011089214740e385c70152219c0538925037a08b2014c029013a191c008873b1276112466e85170c9600e42be80c118b2023c2a181d506460a7c46d40298022016c04e809100ee24ec32385170c960304014811911b607140d3830700c60f7c4ab8c5b00f100a600885170c9603043b680290aae222409e89e1026e0f5203bc01100b6027404883931066111c15f81a700c71db447e88db081e093a02dc09d1089015615b809080930044170404186ea0242014c0110051006e0da81b30a360f7c1ee813e802300442ce854902e50046008859d0082237c00d40419556004200dc0110c220044098812d026e024400d859f0af605c4020804900aa27944c38a0d02c223ec0314055803615e403d4049933e269c10d80028083024400885790ab215ec2af88090fde048c15c89ad1356100402486cd07ee1fda00dc01b012201040088579026e291c27386111556) (ReplayFast.packedGroup 6 0xde01480ef067d001e0328597000e00f42a0805706ba1ba467c86370c4201f402c82e519f218dc34e854104be0b5c01b838702e101f62a086e9002601e608880eb05c9001e032800b001e16a4003401d803a040a032c597001603243a488350bc619b400a800f012e008441581490bfe19f434e86690c0e0c1c0a3805880ab13840b8800d01b612da010c0850041002e508800b02e21d9c032800b000a1d9c0b8801913d61c5c03b807900b1006600c805510dd01e600584e70a16066a02ac055003221040a6880680ef19b40178d0a80cb19b437481af00c3001447b403580c20292005c03500fa00d467b851309c2127c20b800b00ca130447b808713b6053c0e6866d035226a431b861503ce03f45d5406591a200d603280350982184a032c0650256105c01a85130732009427081870c35019620b8281006b04ac1e1846901160f1c2d084c308960284222859b073213a42c5837f00ee0fd403c809d06220b9c01a80bf00c9022e1e385a109860284226800b01161a54016c02d18460a3c4fa408b878e1684261844d0896002c0d380a1088a041433688f713d619ac13780930c7217e40b1813d021d01f667b86e880cb0494050806480bf003c02f809080db0124286804a80d326640d4826f0dee26e4318404b8096165c05386e88097009c024c06d009605c405a8069009200e40bf86970a16027c057810b00ae096c03e8305099e053c05b89da80fb270434689db0c6a22aa034c04b0cd9012601c804b02fe139c374858b094e142c02482a1099e14b404f89df03621b5c03484bc80db1ba4025c83b00da022c2248095051e138c253804b0ad209843fc8d1b06c2049a025c07d00d601b4224809509c6129c045828f0096346c093842306d60a1c28440338066081c409850701330d9436b404b8892165c0398d1b04fa0a2c2cb803900da022c06984f902f611240b6804b1a2a124405e812701f20f8c037408b8892037c04f809901a6022c13e828b09f60304068811504e5022e06f80d3089202642ba82630182022c025803280db05c401c806c80d700e4287806a816b00e44e380b50892165c05380390a2602540368170816b00e447b40af80fa1c3a04fc597019601ca04cc0d701d2030201cc039000a1ba2048c081010a01ca034c0cd017a030c174406181f6024c42b404f805e09a201bc9c70126044200ec03702120372007c767003a013c084800f0ded013e00785e2803b0074007835c804303841c6400f8ece00742398541002a00140b8800d024606e400783d50592028c5db84b70d42188c31d80690e661d2441a81671056041c1108b1f043e0244421861103d202d2007c41907fa0054002801d0ece048c0068171001e025c0518069029a12dc41a847b1071003e0078021003a121c082855b06b9003e00a8021003a121c3b38105000a05c42ad81230b2601642cb80f7001e1d22010c611003a121c35c87b502b6037200ec449091a041400e80bd01760dec224816d08320b8a00ec105003a0dec224816d0ece04ec20c89f9007233743ef80e308a600840738133006e00f402b84270d1a24d44cc402180b21cf401b803d021e06944cc401d8892025400a8039020a25cc0b68d1b00c2025c06c817719ba1d9c1bd83fd003a02bc00f8021009e234c04c820f13a21f7c02c8171013e03fc07080a30306003432f80ed176502be05783fd002a027c0b840af820a25cc01c844902da346c0308097015d007668d8105089205b44b9803900c2025c00e8145015d01860bb80150b3231244ce81bb042e01842a4406382e206b4031800c8217042c22a810c82ab01c438741499056005402a8170828f05c406481650f1902461b6809082730c04048412f85b20242094c40b0121049e20f8470824b107c2364121883e0c9207fc41f188d03ce20f8154818310e406040ef86360302074c31d0181039e22f80c081c3117406040df8292030206bc3a7018103461d480c08197110c06040a1887e0302042c43d018102062ca80c080ff112c0fe40778b160482032c46f19be11b2031c0050bc5017667c882a8063037443a852a805f097412d80fe804715542ff84b50d02154c38a401986e60242008c11b022200dc1188102800b3394002801101c2322c05081d48023002c00480a3000a00e428b80d70a92091c00c80b9002226f4114804d037a0acc0af82908023145c2a4851f001600440b840198a2e152428f800b0012028c002803902e2240c008c1e903ee089402c4005800a145c011800b0012018c03f82c9019600440488549085a006404284e7083a04d4097852d09a60f4c10c8677038a1d742da834301de039c119812503d900160088009001605c428b800501460b244a8807308a2152400c851f09ce107429684d10742016445380de800b00440058517005e001400c402f8012002c28b808100620084108881b064e2a9c19d854900ee17ca002c0110122002c0b880050572002438740118016145c008802e800b002420e83d30122002c0b88ce50a2e084c4a880730882030402e83390142152428f84e7098a14d426784d309aa14cc06880590eba16d41478127181a001411980e7136219dc18586df1545017628b895100e61104005822909ca08442a48341039e17ea00cc54900ca005a004c23d003211144bf809500ee016400480c10a2e))) (q (ReplayFast.packedGroup 5 0x1400a84c101ea3134013800102421dec007c0590006002c0a0810b00920a144f5400780ea00b405040059422000e00285e10005001600282f1000500160028131001e001c0888387002605c402c8497045e046a003c0410005001600180050a82001c08186e906ba00744e386bb0c6e188403c8447004604341c684530b960382003c0030a821bdc00280030a821ba41ae86bb133218dc34e80070026019c02c817100c633ba003c0030a821ba4002801d025a0d74088801102e2146c048805f00560162002c0030a8202a400185410dd20b944e3800f089206a4125826f0c6e18840c98221011a05bc0ba807b000a04fc2868013002205c2002c13b00061504374800f00da01ac06f805900d20442001c01f0072000c010802f0226001447b89db115618dc318869d1956001c02c802702ca05c2003c021005e031c08740038072044c0028003020a04d419b801f11ee1c3c00389db152227ac02481a916262c8c118848302e2031427081d901062c7200fc0390cd9000e01c89ef0006001e0898005007219b428a8007005201d402786390cfe18c4655802f0cd61c3c47b89db0352007c1da83b904da154415880db02e200dc27080590062053c292810f0a4e054c0f5805704921b7c0a1401f807221d2003c113007219b43878005010e01f401e4003800e012c0898005007219b40248003008a1dec0ac8087019e070c06a89da800f00e44f78113000a001c01c8113000a23dc38789eb0092000c68680b301621dec00f80bb041201c44c5404b807227ba024c8f70cd6024c4f540398226005402580490071012e0898015000a06e4006800f0072112402580e507aa04d44d0404b8072044c2248095002a00140dc800d001e012c4d0897302da011409d81511a360354080808909b2076a025c039026a0dea01cc113002a00140dc800d001e00e428a844700962684039404b826a0f5201cc113002a00140dc800d02e2003c05182c916ae2a4458f816102ce026c0a5403180b218dc352813f09e9008e00780f119510086036803902fd006e00284e8800f001c025806d02fe168432a4007800e00c40108515003500860038031002a05c4032800b001e00840118857119e01741c486370c621a745508055029d008e007801502e2002c011811904621e02011c00f02e2002c0d7808504b6047415d8022810b05c40d7800f0016047c081403180161c3c04280650016021c12d88f713b627ac0d4815500610216032800b0b2e001c04380e50052007401e85c100fb04a44f1403d8ed61c3c1c48cf913c61e2431b861501b618940948169027205c40d481e709c2020a003c0070225) (q (ReplayFast.packedGroup 4 0x1e0018009000e05c400c89ea800f138400040058006002c08640018036000409a84e7000a0054001800f19ce0004013801d0a261a54003819500a205ac3fd800b189a0bb400b81f5017602e405e889f0a9230c429f808f0022066200bc4c1002d007627380030586001428980010896045c02d8002801f139c00280150006002c007803f0c31003e00284e70006009c0058513004a0bb40008015029e2a44086812f11ee276c33681a900922c82000c00309ce00142898001010202840394001800200142738003001e00744c989dc803b003c001800b09ce001400a81410216144c000802505da11d40138d0d13b6053c001800b093e007459b8b2b039a057200ec003001600ec01a812f02ad003e001800b09ce001400a81410216144c00780ad026e2574039400f8006139c00280150a2600040128475004e067c09089f7001d000600284e70006144c00a814f0016069c6268ce702d6130425d82ed01ea00042c9801d0e2e01d4019858d008e005c33680030016042c02983fd077601bc12c82670c621a0c086812f07b50076000800309ce001426080f5189a12ec0b5802701e623e40088a590aea0074643853100fe01344e680aa803b06544b540138006002c08584250d1a18d401788ab13b5004604c86d70086266a000c00309ce) (ReplayFast.packedGroup 1 0x187670dd201840008003000e1c5c0048059099e0c140778005071e004c336400980060024000800709c200340b8871700ed))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22559 : (runProg 6 (evenMask 217) (s22559,get4 s22559 0) p22559).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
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
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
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
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3077 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4669 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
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
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  intro h15 h40 h63 h64 h76 h80 h84 h88 h94 h96 h100 h104 h116 h127
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u32 := (R u96 Z1606 96)
  have u52 := (R u116 Z2666 116)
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
  have u95 := (R (R u96 (R (R (R Z1656 u80 80) u88 88) u94 94) 96) u128 128)
  have u92 := (R (R u96 (R (R (R Z1658 u80 80) u88 88) u94 94) 96) u128 128)
  have u28 := (R u92 Z1394 92)
  have u91 := (R u96 (R u92 (R u76 Z1426 76) 92) 96)
  have u90 := (R u96 (R u92 (R u76 Z1432 76) 92) 96)
  have u124 := (R u96 (R u92 (R u76 Z1439 76) 92) 96)
  have u31 := (R u95 Z1553 95)
  have good : Claims4 f s22559 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z5292,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1058,(R Z6358 u88 88),Z1058,Z1058⟩,Z2244,Z3471⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5550 u63 63) u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1472 u30 30) u61 61),Z6735,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,(R u40 Z2472 40),Z3715⟩,⟨⟨(R u65 Z431 65),(R (R Z5782 u63 63) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1833,Z6897,Z1833,Z1833⟩,Z2766,Z4526⟩,⟨⟨(R (R (R Z781 u12 12) u15 15) u32 32),Z6032,(R (R (R Z781 u12 12) u15 15) u32 32),(R (R (R Z781 u12 12) u15 15) u32 32)⟩,⟨(R u40 Z2054 40),(R Z7293 u80 80),(R u40 Z2054 40),(R u40 Z2054 40)⟩,(R u57 Z3021 57),(R (R (R Z5072 u63 63) u84 84) u127 127)⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z5356 u90 90) u100 100),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1102 u30 30) u54 54),Z6424,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,Z2308,Z3531⟩,⟨⟨Z289,(R Z5669 u100 100),Z289,Z289⟩,⟨(R u65 Z1694 65),Z6766,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u121 Z2538 121),Z3783⟩,⟨⟨(R (R Z515 u12 12) u15 15),(R (R Z5831 u63 63) u127 127),(R (R Z515 u12 12) u15 15),(R (R Z515 u12 12) u15 15)⟩,⟨Z1920,Z6952,Z1920,Z1920⟩,Z2826,(R (R Z4707 u63 63) u127 127)⟩,⟨⟨(R u65 Z854 65),Z6116,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u121 Z2121 121),(R Z7470 u80 80),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u126 Z3207 126),(R Z5149 u84 84)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z5402 u63 63) u90 90) u127 127),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u71 Z1171 71),(R Z6508 u88 88),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u126 Z2382 126),Z3575⟩,⟨⟨(R u71 Z325 71),(R (R (R Z5701 u63 63) u100 100) u127 127),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1746,Z6806,Z1746,Z1746⟩,(R u116 Z2602 116),Z3858⟩,⟨⟨(R Z621 u15 15),Z5863,(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R Z1972 u104 104),Z7055,(R Z1972 u104 104),(R Z1972 u104 104)⟩,Z2878,(R (R Z4936 u63 63) u127 127)⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z6204,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z2173,(R Z7581 u88 88),Z2173,Z2173⟩,Z3337,(R (R Z5181 u84 84) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z5472 u63 63) u91 91) u127 127),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u121 Z1279 121),Z6652,(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2431,Z3666⟩,⟨⟨(R u40 (R u7 Z341 7) 40),(R (R Z5749 u63 63) u127 127),(R u40 (R u7 Z341 7) 40),(R u40 (R u7 Z341 7) 40)⟩,⟨Z1791,Z6860,Z1791,Z1791⟩,(R u116 Z2693 116),(R Z4050 u84 84)⟩,⟨⟨Z663,Z5980,Z663,Z663⟩,⟨(R u71 Z2016 71),Z7111,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u121 Z2953 121),(R Z5027 u124 124)⟩,⟨⟨Z973,Z6284,Z973,Z973⟩,⟨Z2220,Z7800,Z2220,Z2220⟩,Z3413,(R Z5248 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z5301 u124 124),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1070,Z6374,Z1070,Z1070⟩,Z2250,Z3498⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5576 u63 63) u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1490,Z6742,Z1490,Z1490⟩,(R (R Z2501 u104 104) u128 128),Z3733⟩,⟨⟨Z459,(R (R (R Z5788 u63 63) u124 124) u127 127),Z459,Z459⟩,⟨Z1883,Z6918,Z1883,Z1883⟩,Z2771,Z4566⟩,⟨⟨Z811,Z6048,Z811,Z811⟩,⟨(R u57 Z2089 57),(R Z7303 u80 80),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u57 Z3034 57),(R (R Z5080 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z5371 u90 90) u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1126 u88 88) u94 94),Z6440,(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,(R (R Z2319 u46 46) u61 61),Z3547⟩,⟨⟨Z293,(R Z5674 u100 100),Z293,Z293⟩,⟨(R u65 Z1701 65),(R Z6780 u80 80),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u121 Z2550 121),Z3805⟩,⟨⟨(R Z545 u91 91),(R (R Z5836 u63 63) u127 127),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1924,Z6967,Z1924,Z1924⟩,Z2848,(R (R (R Z4729 u63 63) u124 124) u127 127)⟩,⟨⟨Z875,(R Z6128 u88 88),Z875,Z875⟩,⟨(R u121 Z2128 121),Z7495,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u64 (R u62 Z3278 62) 64),(R Z5153 u84 84)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z5414 u63 63) u90 90) u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1194,(R Z6520 u88 88),Z1194,Z1194⟩,(R u126 Z2390 126),Z3595⟩,⟨⟨(R u71 Z329 71),(R (R (R (R Z5707 u63 63) u100 100) u124 124) u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1759 u100 100),Z6812,(R Z1759 u100 100),(R Z1759 u100 100)⟩,Z2632,Z3863⟩,⟨⟨Z635,(R (R (R Z5871 u63 63) u124 124) u127 127),Z635,Z635⟩,⟨(R Z1976 u104 104),(R Z7068 u80 80),(R Z1976 u104 104),(R Z1976 u104 104)⟩,(R (R (R Z2928 u88 88) u104 104) u128 128),(R (R (R Z4951 u63 63) u90 90) u127 127)⟩,⟨⟨Z922,Z6224,Z922,Z922⟩,⟨Z2183,Z7608,Z2183,Z2183⟩,Z3355,(R (R (R Z5191 u63 63) u84 84) u127 127)⟩⟩,⟨⟨⟨Z141,(R (R (R Z5487 u63 63) u91 91) u127 127),Z141,Z141⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z6713,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,Z2449,Z3675⟩,⟨⟨(R u71 Z361 71),Z5755,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1813 u100 100),Z6866,(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R (R u116 (R (R Z2717 u84 84) u100 100) 116) u124 124),(R Z4150 u84 84)⟩,⟨⟨Z687,Z5998,Z687,Z687⟩,⟨(R u71 Z2022 71),Z7149,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u121 Z2957 121),(R Z5040 u124 124)⟩,⟨⟨Z1023,(R Z6300 u80 80),Z1023,Z1023⟩,Z2224,Z3425,(R (R Z5267 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5309 u63 63) u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1075,Z6392,Z1075,Z1075⟩,Z2259,Z3505⟩,⟨⟨Z265,(R (R Z5585 u63 63) u127 127),Z265,Z265⟩,⟨(R (R u95 (R Z1605 u91 91) 95) u127 127),Z6750,(R (R u95 (R Z1605 u91 91) 95) u127 127),(R (R u95 (R Z1605 u91 91) 95) u127 127)⟩,(R (R (R Z2506 u80 80) u104 104) u128 128),Z3756⟩,⟨⟨(R u76 Z470 76),(R (R Z5801 u63 63) u127 127),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1895,Z6928,Z1895,Z1895⟩,(R u126 Z2807 126),Z4650⟩,⟨⟨(R u1 Z827 1),Z6076,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u57 Z2097 57),Z7380,(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R (R (R Z3095 u28 28) u52 52) u58 58),(R (R Z5113 u84 84) u124 124)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5377 u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1132 7),Z6462,(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2336,Z3563⟩,⟨⟨Z297,(R (R Z5685 u100 100) u124 124),Z297,Z297⟩,⟨Z1712,(R Z6787 u80 80),Z1712,Z1712⟩,(R (R (R Z2582 u52 52) u54 54) u58 58),Z3824⟩,⟨⟨(R u92 (R u76 Z586 76) 92),(R (R Z5846 u63 63) u127 127),(R u92 (R u76 Z586 76) 92),(R u92 (R u76 Z586 76) 92)⟩,⟨(R (R Z1949 u46 46) u54 54),Z7009,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,Z2855,(R Z4914 u84 84)⟩,⟨⟨Z887,Z6168,Z887,Z887⟩,⟨Z2151,(R Z7518 u88 88),Z2151,Z2151⟩,Z3320,(R (R (R Z5164 u63 63) u84 84) u127 127)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5429 u91 91) u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1203 u32 32),Z6602,(R Z1203 u32 32),(R Z1203 u32 32)⟩,Z2396,Z3635⟩,⟨⟨(R u71 Z333 71),(R Z5723 u124 124),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1763,Z6821,Z1763,Z1763⟩,(R u116 Z2644 116),Z3875⟩,⟨⟨Z647,Z5960,Z647,Z647⟩,⟨(R u40 (R u7 Z1986 7) 40),(R Z7078 u80 80),(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,(R u57 Z2945 57),(R Z4977 u124 124)⟩,⟨⟨Z940,Z6244,Z940,Z940⟩,⟨Z2188,(R Z7636 u88 88),Z2188,Z2188⟩,Z3373,(R Z5202 u90 90)⟩⟩,⟨⟨⟨Z164,(R (R (R Z5498 u63 63) u91 91) u127 127),Z164,Z164⟩,⟨Z1355,Z6718,Z1355,Z1355⟩,(R Z2453 u127 127),Z3690⟩,⟨⟨(R u1 Z392 1),(R (R Z5767 u63 63) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1817,(R Z6886 u80 80),Z1817,Z1817⟩,Z2735,Z4221⟩,⟨⟨(R (R Z704 u80 80) u94 94),Z6006,(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨(R u40 Z2036 40),Z7181,(R u40 Z2036 40),(R u40 Z2036 40)⟩,(R u121 Z2961 121),(R (R Z5053 u63 63) u127 127)⟩,⟨⟨Z1044,(R Z6324 u80 80),Z1044,Z1044⟩,Z2236,Z3441,(R (R Z5276 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R (R Z5326 u63 63) u90 90) u91 91) u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1082,(R Z6406 u88 88),Z1082,Z1082⟩,(R u76 Z2275 76),Z3519⟩,⟨⟨Z284,(R (R (R Z5662 u63 63) u100 100) u127 127),Z284,Z284⟩,⟨(R u1 Z1672 1),Z6757,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u57 Z2518 57),Z3776⟩,⟨⟨(R u76 Z481 76),(R (R Z5815 u63 63) u127 127),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1902,(R Z6939 u80 80),Z1902,Z1902⟩,(R u126 Z2815 126),(R (R Z4669 u63 63) u127 127)⟩,⟨⟨(R u65 Z847 65),Z6100,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u121 Z2112 121),(R Z7427 u80 80),(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u126 Z3197 126),(R (R (R (R Z5137 u63 63) u84 84) u100 100) u127 127)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z5389 u63 63) u90 90) u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u7 Z1145 7),Z6492,(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2346,Z3569⟩,⟨⟨(R u71 Z320 71),(R (R (R Z5692 u63 63) u100 100) u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1726,Z6798,Z1726,Z1726⟩,(R u116 Z2589 116),Z3835⟩,⟨⟨(R (R u76 Z594 76) u80 80),(R (R (R Z5852 u63 63) u124 124) u127 127),(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨Z1959,Z7046,Z1959,Z1959⟩,Z2864,(R Z4921 u90 90)⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z6184,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R (R Z2162 u46 46) u58 58),Z7543,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3324,(R (R (R Z5171 u63 63) u84 84) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5466 u91 91),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1235,Z6632,Z1235,Z1235⟩,(R Z2423 u15 15),Z3649⟩,⟨⟨(R u7 Z337 7),(R Z5741 u124 124),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1773,(R Z6835 u88 88),Z1773,Z1773⟩,(R u116 Z2648 116),Z3935⟩,⟨⟨Z652,(R Z5972 u80 80),Z652,Z652⟩,⟨(R u7 Z1993 7),Z7088,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u121 Z2949 121),(R (R (R Z5001 u63 63) u100 100) u127 127)⟩,⟨⟨(R (R Z967 u84 84) u91 91),Z6266,(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨Z2207,(R Z7708 u88 88),Z2207,Z2207⟩,Z3385,(R (R (R Z5221 u63 63) u91 91) u127 127)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R (R (R (R Z5508 u63 63) u91 91) u124 124) u127 127),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R Z1365 u28 28),Z6731,(R Z1365 u28 28),(R Z1365 u28 28)⟩,Z2461,Z3708⟩,⟨⟨(R u65 Z422 65),(R (R Z5773 u63 63) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u40 Z1825 40),(R Z6890 u88 88),(R u40 Z1825 40),(R u40 Z1825 40)⟩,Z2752,(R Z4490 u100 100)⟩,⟨⟨(R u95 (R u71 Z748 71) 95),Z6018,(R u95 (R u71 Z748 71) 95),(R u95 (R u71 Z748 71) 95)⟩,⟨(R u40 Z2048 40),(R Z7241 u88 88),(R u40 Z2048 40),(R u40 Z2048 40)⟩,(R u126 (R u121 Z2996 121) 126),(R (R Z5061 u84 84) u100 100)⟩,⟨⟨Z1051,(R Z6348 u80 80),Z1051,Z1051⟩,Z2240,Z3456,(R (R Z5284 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5295,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1060,(R Z6360 u88 88),Z1060,Z1060⟩,Z2245,Z3472⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5557 u124 124),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u95 Z1484 95),(R Z6737 u88 88),(R u95 Z1484 95),(R u95 Z1484 95)⟩,(R u64 Z2473 64),Z3716⟩,⟨⟨Z436,(R Z5784 u124 124),Z436,Z436⟩,⟨(R u40 Z1836 40),Z6898,(R u40 Z1836 40),(R u40 Z1836 40)⟩,Z2767,Z4530⟩,⟨⟨(R (R Z782 u15 15) u32 32),Z6040,(R (R Z782 u15 15) u32 32),(R (R Z782 u15 15) u32 32)⟩,⟨(R u40 Z2055 40),(R Z7294 u80 80),(R u40 Z2055 40),(R u40 Z2055 40)⟩,(R u57 Z3022 57),(R (R (R Z5076 u84 84) u90 90) u100 100)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R Z5361 u90 90) u100 100) u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1108,Z6428,Z1108,Z1108⟩,Z2310,Z3534⟩,⟨⟨Z290,(R (R Z5670 u100 100) u124 124),Z290,Z290⟩,⟨(R u65 Z1695 65),Z6771,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u121 Z2541 121),Z3789⟩,⟨⟨(R (R Z518 u12 12) u15 15),Z5832,(R (R Z518 u12 12) u15 15),(R (R Z518 u12 12) u15 15)⟩,⟨Z1921,Z6955,Z1921,Z1921⟩,Z2831,(R Z4722 u124 124)⟩,⟨⟨(R u65 Z856 65),Z6120,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u121 Z2123 121),(R Z7471 u80 80),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R Z5150 u84 84)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5406 u90 90) u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u95 (R u71 Z1172 71) 95),(R Z6510 u88 88),(R u95 (R u71 Z1172 71) 95),(R u95 (R u71 Z1172 71) 95)⟩,(R u126 Z2384 126),Z3589⟩,⟨⟨(R u71 Z326 71),(R (R Z5703 u100 100) u124 124),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1755,(R Z6807 u88 88),Z1755,Z1755⟩,Z2611,Z3859⟩,⟨⟨Z629,(R (R Z5865 u63 63) u127 127),Z629,Z629⟩,⟨(R Z1973 u104 104),Z7060,(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R u64 (R u40 Z2886 40) 64),(R Z4942 u90 90)⟩,⟨⟨Z917,Z6206,Z917,Z917⟩,⟨Z2175,(R Z7582 u88 88),Z2175,Z2175⟩,Z3351,(R (R (R Z5182 u63 63) u84 84) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5474 u91 91),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u121 Z1280 121),Z6664,(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2434,Z3670⟩,⟨⟨(R u7 Z342 7),(R (R Z5751 u63 63) u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1802,Z6862,Z1802,Z1802⟩,(R (R u116 (R Z2714 u84 84) 116) u124 124),Z4094⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5984,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u71 Z2018 71),(R Z7120 u88 88),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u121 Z2954 121),(R (R Z5028 u63 63) u127 127)⟩,⟨⟨Z976,Z6292,Z976,Z976⟩,⟨Z2221,Z7820,Z2221,Z2221⟩,Z3415,(R Z5251 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z5302 u63 63) u127 127),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1072,Z6380,Z1072,Z1072⟩,Z2253,Z3500⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z5578,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1498 u94 94),Z6744,(R Z1498 u94 94),(R Z1498 u94 94)⟩,(R (R Z2503 u80 80) u128 128),Z3735⟩,⟨⟨Z460,(R Z5794 u124 124),Z460,Z460⟩,⟨Z1885,Z6919,Z1885,Z1885⟩,(R u126 Z2800 126),Z4570⟩,⟨⟨(R u1 Z814 1),Z6052,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u57 Z2091 57),Z7325,(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R u121 Z3058 121),(R (R (R Z5086 u84 84) u90 90) u124 124)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z5372 u63 63) u90 90) u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1127 u94 94),Z6448,(R Z1127 u94 94),(R Z1127 u94 94)⟩,(R (R Z2320 u46 46) u61 61),Z3548⟩,⟨⟨Z294,(R (R Z5678 u100 100) u124 124),Z294,Z294⟩,⟨(R u65 Z1703 65),(R (R Z6782 u80 80) u88 88),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u121 Z2551 121),Z3806⟩,⟨⟨(R u92 (R u76 Z575 76) 92),(R (R (R Z5837 u63 63) u124 124) u127 127),(R u92 (R u76 Z575 76) 92),(R u92 (R u76 Z575 76) 92)⟩,⟨(R u40 Z1925 40),Z6968,(R u40 Z1925 40),(R u40 Z1925 40)⟩,(R Z2850 u63 63),(R (R (R Z4731 u63 63) u124 124) u127 127)⟩,⟨⟨Z877,Z6138,Z877,Z877⟩,⟨Z2131,Z7497,Z2131,Z2131⟩,Z3317,(R (R Z5155 u84 84) u124 124)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z5416 u63 63) u90 90) u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1195,(R Z6522 u88 88),Z1195,Z1195⟩,(R u126 Z2391 126),Z3613⟩,⟨⟨(R u71 Z330 71),Z5712,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1760 u100 100),Z6814,(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R Z2635 u52 52),Z3864⟩,⟨⟨Z641,(R (R (R Z5872 u63 63) u124 124) u127 127),Z641,Z641⟩,⟨Z1977,(R Z7069 u80 80),Z1977,Z1977⟩,(R u57 Z2939 57),(R Z4959 u91 91)⟩,⟨⟨Z924,Z6232,Z924,Z924⟩,⟨Z2185,Z7612,Z2185,Z2185⟩,Z3357,(R (R (R (R Z5192 u63 63) u84 84) u124 124) u127 127)⟩⟩,⟨⟨⟨Z157,(R Z5489 u91 91),Z157,Z157⟩,⟨(R (R Z1312 u28 28) u58 58),Z6714,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,(R Z2450 u127 127),Z3677⟩,⟨⟨(R (R (R Z386 u80 80) u88 88) u104 104),(R Z5759 u124 124),(R (R (R Z386 u80 80) u88 88) u104 104),(R (R (R Z386 u80 80) u88 88) u104 104)⟩,⟨(R Z1814 u100 100),Z6878,(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R (R u116 (R (R Z2718 u84 84) u100 100) 116) u124 124),(R Z4162 u84 84)⟩,⟨⟨Z696,Z6000,Z696,Z696⟩,⟨(R u71 Z2023 71),Z7152,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u121 Z2958 121),(R (R Z5041 u63 63) u127 127)⟩,⟨⟨Z1032,(R Z6304 u80 80),Z1032,Z1032⟩,Z2226,Z3427,Z5270⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5311 u63 63) u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1076,Z6400,Z1076,Z1076⟩,(R Z2267 u12 12),Z3506⟩,⟨⟨Z267,(R (R (R Z5586 u63 63) u124 124) u127 127),Z267,Z267⟩,⟨Z1659,Z6751,Z1659,Z1659⟩,Z2507,Z3757⟩,⟨⟨Z473,(R Z5805 u124 124),Z473,Z473⟩,⟨Z1898,(R Z6932 u80 80),Z1898,Z1898⟩,(R u126 Z2809 126),Z4654⟩,⟨⟨(R u65 Z840 65),Z6080,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u57 Z2099 57),(R Z7403 u80 80),(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R u126 (R u121 Z3155 121) 126),(R (R (R Z5114 u63 63) u84 84) u127 127)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5380 u90 90) u124 124),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u7 Z1135 7),Z6468,(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2342,Z3564⟩,⟨⟨Z298,(R (R (R Z5686 u63 63) u100 100) u127 127),Z298,Z298⟩,⟨Z1714,(R Z6789 u80 80),Z1714,Z1714⟩,(R (R Z2584 u52 52) u58 58),Z3825⟩,⟨⟨(R u76 Z587 76),(R (R Z5849 u63 63) u127 127),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1955,Z7019,Z1955,Z1955⟩,Z2857,(R Z4915 u84 84)⟩,⟨⟨Z897,Z6172,Z897,Z897⟩,⟨(R (R Z2157 u46 46) u58 58),Z7539,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3321,(R Z5165 u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z5452 u91 91) u100 100) u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1205,Z6614,Z1205,Z1205⟩,Z2401,Z3642⟩,⟨⟨Z334,(R Z5730 u124 124),Z334,Z334⟩,⟨(R Z1764 u100 100),Z6822,(R Z1764 u100 100),(R Z1764 u100 100)⟩,(R u116 Z2645 116),Z3881⟩,⟨⟨Z649,Z5962,Z649,Z649⟩,⟨(R u40 (R u7 Z1987 7) 40),Z7082,(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,(R u57 Z2946 57),(R (R Z4978 u63 63) u127 127)⟩,⟨⟨Z943,Z6248,Z943,Z943⟩,⟨Z2189,Z7667,Z2189,Z2189⟩,Z3375,(R (R Z5206 u90 90) u124 124)⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R (R Z5502 u63 63) u91 91) u127 127),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1361,Z6723,Z1361,Z1361⟩,Z2454,Z3691⟩,⟨⟨(R u1 Z398 1),Z5768,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u40 Z1819 40),Z6887,(R u40 Z1819 40),(R u40 Z1819 40)⟩,(R (R Z2740 u54 54) u61 61),Z4224⟩,⟨⟨(R u71 Z742 71),Z6008,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u40 Z2041 40),(R Z7195 u80 80),(R u40 Z2041 40),(R u40 Z2041 40)⟩,(R u121 Z2962 121),(R (R Z5055 u63 63) u127 127)⟩,⟨⟨Z1046,(R Z6328 u80 80),Z1046,Z1046⟩,Z2237,Z3443,Z5277⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z5339 u63 63) u90 90) u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1088,(R Z6408 u88 88),Z1088,Z1088⟩,(R u76 Z2281 76),Z3521⟩,⟨⟨Z286,(R Z5663 u100 100),Z286,Z286⟩,⟨Z1680,Z6760,Z1680,Z1680⟩,(R u57 Z2521 57),Z3778⟩,⟨⟨(R Z491 u90 90),(R (R (R Z5816 u63 63) u124 124) u127 127),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1905,(R Z6942 u80 80),Z1905,Z1905⟩,(R u126 Z2816 126),(R (R Z4670 u63 63) u127 127)⟩,⟨⟨(R u65 Z849 65),Z6108,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u121 Z2115 121),(R (R Z7437 u80 80) u88 88),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u126 Z3198 126),(R Z5138 u84 84)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5395 u90 90) u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u7 Z1148 7),(R Z6502 u88 88),(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2347,Z3570⟩,⟨⟨(R u71 Z321 71),(R Z5694 u100 100),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1729,Z6799,Z1729,Z1729⟩,(R u116 Z2590 116),Z3837⟩,⟨⟨Z599,(R (R Z5859 u63 63) u127 127),Z599,Z599⟩,⟨Z1968,Z7049,Z1968,Z1968⟩,(R Z2875 u127 127),Z4929⟩,⟨⟨(R Z913 u84 84),Z6188,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z2163,Z7545,Z2163,Z2163⟩,Z3326,(R Z5172 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5468 u91 91),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u57 Z1239 57),Z6638,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R (R Z2426 u15 15) u63 63),Z3651⟩,⟨⟨(R u40 (R u7 Z338 7) 40),(R (R Z5742 u63 63) u127 127),(R u40 (R u7 Z338 7) 40),(R u40 (R u7 Z338 7) 40)⟩,⟨Z1787,Z6856,Z1787,Z1787⟩,(R u116 Z2649 116),Z3947⟩,⟨⟨Z653,Z5974,Z653,Z653⟩,⟨(R u7 Z1995 7),(R Z7096 u88 88),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u121 Z2950 121),(R (R Z5011 u63 63) u127 127)⟩,⟨⟨(R (R Z968 u84 84) u91 91),Z6268,(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨Z2210,(R Z7712 u88 88),Z2210,Z2210⟩,Z3386,Z5227⟩⟩,⟨⟨⟨Z194,(R (R Z5530 u100 100) u124 124),Z194,Z194⟩,⟨Z1447,Z6732,Z1447,Z1447⟩,(R u64 (R u40 Z2462 40) 64),Z3710⟩,⟨⟨(R u65 Z424 65),(R Z5777 u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1827,Z6893,Z1827,Z1827⟩,Z2755,(R (R (R Z4510 u63 63) u100 100) u127 127)⟩,⟨⟨(R u95 (R u71 Z751 71) 95),Z6020,(R u95 (R u71 Z751 71) 95),(R u95 (R u71 Z751 71) 95)⟩,⟨(R u40 Z2049 40),Z7265,(R u40 Z2049 40),(R u40 Z2049 40)⟩,(R u126 (R u121 Z2997 121) 126),(R Z5063 u84 84)⟩,⟨⟨Z1053,Z6350,Z1053,Z1053⟩,Z2241,Z3458,Z5288⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5296 u124 124),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1064,Z6370,Z1064,Z1064⟩,Z2247,Z3473⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5565 u63 63) u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u95 Z1485 95),Z6740,(R u95 Z1485 95),(R u95 Z1485 95)⟩,(R u64 (R u40 Z2474 40) 64),Z3718⟩,⟨⟨Z440,(R (R Z5785 u63 63) u127 127),Z440,Z440⟩,⟨Z1871,Z6900,Z1871,Z1871⟩,Z2769,Z4534⟩,⟨⟨(R (R (R Z783 u12 12) u15 15) u32 32),(R Z6044 u80 80),(R (R (R Z783 u12 12) u15 15) u32 32),(R (R (R Z783 u12 12) u15 15) u32 32)⟩,⟨Z2083,(R Z7299 u80 80),Z2083,Z2083⟩,(R u57 Z3032 57),(R (R Z5077 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R (R Z5362 u63 63) u90 90) u100 100) u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1121,Z6434,Z1121,Z1121⟩,(R (R Z2316 u46 46) u61 61),Z3545⟩,⟨⟨Z291,(R (R (R Z5671 u63 63) u100 100) u127 127),Z291,Z291⟩,⟨(R u65 Z1698 65),Z6772,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u121 Z2542 121),Z3801⟩,⟨⟨(R u76 Z523 76),(R Z5833 u124 124),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1922,Z6956,Z1922,Z1922⟩,Z2837,(R (R Z4726 u63 63) u127 127)⟩,⟨⟨Z859,Z6124,Z859,Z859⟩,⟨(R u121 Z2125 121),Z7493,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u64 (R u62 Z3275 62) 64),(R Z5151 u84 84)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z5407 u63 63) u90 90) u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u71 Z1174 71),(R Z6512 u88 88),(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u126 Z2386 126),Z3591⟩,⟨⟨(R u71 Z327 71),(R (R (R Z5704 u63 63) u100 100) u127 127),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1757,Z6810,Z1757,Z1757⟩,Z2613,Z3861⟩,⟨⟨Z631,(R (R (R Z5868 u63 63) u124 124) u127 127),Z631,Z631⟩,⟨(R Z1974 u104 104),Z7061,(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R u40 Z2888 40),(R Z4946 u90 90)⟩,⟨⟨Z919,Z6208,Z919,Z919⟩,⟨Z2177,(R Z7584 u88 88),Z2177,Z2177⟩,Z3352,(R (R Z5188 u84 84) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5479 u91 91) u124 124),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1282 u90 90) u91 91),Z6672,(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,Z2438,Z3671⟩,⟨⟨(R u40 (R u7 Z343 7) 40),(R (R (R Z5752 u63 63) u124 124) u127 127),(R u40 (R u7 Z343 7) 40),(R u40 (R u7 Z343 7) 40)⟩,⟨Z1805,Z6863,Z1805,Z1805⟩,(R u116 (R (R Z2715 u84 84) u100 100) 116),(R Z4123 u84 84)⟩,⟨⟨Z683,(R Z5986 u88 88),Z683,Z683⟩,⟨(R u71 Z2019 71),(R Z7121 u88 88),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u121 Z2955 121),(R (R Z5035 u63 63) u127 127)⟩,⟨⟨Z982,(R Z6294 u80 80),Z982,Z982⟩,⟨Z2222,Z7827,Z2222,Z2222⟩,Z3422,(R (R Z5256 u100 100) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5306 u63 63) u127 127),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1073,Z6386,Z1073,Z1073⟩,Z2254,Z3501⟩,⟨⟨Z247,(R (R Z5580 u63 63) u127 127),Z247,Z247⟩,⟨(R u96 (R u95 Z1581 95) 96),Z6745,(R u96 (R u95 Z1581 95) 96),(R u96 (R u95 Z1581 95) 96)⟩,(R (R (R Z2504 u80 80) u104 104) u128 128),Z3737⟩,⟨⟨(R Z462 u12 12),(R (R Z5795 u63 63) u127 127),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1893,Z6924,Z1893,Z1893⟩,(R u126 Z2803 126),Z4594⟩,⟨⟨(R u1 Z817 1),Z6056,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u57 Z2093 57),Z7370,(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R (R (R Z3069 u91 91) u124 124) u127 127),(R (R (R (R Z5087 u63 63) u84 84) u90 90) u127 127)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5375 u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1128 u88 88) u94 94),(R Z6450 u88 88),(R (R Z1128 u88 88) u94 94),(R (R Z1128 u88 88) u94 94)⟩,Z2325,Z3550⟩,⟨⟨Z295,(R (R (R Z5679 u63 63) u100 100) u127 127),Z295,Z295⟩,⟨(R u65 Z1704 65),(R Z6785 u80 80),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2560,Z3821⟩,⟨⟨(R u92 (R u76 Z580 76) 92),(R (R Z5842 u63 63) u127 127),(R u92 (R u76 Z580 76) 92),(R u92 (R u76 Z580 76) 92)⟩,⟨(R u40 Z1928 40),Z6975,(R u40 Z1928 40),(R u40 Z1928 40)⟩,Z2852,(R Z4904 u84 84)⟩,⟨⟨Z879,Z6154,Z879,Z879⟩,⟨Z2136,(R Z7514 u88 88),Z2136,Z2136⟩,Z3318,(R (R (R Z5156 u63 63) u84 84) u127 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R (R Z5417 u63 63) u90 90) u124 124) u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1198,(R Z6524 u88 88),Z1198,Z1198⟩,(R u126 Z2393 126),Z3620⟩,⟨⟨(R u71 Z331 71),(R Z5715 u124 124),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1761 u100 100),Z6815,(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R Z2637 u52 52),Z3866⟩,⟨⟨Z644,Z5956,Z644,Z644⟩,⟨(R u40 (R u7 Z1981 7) 40),(R Z7074 u80 80),(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,(R u57 Z2940 57),(R (R Z4964 u91 91) u124 124)⟩,⟨⟨Z926,(R Z6236 u80 80),Z926,Z926⟩,⟨Z2186,Z7614,Z2186,Z2186⟩,Z3359,(R Z5197 u90 90)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z5492 u91 91) u124 124),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R (R Z1313 u30 30) u58 58),Z6715,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,(R Z2451 u127 127),Z3679⟩,⟨⟨Z387,(R (R Z5760 u63 63) u127 127),Z387,Z387⟩,⟨(R Z1815 u100 100),Z6884,(R Z1815 u100 100),(R Z1815 u100 100)⟩,Z2719,(R Z4171 u84 84)⟩,⟨⟨(R (R Z701 u80 80) u94 94),Z6002,(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨(R u40 Z2031 40),Z7154,(R u40 Z2031 40),(R u40 Z2031 40)⟩,(R u121 Z2959 121),(R (R Z5046 u63 63) u127 127)⟩,⟨⟨Z1038,(R (R Z6308 u80 80) u88 88),Z1038,Z1038⟩,Z2232,Z3428,Z5271⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z5312 u63 63) u124 124) u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1077,Z6402,Z1077,Z1077⟩,Z2269,Z3512⟩,⟨⟨Z269,(R Z5655 u100 100),Z269,Z269⟩,⟨(R u1 Z1663 1),(R Z6753 u88 88),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u57 Z2509 57),Z3763⟩,⟨⟨(R u76 Z477 76),(R (R Z5806 u63 63) u127 127),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1899,(R Z6933 u80 80),Z1899,Z1899⟩,(R u126 Z2812 126),Z4662⟩,⟨⟨(R u65 Z843 65),Z6086,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u57 Z2100 57),(R Z7404 u80 80),(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R u126 (R u121 Z3156 121) 126),(R (R Z5131 u84 84) u100 100)⟩⟩,⟨⟨⟨Z35,(R (R (R Z5381 u63 63) u90 90) u127 127),Z35,Z35⟩,⟨(R u7 Z1139 7),Z6472,(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2344,Z3566⟩,⟨⟨(R (R u7 Z317 7) u15 15),(R Z5690 u100 100),(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨Z1723,(R Z6790 u80 80),Z1723,Z1723⟩,(R (R Z2585 u54 54) u58 58),Z3830⟩,⟨⟨(R u92 (R u76 Z588 76) 92),(R Z5850 u124 124),(R u92 (R u76 Z588 76) 92),(R u92 (R u76 Z588 76) 92)⟩,⟨Z1956,Z7024,Z1956,Z1956⟩,Z2858,(R (R Z4919 u84 84) u124 124)⟩,⟨⟨Z909,(R Z6176 u80 80),Z909,Z909⟩,⟨(R (R Z2159 u46 46) u58 58),Z7540,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3322,(R Z5169 u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R (R Z5453 u63 63) u91 91) u100 100) u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1206 u32 32),Z6626,(R Z1206 u32 32),(R Z1206 u32 32)⟩,Z2402,Z3645⟩,⟨⟨(R u7 Z335 7),(R (R Z5737 u63 63) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1765,(R Z6831 u88 88),Z1765,Z1765⟩,(R u116 Z2646 116),(R Z3903 u84 84)⟩,⟨⟨Z650,Z5964,Z650,Z650⟩,⟨(R u7 Z1990 7),(R Z7084 u88 88),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u57 Z2947 57),(R Z4995 u100 100)⟩,⟨⟨(R (R Z964 u84 84) u91 91),(R Z6252 u88 88),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z2196,Z7669,Z2196,Z2196⟩,Z3382,(R (R (R Z5207 u63 63) u90 90) u127 127)⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R (R Z5505 u63 63) u91 91) u127 127),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R (R Z1363 u28 28) u31 31),Z6724,(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,(R u40 Z2459 40),Z3696⟩,⟨⟨(R u65 Z418 65),Z5771,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1822,Z6888,Z1822,Z1822⟩,(R (R Z2741 u54 54) u61 61),(R Z4469 u100 100)⟩,⟨⟨(R u95 (R u71 Z745 71) 95),Z6014,(R u95 (R u71 Z745 71) 95),(R u95 (R u71 Z745 71) 95)⟩,⟨(R u40 Z2042 40),Z7208,(R u40 Z2042 40),(R u40 Z2042 40)⟩,(R u121 Z2963 121),(R (R (R Z5056 u63 63) u124 124) u127 127)⟩,⟨⟨Z1049,(R Z6338 u80 80),Z1049,Z1049⟩,Z2238,Z3445,Z5278⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5352 u90 90) u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1098 u30 30) u54 54),Z6418,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,(R (R Z2289 u100 100) u124 124),Z3524⟩,⟨⟨Z287,(R Z5665 u100 100),Z287,Z287⟩,⟨(R u65 Z1689 65),Z6761,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u57 Z2524 57),Z3780⟩,⟨⟨Z493,(R (R Z5822 u63 63) u127 127),Z493,Z493⟩,⟨Z1914,Z6946,Z1914,Z1914⟩,(R u126 Z2818 126),(R (R Z4671 u63 63) u127 127)⟩,⟨⟨(R u65 Z851 65),(R Z6112 u80 80),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u121 Z2117 121),(R Z7461 u80 80),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u126 Z3204 126),(R (R Z5146 u84 84) u124 124)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z5396 u63 63) u90 90) u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u71 Z1167 71),(R Z6504 u88 88),(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u126 Z2377 126),Z3572⟩,⟨⟨(R u71 Z322 71),(R (R Z5696 u100 100) u124 124),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1735,Z6802,Z1735,Z1735⟩,(R u116 Z2598 116),Z3839⟩,⟨⟨Z609,(R (R Z5861 u63 63) u127 127),Z609,Z609⟩,⟨Z1969,Z7050,Z1969,Z1969⟩,(R Z2876 u127 127),Z4931⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z6192 u88 88),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z2164,Z7546,Z2164,Z2164⟩,Z3327,(R (R Z5176 u84 84) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5469 u91 91),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u57 Z1242 57),Z6642,(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2428,Z3663⟩,⟨⟨(R u7 Z339 7),(R (R Z5746 u63 63) u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1788,Z6857,Z1788,Z1788⟩,Z2658,Z3963⟩,⟨⟨Z654,Z5976,Z654,Z654⟩,⟨(R u7 Z1996 7),Z7100,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u121 Z2951 121),(R Z5019 u124 124)⟩,⟨⟨(R Z969 u91 91),Z6272,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z2216,Z7797,Z2216,Z2216⟩,Z3388,Z5231⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z5531 u63 63) u100 100) u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R (R Z1469 u30 30) u31 31) u61 61),(R Z6733 u80 80),(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R (R Z1469 u30 30) u31 31) u61 61)⟩,(R u40 Z2463 40),Z3712⟩,⟨⟨(R u65 Z428 65),(R (R Z5778 u63 63) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u40 Z1829 40),Z6894,(R u40 Z1829 40),(R u40 Z1829 40)⟩,Z2761,Z4514⟩,⟨⟨(R (R (R Z779 u12 12) u15 15) u32 32),Z6028,(R (R (R Z779 u12 12) u15 15) u32 32),(R (R (R Z779 u12 12) u15 15) u32 32)⟩,⟨(R u40 Z2052 40),Z7274,(R u40 Z2052 40),(R u40 Z2052 40)⟩,Z3018,(R Z5066 u84 84)⟩,⟨⟨Z1054,Z6352,Z1054,Z1054⟩,Z2242,Z3469,(R Z5290 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5297 u63 63) u127 127),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1067,Z6372,Z1067,Z1067⟩,Z2248,Z3489⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5571 u63 63) u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u95 Z1487 95),Z6741,(R u95 Z1487 95),(R u95 Z1487 95)⟩,Z2481,Z3732⟩,⟨⟨Z458,(R (R Z5787 u63 63) u127 127),Z458,Z458⟩,⟨Z1879,Z6910,Z1879,Z1879⟩,Z2770,Z4542⟩,⟨⟨(R (R Z784 u12 12) u32 32),Z6046,(R (R Z784 u12 12) u32 32),(R (R Z784 u12 12) u32 32)⟩,⟨(R u57 Z2086 57),(R Z7300 u80 80),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u57 Z3033 57),(R (R Z5078 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z5363 u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1124 u88 88) u94 94),Z6438,(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,(R (R Z2318 u46 46) u61 61),Z3546⟩,⟨⟨Z292,(R Z5673 u100 100),Z292,Z292⟩,⟨(R u65 Z1700 65),(R Z6779 u80 80),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u121 Z2544 121),Z3803⟩,⟨⟨(R u76 Z526 76),(R (R Z5834 u63 63) u127 127),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨Z1923,Z6964,Z1923,Z1923⟩,Z2838,(R (R Z4727 u63 63) u127 127)⟩,⟨⟨Z864,(R Z6126 u88 88),Z864,Z864⟩,⟨(R u121 Z2126 121),Z7494,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u64 (R u62 Z3276 62) 64),(R Z5152 u84 84)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z5411 u63 63) u90 90) u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u95 (R u71 Z1175 71) 95),(R Z6518 u88 88),(R u95 (R u71 Z1175 71) 95),(R u95 (R u71 Z1175 71) 95)⟩,(R u126 Z2388 126),Z3593⟩,⟨⟨(R u71 Z328 71),(R (R (R Z5706 u63 63) u100 100) u127 127),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1758,Z6811,Z1758,Z1758⟩,Z2629,Z3862⟩,⟨⟨Z632,(R (R Z5870 u63 63) u127 127),Z632,Z632⟩,⟨Z1975,Z7064,Z1975,Z1975⟩,(R u116 Z2905 116),(R (R Z4950 u90 90) u124 124)⟩,⟨⟨Z921,Z6212,Z921,Z921⟩,⟨Z2180,Z7605,Z2180,Z2180⟩,Z3353,(R (R (R Z5189 u63 63) u84 84) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z5480 u63 63) u91 91) u127 127),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z6708,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,(R Z2448 u127 127),Z3674⟩,⟨⟨(R u40 (R u7 Z344 7) 40),Z5754,(R u40 (R u7 Z344 7) 40),(R u40 (R u7 Z344 7) 40)⟩,⟨Z1808,Z6865,Z1808,Z1808⟩,(R (R u116 (R (R Z2716 u84 84) u100 100) 116) u124 124),(R Z4146 u84 84)⟩,⟨⟨Z685,(R Z5988 u88 88),Z685,Z685⟩,⟨(R u71 Z2021 71),Z7145,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u121 Z2956 121),Z5037⟩,⟨⟨(R (R Z994 u28 28) u52 52),(R Z6296 u80 80),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,Z2223,Z3424,(R (R (R Z5257 u63 63) u100 100) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z5308 u124 124),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1074,Z6390,Z1074,Z1074⟩,Z2256,Z3503⟩,⟨⟨Z262,(R (R Z5583 u63 63) u127 127),Z262,Z262⟩,⟨(R u96 (R u95 Z1582 95) 96),(R Z6749 u80 80),(R u96 (R u95 Z1582 95) 96),(R u96 (R u95 Z1582 95) 96)⟩,(R (R (R Z2505 u80 80) u104 104) u128 128),Z3739⟩,⟨⟨(R Z464 u12 12),(R Z5800 u124 124),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1894,Z6925,Z1894,Z1894⟩,(R u126 Z2806 126),Z4610⟩,⟨⟨(R u1 Z823 1),(R Z6060 u88 88),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u57 Z2095 57),Z7379,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u64 Z3077 64),(R (R (R (R Z5101 u63 63) u84 84) u91 91) u127 127)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5376 u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1129,(R Z6452 u88 88),Z1129,Z1129⟩,Z2334,Z3551⟩,⟨⟨Z296,(R Z5683 u100 100),Z296,Z296⟩,⟨Z1706,(R Z6786 u80 80),Z1706,Z1706⟩,(R (R (R Z2581 u52 52) u54 54) u58 58),Z3823⟩,⟨⟨(R u92 (R u76 Z582 76) 92),(R Z5845 u124 124),(R u92 (R u76 Z582 76) 92),(R u92 (R u76 Z582 76) 92)⟩,⟨(R u40 Z1937 40),(R Z6985 u88 88),(R u40 Z1937 40),(R u40 Z1937 40)⟩,Z2854,(R (R Z4905 u84 84) u90 90)⟩,⟨⟨Z882,Z6160,Z882,Z882⟩,⟨Z2138,(R Z7515 u88 88),Z2138,Z2138⟩,Z3319,(R (R Z5163 u84 84) u124 124)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5425 u91 91),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1201,(R Z6532 u88 88),Z1201,Z1201⟩,(R u126 Z2394 126),Z3627⟩,⟨⟨(R u71 Z332 71),(R (R Z5716 u63 63) u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1762 u100 100),(R Z6818 u88 88),(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R u116 Z2642 116),Z3868⟩,⟨⟨Z646,Z5958,Z646,Z646⟩,⟨(R u40 (R u7 Z1984 7) 40),(R Z7075 u80 80),(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,(R u57 Z2941 57),(R (R (R Z4965 u63 63) u91 91) u127 127)⟩,⟨⟨Z938,Z6240,Z938,Z938⟩,⟨Z2187,Z7615,Z2187,Z2187⟩,Z3372,(R Z5198 u90 90)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R (R Z5493 u63 63) u91 91) u127 127),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z6716 u80 80),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,(R Z2452 u127 127),Z3689⟩,⟨⟨(R u1 Z389 1),(R Z5766 u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1816 u100 100),Z6885,(R Z1816 u100 100),(R Z1816 u100 100)⟩,Z2732,(R (R Z4183 u84 84) u124 124)⟩,⟨⟨(R (R Z702 u80 80) u94 94),Z6004,(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R u40 Z2035 40),Z7155,(R u40 Z2035 40),(R u40 Z2035 40)⟩,(R u121 Z2960 121),(R (R Z5050 u63 63) u127 127)⟩,⟨⟨Z1041,(R Z6318 u80 80),Z1041,Z1041⟩,Z2233,Z3430,(R Z5275 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z5325 u90 90) u91 91) u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1079,Z6404,Z1079,Z1079⟩,(R u76 Z2272 76),Z3517⟩,⟨⟨Z270,(R (R Z5661 u100 100) u124 124),Z270,Z270⟩,⟨(R u1 Z1666 1),Z6756,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u57 Z2512 57),Z3775⟩,⟨⟨(R u76 Z479 76),(R Z5812 u124 124),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1900,(R Z6938 u80 80),Z1900,Z1900⟩,(R u126 Z2813 126),(R Z4666 u124 124)⟩,⟨⟨(R u65 Z845 65),Z6092,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u57 Z2102 57),(R Z7416 u80 80),(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R u126 (R u121 Z3157 121) 126),(R (R (R Z5136 u84 84) u100 100) u124 124)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5388 u90 90) u124 124),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u7 Z1141 7),Z6484,(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2345,Z3568⟩,⟨⟨(R u71 Z319 71),(R (R Z5691 u100 100) u124 124),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1724,(R Z6792 u80 80),Z1724,Z1724⟩,(R (R (R Z2586 u52 52) u54 54) u58 58),Z3833⟩,⟨⟨(R u92 (R u76 Z592 76) 92),(R (R Z5851 u63 63) u127 127),(R u92 (R u76 Z592 76) 92),(R u92 (R u76 Z592 76) 92)⟩,⟨Z1957,Z7031,Z1957,Z1957⟩,Z2863,(R (R (R Z4920 u63 63) u84 84) u127 127)⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z6180,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R Z2161 u46 46) u58 58),Z7542,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3323,(R (R Z5170 u84 84) u124 124)⟩⟩,⟨⟨⟨Z88,(R (R (R Z5463 u63 63) u91 91) u127 127),Z88,Z88⟩,⟨(R Z1207 u32 32),Z6630,(R Z1207 u32 32),(R Z1207 u32 32)⟩,Z2403,Z3647⟩,⟨⟨(R u7 Z336 7),Z5739,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1770,(R Z6832 u88 88),Z1770,Z1770⟩,(R u116 Z2647 116),Z3931⟩,⟨⟨Z651,Z5968,Z651,Z651⟩,⟨(R u7 Z1992 7),Z7087,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z5000 u100 100) u124 124)⟩,⟨⟨(R Z966 u84 84),Z6264,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2198,(R Z7705 u88 88),Z2198,Z2198⟩,Z3384,(R (R Z5220 u91 91) u124 124)⟩⟩,⟨⟨⟨(R u76 Z178 76),(R (R (R Z5507 u63 63) u91 91) u127 127),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R (R Z1364 u28 28) u31 31),Z6728,(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,(R u64 Z2460 64),Z3707⟩,⟨⟨(R u65 Z421 65),(R Z5772 u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u40 Z1823 40),Z6889,(R u40 Z1823 40),(R u40 Z1823 40)⟩,(R (R Z2744 u54 54) u61 61),(R Z4470 u100 100)⟩,⟨⟨(R u71 Z746 71),Z6016,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u40 Z2047 40),Z7220,(R u40 Z2047 40),(R u40 Z2047 40)⟩,(R u121 Z2964 121),(R (R Z5057 u84 84) u90 90)⟩,⟨⟨Z1050,(R Z6340 u80 80),Z1050,Z1050⟩,Z2239,Z3446,(R Z5283 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5353 u90 90) u100 100),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1101 u30 30) u54 54),Z6422,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,Z2295,Z3525⟩,⟨⟨Z288,(R Z5666 u100 100),Z288,Z288⟩,⟨(R u65 Z1692 65),(R Z6764 u80 80),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u121 Z2535 121),Z3782⟩,⟨⟨(R (R Z514 u12 12) u15 15),(R (R Z5827 u63 63) u127 127),(R (R Z514 u12 12) u15 15),(R (R Z514 u12 12) u15 15)⟩,⟨Z1919,Z6951,Z1919,Z1919⟩,Z2825,(R (R Z4691 u63 63) u127 127)⟩,⟨⟨(R u65 Z853 65),Z6114,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u121 Z2119 121),(R Z7468 u80 80),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u126 Z3205 126),(R (R (R Z5147 u63 63) u84 84) u127 127)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5401 u90 90) u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u95 (R u71 Z1169 71) 95),(R Z6506 u88 88),(R u95 (R u71 Z1169 71) 95),(R u95 (R u71 Z1169 71) 95)⟩,(R u126 Z2380 126),Z3574⟩,⟨⟨(R u71 Z324 71),(R (R (R Z5697 u63 63) u100 100) u127 127),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1744,Z6803,Z1744,Z1744⟩,(R u116 Z2599 116),Z3854⟩,⟨⟨(R Z620 u15 15),(R (R (R Z5862 u63 63) u124 124) u127 127),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R Z1971 u104 104),Z7054,(R Z1971 u104 104),(R Z1971 u104 104)⟩,(R Z2877 u127 127),(R Z4935 u124 124)⟩,⟨⟨(R Z915 u90 90),Z6202,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z2166,Z7548,Z2166,Z2166⟩,Z3328,(R (R (R Z5177 u63 63) u84 84) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5471 u91 91) u124 124),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u57 Z1248 57),Z6644,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2429,Z3665⟩,⟨⟨(R u7 Z340 7),(R Z5748 u124 124),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1790,Z6859,Z1790,Z1790⟩,Z2665,(R Z3967 u124 124)⟩,⟨⟨Z657,Z5978,Z657,Z657⟩,⟨(R u7 Z1997 7),Z7110,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u121 Z2952 121),(R (R Z5020 u63 63) u127 127)⟩,⟨⟨Z971,Z6280,Z971,Z971⟩,⟨Z2217,Z7799,Z2217,Z2217⟩,Z3390,(R (R Z5234 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5541 u63 63) u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R (R Z1470 u30 30) u31 31) u61 61),Z6734,(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R (R Z1470 u30 30) u31 31) u61 61)⟩,(R u64 (R u40 Z2471 40) 64),Z3713⟩,⟨⟨(R u65 Z430 65),Z5779,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u40 Z1831 40),Z6895,(R u40 Z1831 40),(R u40 Z1831 40)⟩,Z2764,Z4518⟩,⟨⟨(R (R Z780 u12 12) u15 15),Z6030,(R (R Z780 u12 12) u15 15),(R (R Z780 u12 12) u15 15)⟩,⟨(R u40 Z2053 40),Z7275,(R u40 Z2053 40),(R u40 Z2053 40)⟩,(R u57 Z3020 57),(R (R Z5071 u84 84) u124 124)⟩,⟨⟨Z1056,Z6356,Z1056,Z1056⟩,Z2243,Z3470,(R (R Z5291 u63 63) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22559 ok22559)
