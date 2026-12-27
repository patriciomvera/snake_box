import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1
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
private def s28169 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359103) (lf 57349) (lf 57349)) (node (lf 56628540203047) (lf 131948911968296) (lf 56628540203047) (lf 56628540203047)) (node (lf 8707854107422429315212) (lf 6051252713483388846100) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1941731)) (node (node (lf 352267) (lf 12482723880) (lf 352267) (lf 352267)) (node (lf 62125695688745) (lf 1080980466318344244) (lf 62125695688745) (lf 62125695688745)) (node (lf 121510330671253) (lf 101166076002340) (lf 121510330671253) (lf 121510330671253)) (lf 7986667575)) (node (node (lf 10403094675) (lf 123159932829786) (lf 10403094675) (lf 10403094675)) (node (lf 106115691405471) (lf 9150593986731289870426) (lf 106115691405471) (lf 106115691405471)) (lf 999920078253801626) (lf 3326229)) (node (node (lf 2080595991) (lf 954865381221548060) (lf 2080595991) (lf 2080595991)) (node (lf 15503777987) (lf 1044909887320358920) (lf 15503777987) (lf 15503777987)) (lf 6913024035) (lf 3490125))) (node (node (node (lf 1597573) (lf 13691347020) (lf 1597573) (lf 1597573)) (node (lf 26940786647049) (lf 1117019159478976552) (lf 26940786647049) (lf 26940786647049)) (node (lf 14966972615) (lf 7674611227969055965204) (lf 14966972615) (lf 14966972615)) (lf 1974503)) (node (node (lf 774698310208405636) (lf 14362001460) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12550824083) (lf 1144040757645852724) (lf 12550824083) (lf 12550824083)) (node (lf 119311441649815) (lf 909828290939273254) (lf 119311441649815) (lf 119311441649815)) (lf 1121531563521933496)) (node (node (lf 83418980840616371454885892) (lf 3489988636) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12953567416) (lf 5682227753418909384712) (lf 12953567416) (lf 12953567416)) (lf 69825498701903) (lf 3277089)) (node (node (lf 1318945) (lf 1144019866924613660) (lf 1318945) (lf 1318945)) (node (lf 15638077637) (lf 6272559594774731063308) (lf 15638077637) (lf 15638077637)) (lf 128108474179749) (lf 3277145))) (node (node (node (lf 1409392645) (lf 126453166161960) (lf 1409392645) (lf 1409392645)) (node (lf 6862972516324592599178) (lf 8265096202707324796972) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14027432081) (lf 8560226081394077073430) (lf 14027432081) (lf 14027432081)) (lf 16175177961)) (node (node (lf 1695889) (lf 16107044918) (lf 1695889) (lf 1695889)) (node (lf 105015911276715) (lf 8412580091001303466042) (lf 105015911276715) (lf 105015911276715)) (node (lf 66526426882133) (lf 999907975236206640) (lf 66526426882133) (lf 66526426882133)) (lf 3162371)) (node (node (lf 117657878806662) (lf 954857684640038940) (lf 117657878806662) (lf 117657878806662)) (node (lf 14161633475) (lf 8559955857719852957704) (lf 14161633475) (lf 14161633475)) (lf 140202699612367) (lf 3178801)) (node (node (lf 2886000675) (lf 1035947767908483100) (lf 2886000675) (lf 2886000675)) (node (lf 99739700883462732043010058) (lf 6051252709085342334988) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 15638257863) (lf 3391845))) (node (node (node (lf 188423) (lf 426012) (lf 188423) (lf 188423)) (node (lf 129753983254668) (lf 1026922976333217844) (lf 129753983254668) (lf 129753983254668)) (node (lf 14430134467) (lf 6125057710773940551712) (lf 14430134467) (lf 14430134467)) (lf 1859763)) (node (node (lf 3288604689) (lf 139651667968076) (lf 3288604689) (lf 3288604689)) (node (lf 434221) (lf 8855401042256591503444) (lf 434221) (lf 434221)) (node (lf 1117015867454570708) (lf 8560289163674697580624) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3326217)) (node (node (lf 8043618172539877081226) (lf 125351036878876) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 14295867589) (lf 7453223270889304653832) (lf 14295867589) (lf 14295867589)) (lf 123710025212113) (lf 3178821)) (node (node (lf 29140078370853) (lf 1026915279751708712) (lf 29140078370853) (lf 29140078370853)) (node (lf 114912724082885) (lf 855760899175481356) (lf 114912724082885) (lf 114912724082885)) (lf 66527500754985) (lf 3482023)))) (node (node (node (node (lf 548869) (lf 3473791) (lf 548869) (lf 548869)) (node (lf 88859811120685952352403462) (lf 1035940071326973992) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5436465223) (lf 6125057704176870785044) (lf 5436465223) (lf 5436465223)) (lf 1663147)) (node (node (lf 1400971) (lf 16107044904) (lf 1400971) (lf 1400971)) (node (lf 62126769446953) (lf 1026938369496236084) (lf 62126769446953) (lf 62126769446953)) (node (lf 9003002017000365523092) (lf 8560172045895129923620) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 17114783959)) (node (node (lf 12013723795) (lf 126458870415456) (lf 12013723795) (lf 12013723795)) (node (lf 140200551866543) (lf 9150612004428334268512) (lf 140200551866543) (lf 140200551866543)) (lf 14832853205) (lf 3277079)) (node (node (lf 6375596055) (lf 1026922976333217820) (lf 6375596055) (lf 6375596055)) (node (lf 8486466157489704943750) (lf 8560145008904202862600) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 15369789603) (lf 3260753))) (node (node (node (lf 1204363) (lf 16644137080) (lf 1204363) (lf 1204363)) (node (lf 10920940892388331929636) (lf 837764092583641132) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 62128917192781) (lf 7674728321559367811092) (lf 62128917192781) (lf 62128917192781)) (lf 17114734823)) (node (node (lf 918828891447050372) (lf 15435874356) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 34638307581975) (lf 963882476215304246) (lf 34638307581975) (lf 34638307581975)) (node (lf 135804653068487) (lf 1044936279760633894) (lf 135804653068487) (lf 135804653068487)) (lf 2007277)) (node (node (lf 116558232961156) (lf 117653515862044) (lf 116558232961156) (lf 116558232961156)) (node (lf 1597507) (lf 630578717843881992) (lf 1597507) (lf 1597507)) (lf 105784551419033653416149022) (lf 3162407)) (node (node (lf 87046201075363972919820304) (lf 1035940071326973980) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 15637979273) (lf 7231790286609372577804) (lf 15637979273) (lf 15637979273)) (lf 9003056068993060733092) (lf 3162463))) (node (node (node (lf 4630814725) (lf 102263909990452) (lf 4630814725) (lf 4630814725)) (node (lf 26941055131661) (lf 9371972904725949218860) (lf 26941055131661) (lf 26941055131661)) (node (lf 15101206673) (lf 6272613645666841002010) (lf 15101206673) (lf 15101206673)) (lf 974931)) (node (node (lf 1433759) (lf 123157785346106) (lf 1433759) (lf 1433759)) (node (lf 104466155454634) (lf 8412634134196832010298) (lf 104466155454634) (lf 104466155454634)) (node (lf 1549304248486510676) (lf 909834889216999492) (lf 1549304248486510676) (lf 1549304248486510676)) (lf 3252619)) (node (node (lf 50031738724379) (lf 1026915279751708700) (lf 50031738724379) (lf 50031738724379)) (node (lf 55531042086981) (lf 5903651732698609958920) (lf 55531042086981) (lf 55531042086981)) (lf 9371954918371161194654) (lf 3309873)) (node (node (lf 11476967587) (lf 1144037459110920220) (lf 11476967587) (lf 11476967587)) (node (lf 13758980291) (lf 7231844329804901122060) (lf 13758980291) (lf 13758980291)) (lf 15504007367) (lf 3359079))) (node (node (node (lf 1237127) (lf 14227767324) (lf 1237127) (lf 1237127)) (node (lf 4228259887) (lf 954868679756480564) (lf 4228259887) (lf 4228259887)) (node (lf 8043744303020015894674) (lf 747685502295261216) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 2007269)) (node (node (lf 10805715085) (lf 125358553464916) (lf 10805715085) (lf 10805715085)) (node (lf 35738356244535) (lf 9150611997831264501844) (lf 35738356244535) (lf 35738356244535)) (lf 1558297154224275482) (lf 3260685)) (node (node (lf 15944730714125) (lf 139646432870428) (lf 15944730714125) (lf 15944730714125)) (node (lf 14295801989) (lf 828753600028393480) (lf 14295801989) (lf 14295801989)) (lf 123710025113761) (lf 3342661)) (node (node (lf 88253503491431971867082756) (lf 3624304680) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 121509793849541) (lf 936849886958714892) (lf 121509793849541) (lf 121509793849541)) (lf 66528037642281) (lf 3506547)))) (node (node (node (node (lf 548875) (lf 1138716) (lf 548875) (lf 548875)) (node (lf 126455515504774) (lf 1080983764853276712) (lf 126455515504774) (lf 126455515504774)) (node (lf 6375989319) (lf 7674584206371291693076) (lf 6375989319) (lf 6375989319)) (lf 1941709)) (node (node (lf 80999653353768227677749252) (lf 125355869110316) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1466419) (lf 1144034160575987764) (lf 1466419) (lf 1466419)) (node (lf 52232775720983) (lf 855775192826642470) (lf 52232775720983) (lf 52232775720983)) (lf 1693419988264484952)) (node (node (lf 7748434236364146507923) (lf 126459138850916) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1144019871287689374) (lf 9150621013826612281444) (lf 1144019871287689374) (lf 1144019871287689374)) (lf 14832804045) (lf 3195163)) (node (node (lf 12819112095) (lf 1144016568389681180) (lf 12819112095) (lf 12819112095)) (node (lf 13356277897) (lf 7674755336560062316552) (lf 13356277897) (lf 13356277897)) (lf 1876069) (lf 3473749))) (node (node (node (lf 1597587) (lf 9328558108) (lf 1597587) (lf 1597587)) (node (lf 90067113590792198824411146) (lf 981879282806980652) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12396716465226540220432) (lf 6125057705276382412822) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 2089167)) (node (node (lf 385035) (lf 12482723894) (lf 385035) (lf 385035)) (node (lf 11437512784544503480342) (lf 1035945568885194806) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 9076798002144061571270) (lf 7969930279830390702118) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 2089087)) (node (node (lf 10256632915856606773254) (lf 131948911853596) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 6644359235) (lf 7674476113383164837896) (lf 6644359235) (lf 6644359235)) (lf 123710025195735) (lf 3309863)) (node (node (lf 105563922088080) (lf 981901273039798300) (lf 105563922088080) (lf 105563922088080)) (node (lf 15638143113) (lf 7969660049559096819724) (lf 15638143113) (lf 15638143113)) (lf 57731273482311) (lf 3318163))) (node (node (node (lf 13221568645) (lf 125353654517814) (lf 13221568645) (lf 13221568645)) (node (lf 3288702989) (lf 119852807667764) (lf 3288702989) (lf 3288702989)) (node (lf 5839167571) (lf 7231862351899992031258) (lf 5839167571) (lf 5839167571)) (lf 1666396739890462770)) (node (node (lf 1187857) (lf 139650862661696) (lf 1187857) (lf 1187857)) (node (lf 855786745484361882) (lf 8265105217603160948794) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 136903762043093) (lf 999917876880851032) (lf 136903762043093) (lf 136903762043093)) (lf 3482023)) (node (node (lf 85232590957989897477251082) (lf 3624304668) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 11953868503918561476612) (lf 6125039683181291503624) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 1843297) (lf 3506485)) (node (node (lf 12013854883) (lf 1080990361923141660) (lf 12013854883) (lf 12013854883)) (node (lf 8043708269824413548682) (lf 7453223273088327909388) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 15503777959) (lf 3228009))) (node (node (node (lf 9740061023700435124228) (lf 15301640220) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 11745452199) (lf 1035933474257109044) (lf 11745452199) (lf 11745452199)) (node (lf 1531272257522516036) (lf 7674593220167616217120) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 8121147495)) (node (node (lf 14027071633) (lf 139652204838996) (lf 14027071633) (lf 14027071633)) (node (lf 69823350956087) (lf 8412724221582542372950) (lf 69823350956087) (lf 69823350956087)) (lf 122610379350171) (lf 3244303)) (node (node (lf 2214830101) (lf 116553870131228) (lf 2214830101) (lf 2214830101)) (node (lf 125908377182341) (lf 8191102041038283653128) (lf 125908377182341) (lf 125908377182341)) (lf 1013431976714764448) (lf 3260743)) (node (node (lf 94569074278532) (lf 125351036878888) (lf 94569074278532) (lf 94569074278532)) (node (lf 130306155323589) (lf 7969903243938975268876) (lf 130306155323589) (lf 130306155323589)) (lf 13282196226605860028456) (lf 3424633)))) (node (node (node (node (lf 77978150488493595035746308) (lf 425995) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57727112241189) (lf 1080989262411497512) (lf 57727112241189) (lf 57727112241189)) (node (lf 1712335) (lf 747678905225494548) (lf 1712335) (lf 1712335)) (lf 16175177901)) (node (node (lf 95117487743109) (lf 12482723892) (lf 95117487743109) (lf 95117487743109)) (node (lf 3959873587) (lf 1080989262411497524) (lf 3959873587) (lf 3959873587)) (node (lf 103367511432038939215151126) (lf 1044926379994775590) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 136905775456441)) (node (node (lf 46732801187861) (lf 139653412798566) (lf 46732801187861) (lf 46732801187861)) (node (lf 35738356162593) (lf 1103463281961631756) (lf 35738356162593) (lf 35738356162593)) (lf 53332690034767) (lf 3326235)) (node (node (lf 14966579355) (lf 1026926274868150300) (lf 14966579355) (lf 14966579355)) (node (lf 15638143175) (lf 5682263784414951669772) (lf 15638143175) (lf 15638143175)) (lf 13134550210374361710628) (lf 3490135))) (node (node (node (lf 872488965) (lf 131950724382748) (lf 872488965) (lf 872488965)) (node (lf 11611234467) (lf 1080958476085526572) (lf 11611234467) (lf 11611234467)) (node (lf 15101206735) (lf 891795194289455126) (lf 15101206735) (lf 15101206735)) (lf 62129454063665)) (node (node (lf 81605370723245044590002182) (lf 14362001462) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16644571321) (lf 1026943867054456886) (lf 16644571321) (lf 16644571321)) (node (lf 9076798002144061472918) (lf 8560289140584953397286) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 17114783967)) (node (node (lf 84023517546408279781031942) (lf 94561624227868) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 15235326147) (lf 6051198663690790535176) (lf 15235326147) (lf 15235326147)) (lf 140202833862871) (lf 3162411)) (node (node (lf 123158188531856) (lf 981902372551442460) (lf 123158188531856) (lf 123158188531856)) (node (lf 1044953874766020744) (lf 6051225687487578062860) (lf 1044953874766020744) (lf 1044953874766020744)) (lf 108203214755541699262988326) (lf 3473761))) (node (node (node (lf 11074183301) (lf 1117019160754192486) (lf 11074183301) (lf 11074183301)) (node (lf 95119165653132) (lf 954865381221548084) (lf 95119165653132) (lf 95119165653132)) (node (lf 14698586323) (lf 7231871359099246788634) (lf 14698586323) (lf 14698586323)) (lf 2023651)) (node (node (lf 5435957261) (lf 125358016593996) (lf 5435957261) (lf 5435957261)) (node (lf 483357) (lf 8855464078357723643962) (lf 483357) (lf 483357)) (node (lf 15101272277) (lf 8560262135479863541828) (lf 15101272277) (lf 15101272277)) (lf 3211529)) (node (node (lf 120409073868947) (lf 116553870114844) (lf 120409073868947) (lf 120409073868947)) (node (lf 14295802051) (lf 738665108900970504) (lf 14295802051) (lf 14295802051)) (lf 53332287299617) (lf 3522871)) (node (node (lf 8338730055520019054755) (lf 94561624227880) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 42336231399437) (lf 828753600296828940) (lf 42336231399437) (lf 42336231399437)) (lf 66527500755045) (lf 3375473))) (node (node (node (lf 1188972292932182022) (lf 17046683676) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 1433767) (lf 1035940071326974004) (lf 1433767) (lf 1433767)) (node (lf 119311307530389) (lf 828753601907441700) (lf 119311307530389) (lf 119311307530389)) (lf 8523800663)) (node (node (lf 1812111379) (lf 126458199326806) (lf 1812111379) (lf 1812111379)) (node (lf 96111964126363120197550110) (lf 9150611998930776129622) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 122610245066907) (lf 3178773)) (node (node (lf 2214846491) (lf 126450682740764) (lf 2214846491) (lf 2214846491)) (node (lf 12027736546106338197510) (lf 855758700152225800) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 6913040483) (lf 3195211)) (node (node (lf 1026915284114751620) (lf 139646432870440) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8707854109071898132676) (lf 6051225691885624573972) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 136905372803301) (lf 3539321))))) (node (node (node (node (node (lf 90117) (lf 3383707) (lf 90117) (lf 90117)) (node (lf 88858040197222780681601030) (lf 1026922976333217832) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8707854109071898083468) (lf 6125039689778361270292) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 1941707)) (node (node (lf 614411) (lf 12885426216) (lf 614411) (lf 614411)) (node (lf 62126769446959) (lf 1144030862041055284) (lf 62126769446959) (lf 62126769446959)) (node (lf 9003002018649834406084) (lf 891802890870849572) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 17114800375)) (node (node (lf 12013707411) (lf 125358956118106) (lf 12013707411) (lf 12013707411)) (node (lf 140200686117051) (lf 9371972930014716657754) (lf 140200686117051) (lf 140200686117051)) (lf 990912328639266970) (lf 3162391)) (node (node (lf 4228112411) (lf 963872580610506780) (lf 4228112411) (lf 4228112411)) (node (lf 14430101703) (lf 891813890416492552) (lf 14430101703) (lf 14430101703)) (lf 15504023779) (lf 3178833))) (node (node (node (lf 1138823) (lf 14228217940) (lf 1138823) (lf 1138823)) (node (lf 57727649128485) (lf 1117024657037197352) (lf 57727649128485) (lf 57727649128485)) (node (lf 1695943) (lf 1044916484390125588) (lf 1695943) (lf 1695943)) (lf 2089201)) (node (node (lf 918813498284261508) (lf 14630469684) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 102266595197074) (lf 1117024657037197364) (lf 102266595197074) (lf 102266595197074)) (node (lf 122609976631495) (lf 936849888703545382) (lf 122609976631495) (lf 122609976631495)) (lf 1121531563521802424)) (node (node (lf 10000416900) (lf 105557411561500) (lf 10000416900) (lf 10000416900)) (node (lf 106115624272032) (lf 5903588682303826657288) (lf 106115624272032) (lf 106115624272032)) (lf 69825498701855) (lf 3326241)) (node (node (lf 53330676293661) (lf 954875276826345500) (lf 53330676293661) (lf 53330676293661)) (node (lf 14027366537) (lf 666609713886167052) (lf 14027366537) (lf 14027366537)) (lf 130307497435301) (lf 3342681))) (node (node (node (lf 2483134469) (lf 136348770959400) (lf 2483134469) (lf 2483134469)) (node (lf 1417261) (lf 8265105209906579554348) (lf 1417261) (lf 1417261)) (node (lf 132506252353741) (lf 8560289131788860375062) (lf 132506252353741) (lf 132506252353741)) (lf 16175145169)) (node (node (lf 1302667) (lf 17046683702) (lf 1302667) (lf 1302667)) (node (lf 105015911276699) (lf 7896125300132025040954) (lf 105015911276699) (lf 105015911276699)) (node (lf 66526963769431) (lf 1044943972181000240) (lf 66526963769431) (lf 66526963769431)) (lf 3187075)) (node (node (lf 117658348609670) (lf 963864884028997660) (lf 117658348609670) (lf 117658348609670)) (node (lf 15235375299) (lf 6051207670890045292552) (lf 15235375299) (lf 15235375299)) (lf 140202699612319) (lf 3211569)) (node (node (lf 3422871587) (lf 1026943867054456860) (lf 3422871587) (lf 3422871587)) (node (lf 12175202411205714526218) (lf 6125039685380314759180) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 15638257831) (lf 3424613))) (node (node (node (lf 319495) (lf 442396) (lf 319495) (lf 319495)) (node (lf 1433647) (lf 1035930175722176564) (lf 1433647) (lf 1433647)) (node (lf 14430134419) (lf 738678303040503840) (lf 14430134419) (lf 14430134419)) (lf 1728691)) (node (node (lf 5436088337) (lf 117661971955796) (lf 5436088337) (lf 5436088337)) (node (lf 434205) (lf 8412724220483030745172) (lf 434205) (lf 434205)) (lf 1794139) (lf 3178765)) (node (node (lf 18143888236565) (lf 126450682724380) (lf 18143888236565) (lf 18143888236565)) (node (lf 15369609413) (lf 7969732104954111623176) (lf 15369609413) (lf 15369609413)) (lf 123710025212065) (lf 3195205)) (node (node (lf 55528357437477) (lf 1035922479140667432) (lf 55528357437477) (lf 55528357437477)) (node (lf 121510062301387) (lf 1044912086343614476) (lf 121510062301387) (lf 121510062301387)) (lf 66528037642341) (lf 3359091)))) (node (node (node (node (lf 155655) (lf 3506559) (lf 155655) (lf 155655)) (node (lf 95668720124038) (lf 1080976068271767592) (lf 95668720124038) (lf 95668720124038)) (node (lf 6376005711) (lf 738671705970737172) (lf 6376005711) (lf 6376005711)) (lf 129757540335786)) (node (node (lf 1663115) (lf 11543150636) (lf 1663115) (lf 1663115)) (node (lf 91880723694654925561987088) (lf 1144031961552699444) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 9003002018649834291348) (lf 8560262117887677497380) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 16577781975)) (node (node (lf 14161207443) (lf 131956428636256) (lf 14161207443) (lf 14161207443)) (node (lf 140200551866527) (lf 9371972933313251541088) (lf 140200551866527) (lf 140200551866527)) (lf 14832853197) (lf 3293463)) (node (node (lf 6375858207) (lf 1035930175722176540) (lf 6375858207) (lf 6375858207)) (node (lf 14027382981) (lf 7453367386077380771848) (lf 14027382981) (lf 14027382981)) (lf 1892579) (lf 3342673))) (node (node (node (lf 1335435) (lf 94567328481308) (lf 1335435) (lf 1335435)) (node (lf 10920940888539839889416) (lf 864785690750517292) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 53331750395921) (lf 8191246162823429537812) (lf 53331750395921) (lf 53331750395921)) (lf 2089191)) (node (node (lf 253969) (lf 16107044916) (lf 253969) (lf 253969)) (node (lf 11437260579116744491030) (lf 1026932871938015286) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 122609976533143) (lf 8560145025396877279270) (lf 122609976533143) (lf 122609976533143)) (lf 2007261)) (node (node (lf 116558232961156) (lf 123151745089564) (lf 116558232961156) (lf 116558232961156)) (node (lf 4765294659) (lf 7010393326728413020168) (lf 4765294659) (lf 4765294659)) (lf 105785658228184424664121374) (lf 3211559)) (node (node (lf 10625756967207516225552) (lf 1080976068271767580) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 15638143185) (lf 7305577262904345001996) (lf 15638143185) (lf 15638143185)) (lf 9003074083391570215076) (lf 3211615))) (node (node (node (lf 9463472261) (lf 125353654517812) (lf 9463472261) (lf 9463472261)) (node (lf 24741897609229) (lf 102258474139700) (lf 24741897609229) (lf 24741897609229)) (node (lf 16174948497) (lf 7010483408616565243930) (lf 16174948497) (lf 16174948497)) (lf 974899)) (node (node (lf 1695903) (lf 126456320278586) (lf 1695903) (lf 1695903)) (node (lf 104466155454618) (lf 7896161328929044070458) (lf 104466155454618) (lf 104466155454618)) (node (lf 1549304248956297300) (lf 936856486981271620) (lf 1549304248956297300) (lf 1549304248956297300)) (lf 3260675)) (node (node (lf 50031738740763) (lf 1035922479140667420) (lf 50031738740763) (lf 50031738740763)) (node (lf 55530505150469) (lf 6051225685288554807304) (lf 55530505150469) (lf 55530505150469)) (lf 9371954918371161129118) (lf 3326257)) (node (node (lf 12013838499) (lf 1035953265466703900) (lf 12013838499) (lf 12013838499)) (node (lf 14698520779) (lf 7453205258689818394636) (lf 14698520779) (lf 14698520779)) (lf 15504007335) (lf 3408231))) (node (node (node (lf 1368199) (lf 14362001436) (lf 1368199) (lf 1368199)) (node (lf 3154468903) (lf 981890277923356724) (lf 3154468903) (lf 3154468903)) (node (lf 1744981) (lf 828753601639006240) (lf 1744981) (lf 1744981)) (lf 2007253)) (node (node (lf 14026940557) (lf 126458065109076) (lf 14026940557) (lf 14026940557)) (node (lf 35738356244527) (lf 9371972926716181774420) (lf 35738356244527) (lf 35738356244527)) (lf 1558297154224209946) (lf 3326221)) (node (node (lf 1946378261) (lf 102258474139676) (lf 1946378261) (lf 1946378261)) (node (lf 15369543813) (lf 7010510420318724866056) (lf 15369543813) (lf 15369543813)) (lf 123709890896033) (lf 3162439)) (node (node (lf 88255274414891845003001860) (lf 105557411659816) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 112713566560397) (lf 972878683977744396) (lf 112713566560397) (lf 112713566560397)) (lf 13282160193960349040680) (lf 3252619)))) (node (node (node (node (lf 286739) (lf 1105960) (lf 286739) (lf 286739)) (node (lf 1035923583015338118) (lf 1026943867054456872) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14027448523) (lf 7969732111551181389844) (lf 14027448523) (lf 14027448523)) (lf 1941677)) (node (node (lf 81000833945388945089052676) (lf 126455380754476) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3691421747) (lf 1026943867054456884) (lf 3691421747) (lf 3691421747)) (node (lf 48934106488855) (lf 891803990382477350) (lf 48934106488855) (lf 48934106488855)) (lf 206716307161192)) (node (node (lf 1220629) (lf 131956697071716) (lf 1220629) (lf 1220629)) (node (lf 1144019871287591070) (lf 9150666049822886068324) (lf 1144019871287591070) (lf 1144019871287591070)) (lf 1008927827197329612) (lf 3244315)) (node (node (lf 14966595743) (lf 954868679756480540) (lf 14966595743) (lf 14966595743)) (node (lf 14564335815) (lf 7969930263337716285448) (lf 14564335815) (lf 14564335815)) (lf 57731139018789) (lf 3490133))) (node (node (node (lf 1597603) (lf 102263909990428) (lf 1597603) (lf 1597603)) (node (lf 10994466657705893576714) (lf 1008900880973856812) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 12396716473473078771728) (lf 738672805482364950) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 2089135)) (node (node (lf 385055) (lf 12885426230) (lf 385055) (lf 385055)) (node (lf 1573049) (lf 1144031961552699446) (lf 1573049) (lf 1573049)) (node (lf 8191327264458147414166) (lf 8560226090190170095654) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 210015244697694)) (node (node (lf 10256777031044682629126) (lf 136347495235612) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 13356277955) (lf 8559919828922833928200) (lf 13356277955) (lf 13356277955)) (lf 123710025195727) (lf 3326247)) (node (node (lf 123156108132496) (lf 1035944469373550620) (lf 123156108132496) (lf 123156108132496)) (node (lf 1044953874766020804) (lf 8191020978444014092300) (lf 1044953874766020804) (lf 1044953874766020804)) (lf 57731273252903) (lf 3342687))) (node (node (node (lf 10000375941) (lf 1035951068926492768) (lf 10000375941) (lf 10000375941)) (node (lf 95119232770189) (lf 125351036895284) (lf 95119232770189) (lf 95119232770189)) (node (lf 6107603027) (lf 7453223280784909303834) (lf 6107603027) (lf 6107603027)) (lf 2023669)) (node (node (lf 1140957193) (lf 116561923440716) (lf 1140957193) (lf 1140957193)) (node (lf 532539) (lf 8412679170193105797178) (lf 532539) (lf 532539)) (node (lf 15101272279) (lf 1044953873154637912) (lf 15101272279) (lf 15101272279)) (lf 3547567)) (node (node (lf 85232590957989897410068490) (lf 102258474123292) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 11953940561512599404548) (lf 720650710391455752) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 53332690018385) (lf 3359031)) (node (node (lf 15235080355) (lf 1117019159478976540) (lf 15235080355) (lf 15235080355)) (node (lf 1679437) (lf 7674584201973245181964) (lf 1679437) (lf 1679437)) (lf 9076843046387410583718) (lf 3309929))) (node (node (node (lf 1188959098322862084) (lf 15435874332) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 12819226795) (lf 1080969471201902644) (lf 12819226795) (lf 12819226795)) (node (lf 1531272257522515988) (lf 8560036935707285307424) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 8121147479)) (node (node (lf 936836693155217544) (lf 119861129461846) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 69823216705591) (lf 8855446079352376918102) (lf 69823216705591) (lf 69823216705591)) (lf 121510733439131) (lf 3260687)) (node (node (lf 2214830093) (lf 117653515976732) (lf 2214830093) (lf 2214830093)) (node (lf 8412670172895966150788) (lf 8560036922513145774088) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1013431976446263456) (lf 3293511)) (node (node (lf 125355869642914) (lf 126450682724392) (lf 125355869642914) (lf 125355869642914)) (node (lf 114912724033677) (lf 8191327223218675843084) (lf 114912724033677) (lf 114912724033677)) (lf 136904835916005) (lf 3449251)))) (node (node (node (node (lf 1138821) (lf 1138740) (lf 1138821) (lf 1138821)) (node (lf 26940786663433) (lf 1117018059967332392) (lf 26940786663433) (lf 26940786663433)) (node (lf 13893198023) (lf 828753600833699860) (lf 13893198023) (lf 13893198023)) (lf 15906676941)) (node (node (lf 112709673787525) (lf 12885426228) (lf 112709673787525) (lf 112709673787525)) (node (lf 3691405347) (lf 1117018059967332404) (lf 3691405347) (lf 3691405347)) (node (lf 122610110881991) (lf 855785095410728998) (lf 122610110881991) (lf 122610110881991)) (lf 136905775325369)) (node (node (lf 10182836931262867980292) (lf 136355548954736) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 4362477601) (lf 134702523645972) (lf 4362477601) (lf 4362477601)) (lf 69825498701915) (lf 3178785)) (node (node (lf 12819095703) (lf 1035933474257109020) (lf 12819095703) (lf 12819095703)) (node (lf 14564253833) (lf 5903624713299868942348) (lf 14564253833) (lf 14564253833)) (lf 1603338648727093284) (lf 3178841))) (node (node (node (lf 1409359877) (lf 9328558120) (lf 1409359877) (lf 1409359877)) (node (lf 12550774955) (lf 1144008871808237612) (lf 12550774955) (lf 12550774955)) (node (lf 16174948559) (lf 999881586956959766) (lf 16174948559) (lf 16174948559)) (lf 202317723664464)) (node (node (lf 1187979) (lf 15033172022) (lf 1187979) (lf 1187979)) (node (lf 1531963) (lf 1080989262411497526) (lf 1531963) (lf 1531963)) (node (lf 9076798001593970114710) (lf 8560145027595900534826) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 17114783935)) (node (node (lf 118208171532435) (lf 837764092583575580) (lf 118208171532435) (lf 118208171532435)) (node (lf 13624729795) (lf 6124985639985762959368) (lf 13624729795) (lf 13624729795)) (lf 140202833862863) (lf 3195179)) (node (node (lf 1335331) (lf 1008923970718318620) (lf 1335331) (lf 1335331)) (node (lf 1044953874766004360) (lf 6125012663782550487052) (lf 1044953874766004360) (lf 1044953874766004360)) (lf 15638257891) (lf 3490145))) (node (node (node (lf 13221666949) (lf 1117024658312331376) (lf 13221666949) (lf 13221666949)) (node (lf 129753983303844) (lf 963872580610506804) (lf 129753983303844) (lf 129753983303844)) (node (lf 14295916739) (lf 7969741122048971030554) (lf 14295916739) (lf 14295916739)) (lf 2023635)) (node (node (lf 2214731785) (lf 126457528238156) (lf 2214731785) (lf 2214731785)) (node (lf 532533) (lf 9371972912422530613306) (lf 532533) (lf 532533)) (node (lf 136904298930389) (lf 7969930297422576746566) (lf 136904298930389) (lf 136904298930389)) (lf 3227913)) (node (node (lf 837756402512576650) (lf 117653515960348) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 15369543875) (lf 828752500516749320) (lf 15369543875) (lf 15369543875)) (lf 1585320401457315920) (lf 3277119)) (node (node (lf 1351717) (lf 837764092583575592) (lf 1351717) (lf 1351717)) (node (lf 44535388872717) (lf 7010510422517748121612) (lf 44535388872717) (lf 44535388872717)) (lf 57731273498665) (lf 3408241))) (node (node (node (lf 79174032212100) (lf 11543085096) (lf 79174032212100) (lf 79174032212100)) (node (lf 1564847) (lf 963886874261880884) (lf 1564847) (lf 1564847)) (node (lf 117112149942421) (lf 7305658340891777351716) (lf 117112149942421) (lf 117112149942421)) (lf 8523800631)) (node (node (lf 1812127763) (lf 131955757547606) (lf 1812127763) (lf 1812127763)) (node (lf 96114251527134608588390430) (lf 9371972927815693402198) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 122610245001371) (lf 3195157)) (node (node (lf 2214846487) (lf 131948911968284) (lf 2214846487) (lf 2214846487)) (node (lf 12027736550504384708614) (lf 891787497708060680) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 6778806339) (lf 3244363)) (node (node (lf 125355869642884) (lf 102258474139688) (lf 125355869642884) (lf 125355869642884)) (node (lf 8117504253868195217548) (lf 6125012668180596998164) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 16175145189) (lf 3187075))))) (node (node (node (node (node (lf 155653) (lf 3408255) (lf 155653) (lf 155653)) (node (lf 88859811084653856798556166) (lf 1035930175722176552) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1695823) (lf 6272613642368306118676) (lf 1695823) (lf 1695823)) (lf 1859787)) (node (node (lf 1155211) (lf 15033172008) (lf 1155211) (lf 1155211)) (node (lf 35737416605737) (lf 981902372551442484) (lf 35737416605737) (lf 35737416605737)) (node (lf 9003002018649834406036) (lf 972867685371478052) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 16712130791)) (node (node (lf 14161191059) (lf 139652607492186) (lf 14161191059) (lf 14161191059)) (node (lf 140200686117039) (lf 9372063002007264231514) (lf 140200686117039) (lf 140200686117039)) (lf 999919527894007962) (lf 3211543)) (node (node (lf 6375596059) (lf 981886979388424220) (lf 6375596059) (lf 6375596059)) (node (lf 15503843527) (lf 1044936277747367944) (lf 15503843527) (lf 15503843527)) (lf 1876195) (lf 3211601))) (node (node (node (lf 1204359) (lf 15033171975) (lf 1204359) (lf 1204359)) (node (lf 57727112224777) (lf 1144046255204073512) (lf 57727112224777) (lf 57727112224777)) (node (lf 1827023) (lf 972878684514615316) (lf 1827023) (lf 1827023)) (lf 1974479)) (node (node (lf 7527046280383705464964) (lf 15033172020) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3557072917) (lf 1144046255204073524) (lf 3557072917) (lf 3557072917)) (node (lf 122609976631447) (lf 972878685722574886) (lf 122609976631447) (lf 122609976631447)) (lf 9187586568371679461560)) (node (node (lf 116558232961156) (lf 112155286634524) (lf 116558232961156) (lf 116558232961156)) (node (lf 12953567392) (lf 6051162634893771505672) (lf 12953567392) (lf 12953567392)) (lf 69825364451415) (lf 3195173)) (node (node (lf 10625612834976808796176) (lf 1008918473160097820) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 15638143173) (lf 828743704692031500) (lf 15638143173) (lf 15638143173)) (lf 9003074085041039229124) (lf 3391835))) (node (node (node (lf 4630618117) (lf 918828891312324652) (lf 4630618117) (lf 4630618117)) (node (lf 26941055131685) (lf 8412724198492798189612) (lf 26941055131685) (lf 26941055131685)) (node (lf 132505178579089) (lf 6051252716781923729434) (lf 132505178579089) (lf 132505178579089)) (lf 132506990739664)) (node (node (lf 1433739) (lf 105565599039546) (lf 1433739) (lf 1433739)) (node (lf 105015911211163) (lf 8043699252721969889338) (lf 105015911211163) (lf 105015911211163)) (node (lf 66526963769429) (lf 999917870841004080) (lf 66526963769429) (lf 66526963769429)) (lf 3195139)) (node (node (lf 963857191810515078) (lf 981879282806915100) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1613893) (lf 6124994647185017716744) (lf 1613893) (lf 1613893)) (lf 9371954918371161194702) (lf 3244337)) (node (node (lf 6644097059) (lf 1035951066443415580) (lf 6644097059) (lf 6644097059)) (node (lf 12175256455500754599946) (lf 6272613637970259607564) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 135805324288199) (lf 3457381))) (node (node (node (lf 581639) (lf 12482723868) (lf 581639) (lf 581639)) (node (lf 3288719403) (lf 1080966172666970164) (lf 3288719403) (lf 3288719403)) (node (lf 14698569923) (lf 7231862355198526914592) (lf 14698569923) (lf 14698569923)) (lf 1108019663920054450)) (node (node (lf 5436219409) (lf 119860995244116) (lf 5436219409) (lf 5436219409)) (node (lf 368669) (lf 8855446078252865290324) (lf 368669) (lf 368669)) (lf 52232909840411) (lf 3195149)) (node (node (lf 18143888236557) (lf 131948911951900) (lf 18143888236557) (lf 18143888236557)) (node (lf 13758931077) (lf 8560027915313891016712) (lf 13758931077) (lf 13758931077)) (lf 123710025179345) (lf 3227973)) (node (node (lf 55528894308389) (lf 1080958476085461032) (lf 55528894308389) (lf 55528894308389)) (node (lf 130306155323595) (lf 882806691430170636) (lf 130306155323595) (lf 130306155323595)) (lf 62129454227497) (lf 3391859)))) (node (node (node (node (lf 155659) (lf 9060024331) (lf 155659) (lf 155659)) (node (lf 1035923583015338118) (lf 1080980466318344232) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5302214727) (lf 7305649324896429572116) (lf 5302214727) (lf 5302214727)) (lf 1974509)) (node (node (lf 1155085) (lf 112161729380396) (lf 1155085) (lf 1155085)) (node (lf 91882494582086001678942224) (lf 1008926169741606964) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1761367) (lf 828755801064947750) (lf 1761367) (lf 1761367)) (lf 1144050661371723990)) (node (node (lf 12013756563) (lf 136354475212896) (lf 12013756563) (lf 12013756563)) (node (lf 864796144299262110) (lf 9372063005305799114848) (lf 864796144299262110) (lf 864796144299262110)) (lf 15101305045) (lf 3326231)) (node (node (lf 10805829787) (lf 1080966172666970140) (lf 10805829787) (lf 10805829787)) (node (lf 14564253893) (lf 7674728314962298044424) (lf 14564253893) (lf 14564253893)) (lf 1859779) (lf 3391829))) (node (node (node (lf 1597579) (lf 3489890311) (lf 1597579) (lf 1597579)) (node (lf 1400875) (lf 954857684640104492) (lf 1400875) (lf 1400875)) (node (lf 62128917192721) (lf 7674755343157132083220) (lf 62128917192721) (lf 62128917192721)) (lf 1892559)) (node (node (lf 385041) (lf 16643981364) (lf 385041) (lf 385041)) (node (lf 11437512784544503578662) (lf 1144030862041055286) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 135804653068439) (lf 7969876236634862157862) (lf 135804653068439) (lf 135804653068439)) (lf 1941725)) (node (node (lf 14228299908) (lf 125351036780572) (lf 14228299908) (lf 14228299908)) (node (lf 5033730115) (lf 7231754255613330292744) (lf 5033730115) (lf 5033730115)) (lf 105785658228184424395685918) (lf 3227943)) (node (node (lf 123708011454623) (lf 1144026463994478620) (lf 123708011454623) (lf 123708011454623)) (node (lf 14564335753) (lf 7453151215494289850380) (lf 14564335753) (lf 14564335753)) (lf 9003074085041038983332) (lf 3244383))) (node (node (node (lf 10000343173) (lf 126453166161972) (lf 10000343173) (lf 10000343173)) (node (lf 3288703013) (lf 105557411676212) (lf 3288703013) (lf 3288703013)) (node (lf 132506252353681) (lf 6125057707475405668378) (lf 132506252353681) (lf 132506252353681)) (lf 811091)) (node (node (lf 1695919) (lf 139650460008506) (lf 1695919) (lf 1695919)) (node (lf 104466155389082) (lf 8265096210403906191418) (lf 104466155389082) (lf 104466155389082)) (node (lf 123709622509781) (lf 972886383511928902) (lf 123709622509781) (lf 123709622509781)) (lf 3318163)) (node (node (lf 85231410240267290920763402) (lf 1080958476085461020) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 55531042021381) (lf 7231817306008113594376) (lf 55531042021381) (lf 55531042021381)) (lf 9371954918370892693662) (lf 3391797)) (node (node (lf 15235063971) (lf 1080989262411497500) (lf 15235063971) (lf 15235063971)) (node (lf 14698537163) (lf 7674566187574735667212) (lf 14698537163) (lf 14698537163)) (lf 16577781959) (lf 3424615))) (node (node (node (lf 1630343) (lf 14630469660) (lf 1630343) (lf 1630343)) (node (lf 4228243499) (lf 1008911876090232884) (lf 4228243499) (lf 4228243499)) (node (lf 46734814781461) (lf 7231871362397781671968) (lf 46734814781461) (lf 46734814781461)) (lf 2023543)) (node (node (lf 10805715081) (lf 131955623329876) (lf 10805715081) (lf 10805715081)) (node (lf 69823350956091) (lf 8412697199984778100822) (lf 69823350956091) (lf 69823350956091)) (lf 1558295504352788506) (lf 3162383)) (node (node (lf 1946378253) (lf 105557411676188) (lf 1946378253) (lf 1946378253)) (node (lf 125908377247941) (lf 7305658325498614562824) (lf 125908377247941) (lf 125908377247941)) (lf 123709622460577) (lf 3211591)) (node (node (lf 125905692565667) (lf 117653515960360) (lf 125905692565667) (lf 125905692565667)) (node (lf 121509793849485) (lf 7305766414088694906892) (lf 121509793849485) (lf 121509793849485)) (lf 13282196222757368004648) (lf 3375481)))) (node (node (node (node (lf 548883) (lf 425991) (lf 548883) (lf 548883)) (node (lf 26940786663461) (lf 1080987063388209192) (lf 26940786663461) (lf 26940786663461)) (node (lf 14027448519) (lf 8191093040436098662420) (lf 14027448519) (lf 14027448519)) (lf 16175177957)) (node (node (lf 81000834017446539126980612) (lf 139649520484396) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3959857203) (lf 1035951066443415604) (lf 3959857203) (lf 3959857203)) (node (lf 52232641372183) (lf 972868784883105830) (lf 52232641372183) (lf 52232641372183)) (lf 206716307161176)) (node (node (lf 46731190509587) (lf 139653278580836) (lf 46731190509587) (lf 46731190509587)) (node (lf 1144019321196232862) (lf 9372026978707803340900) (lf 1144019321196232862) (lf 1144019321196232862)) (lf 1826911) (lf 3277083)) (node (node (lf 10671579287) (lf 981890277923356700) (lf 10671579287) (lf 10671579287)) (node (lf 15638077639) (lf 8191327221019652587528) (lf 15638077639) (lf 15638077639)) (lf 1603338648727339076) (lf 3359063))) (node (node (node (lf 7158066364012550996100) (lf 112155286536203) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10994520702000933650442) (lf 1026915279751774252) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 12396716473473078755344) (lf 747680004737122326) (lf 12396716473473078755344) (lf 12396716473473078755344)) (lf 1144046262184165550)) (node (node (lf 647199) (lf 13690830902) (lf 647199) (lf 647199)) (node (lf 16644571321) (lf 1026940568519524406) (lf 16644571321) (lf 16644571321)) (node (lf 9076798002144061571222) (lf 8191327237512327004198) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 210015244697662)) (node (node (lf 10256777044238822162438) (lf 139646432772124) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 13624713411) (lf 5682263782215928414216) (lf 13624713411) (lf 13624713411)) (lf 140202833862875) (lf 3408169)) (node (node (lf 123158188531870) (lf 1080980466318344220) (lf 123158188531870) (lf 123158188531870)) (node (lf 972891882010476680) (lf 8559955859918876213260) (lf 972891882010476680) (lf 972891882010476680)) (lf 13208400238713586335814) (lf 3408225))) (node (node (node (lf 11074117765) (lf 1117015860944044043) (lf 11074117765) (lf 11074117765)) (node (lf 130303739125925) (lf 139646432886836) (lf 130303739125925) (lf 130303739125925)) (node (lf 6107619411) (lf 7674584209669826576410) (lf 6107619411) (lf 6107619411)) (lf 2007267)) (node (node (lf 2214731789) (lf 117661435084876) (lf 2214731789) (lf 2214731789)) (node (lf 483381) (lf 8855401027962940342330) (lf 483381) (lf 483381)) (node (lf 136904298930391) (lf 7969930296323065118788) (lf 136904298930391) (lf 136904298930391)) (lf 3383707)) (node (node (lf 120407194820755) (lf 105557411659804) (lf 120407194820755) (lf 120407194820755)) (node (lf 11953940565910645915652) (lf 8560009900915381501960) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 53332690018337) (lf 3424567)) (node (node (lf 12013887651) (lf 1144040757645852700) (lf 12013887651) (lf 12013887651)) (node (lf 44535388921925) (lf 8560027917512914272268) (lf 44535388921925) (lf 44535388921925)) (lf 1908841) (lf 3342697))) (node (node (node (lf 9740061023700435124228) (lf 16107044892) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1433771) (lf 1116998268757737524) (lf 1433771) (lf 1433771)) (node (lf 1531270608053633044) (lf 1044923081459892256) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 8121147447)) (node (node (lf 1204243) (lf 123159664394326) (lf 1204243) (lf 1204243)) (node (lf 69823216672815) (lf 9150593984532266614870) (lf 69823216672815) (lf 69823216672815)) (lf 121510733373595) (lf 3293455)) (node (node (lf 1946329101) (lf 123151745204252) (lf 1946329101) (lf 1946329101)) (node (lf 1630279) (lf 7010528434717234380808) (lf 1630279) (lf 1630279)) (lf 1013430876934635680) (lf 3342663)) (node (node (lf 1026915284114751620) (lf 131948911951912) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 121510062301325) (lf 6051207677487115059220) (lf 121510062301325) (lf 121510062301325)) (lf 15638257893) (lf 3473785)))) (node (node (node (node (lf 1204357) (lf 12885426183) (lf 1204357) (lf 1204357)) (node (lf 57727649128487) (lf 1144039658134208552) (lf 57727649128487) (lf 57727649128487)) (node (lf 14966972619) (lf 8191102047635353419796) (lf 14966972619) (lf 14966972619)) (lf 15906676909)) (node (node (lf 112711552868493) (lf 13690830900) (lf 112711552868493) (lf 112711552868493)) (node (lf 3691405331) (lf 1144039658134208564) (lf 3691405331) (lf 3691405331)) (node (lf 135804653084887) (lf 882806693175001126) (lf 135804653084887) (lf 135804653084887)) (lf 136904835801273)) (node (node (lf 10182981046450943836164) (lf 139654083887216) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 106115691389089) (lf 134702523793446) (lf 106115691389089) (lf 106115691389089)) (lf 69825498701911) (lf 3211553)) (node (node (lf 14966579351) (lf 1080969471201902620) (lf 14966579351) (lf 14966579351)) (node (lf 15637995657) (lf 6051198665889813790732) (lf 15637995657) (lf 15637995657)) (lf 128108474425509) (lf 3211609))) (node (node (node (lf 2483101701) (lf 3624206347) (lf 2483101701) (lf 2483101701)) (node (lf 12550791339) (lf 1026915279751790636) (lf 12550791339) (lf 12550791339)) (node (lf 15101206733) (lf 972878684648833046) (lf 15101206733) (lf 15101206733)) (lf 202317723664432)) (node (node (lf 1302673) (lf 15301640246) (lf 1302673) (lf 1302673)) (node (lf 3959775259) (lf 1144039658134208566) (lf 3959775259) (lf 3959775259)) (node (lf 1777753) (lf 127555697705008) (lf 1777753) (lf 1777753)) (lf 17114587327)) (node (node (lf 86871553228934) (lf 864785690750451740) (lf 86871553228934) (lf 86871553228934)) (node (lf 14161600707) (lf 666607514862911496) (lf 14161600707) (lf 14161600707)) (lf 140202699612375) (lf 3244331)) (node (node (lf 2617548835) (lf 1035945568885194780) (lf 2617548835) (lf 2617548835)) (node (lf 1663051) (lf 6272586616372495335436) (lf 1663051) (lf 1663051)) (lf 128108608643271) (lf 3514795))) (node (node (node (lf 13221798021) (lf 327708) (lf 13221798021) (lf 13221798021)) (node (lf 129753983303820) (lf 981886979388424244) (lf 129753983303820) (lf 129753983303820)) (node (lf 14295916691) (lf 8560036932408750424090) (lf 14295916691) (lf 14295916691)) (lf 2023603)) (node (node (lf 3288473609) (lf 131955086458956) (lf 3288473609) (lf 3288473609)) (node (lf 532525) (lf 9371972922318135263308) (lf 532525) (lf 532525)) (node (lf 16711885013) (lf 8560226107782356140102) (lf 16711885013) (lf 16711885013)) (lf 3260681)) (node (node (lf 981871590588432522) (lf 119852807651356) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 117111747289283) (lf 7231862342004387381256) (lf 117111747289283) (lf 117111747289283)) (lf 1585320401457315872) (lf 3309887)) (node (node (lf 55528357404707) (lf 918828887084204072) (lf 55528357404707) (lf 55528357404707)) (node (lf 1495237412451287052) (lf 8560036924712169029644) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 66528037642343) (lf 3441009))) (node (node (node (lf 106507) (lf 426024) (lf 106507) (lf 106507)) (node (lf 26941189365801) (lf 1008922871206674484) (lf 26941189365801) (lf 26941189365801)) (node (lf 121510599237781) (lf 7969741127546529169444) (lf 121510599237781) (lf 121510599237781)) (lf 7986798679)) (node (node (lf 5570224147) (lf 136353804124246) (lf 5570224147) (lf 5570224147)) (node (lf 96114251522628260181950494) (lf 9372062999808240975958) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 999920078253867210) (lf 3227925)) (node (node (lf 4228128799) (lf 139646432886812) (lf 4228128799) (lf 4228128799)) (node (lf 12027736550504854511622) (lf 972852292208689160) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 6778806307) (lf 3342667)) (node (node (lf 56628003282983) (lf 117653515976744) (lf 56628003282983) (lf 56628003282983)) (node (lf 8707800064226900869260) (lf 6272586620770541846548) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 16712016101) (lf 3219847))))) (node (node (node (node (node (lf 286725) (lf 3441023) (lf 286725) (lf 286725)) (node (lf 88859811120685952419553286) (lf 1080966172666970152) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 5436465227) (lf 7010483405318030360596) (lf 5436465227) (lf 5436465227)) (lf 1859755)) (node (node (lf 1269899) (lf 15301640232) (lf 1269899) (lf 1269899)) (node (lf 62125695672361) (lf 1008923970718318644) (lf 62125695672361) (lf 62125695672361)) (node (lf 9002984002601856041108) (lf 1044925280483147812) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 16712130775)) (node (node (lf 10403111059) (lf 125359358771296) (lf 10403111059) (lf 10403111059)) (node (lf 140200686117023) (lf 8855464099248444571744) (lf 140200686117023) (lf 140200686117023)) (lf 15101305051) (lf 3227927)) (node (node (lf 4228112407) (lf 1008908577555300380) (lf 4228112407) (lf 4228112407)) (node (lf 15503909063) (lf 7305766411889671651336) (lf 15503909063) (lf 15503909063)) (lf 15369789635) (lf 3244369))) (node (node (node (lf 1335431) (lf 15435874315) (lf 1335431) (lf 1335431)) (node (lf 57727649128457) (lf 94561624293420) (lf 57727649128457) (lf 57727649128457)) (node (lf 1712209) (lf 7453367392674450538516) (lf 1712209) (lf 1712209)) (lf 1974447)) (node (node (lf 918828891648401546) (lf 15301640244) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1387137825643986964) (lf 1026922976333217846) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 118211661586583) (lf 999900283486847014) (lf 118211661586583) (lf 118211661586583)) (lf 1121530463204868280)) (node (node (lf 14228299922) (lf 116553870016540) (lf 14228299922) (lf 14228299922)) (node (lf 12953518240) (lf 6124949611188743929864) (lf 12953518240) (lf 12953518240)) (lf 105785658228184424664186958) (lf 3227941)) (node (node (lf 10625756950164884652048) (lf 1026932871938015260) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 14564237449) (lf 7010429357724455305228) (lf 14564237449) (lf 14564237449)) (lf 9003074085041039229092) (lf 3440987))) (node (node (node (lf 4630683653) (lf 1026915282369413164) (lf 4630683653) (lf 4630683653)) (node (lf 3288703019) (lf 8486511174787770613804) (lf 3288703019) (lf 3288703019)) (node (lf 16175079633) (lf 6125039693076896153626) (lf 16175079633) (lf 16175079633)) (lf 974947)) (node (node (lf 1695883) (lf 116560715481146) (lf 1695883) (lf 1695883)) (node (lf 102816351084699) (lf 8265060181606887161914) (lf 102816351084699) (lf 102816351084699)) (node (lf 1549291054346977364) (lf 972881985465417790) (lf 1549291054346977364) (lf 1549291054346977364)) (lf 3227907)) (node (node (lf 1269787) (lf 1008900880973791260) (lf 1269787) (lf 1269787)) (node (lf 55531042021443) (lf 675614714117668872) (lf 55531042021443) (lf 55531042021443)) (lf 8265145767599913156766) (lf 3260721)) (node (node (lf 11208532131) (lf 1080987063388209180) (lf 11208532131) (lf 11208532131)) (node (lf 120410282221763) (lf 7010483400919983849484) (lf 120410282221763) (lf 120410282221763)) (lf 128108608413863) (lf 3506533))) (node (node (node (lf 1122439) (lf 13690830876) (lf 1122439) (lf 1122439)) (node (lf 3288719399) (lf 1116994970222805044) (lf 3288719399) (lf 3288719399)) (node (lf 14698569875) (lf 7674584212968361459744) (lf 14698569875) (lf 14698569875)) (lf 2040053)) (node (node (lf 9731940489) (lf 123159530176596) (lf 9731940489) (lf 9731940489)) (node (lf 1564735) (lf 8855464092651374805076) (lf 1564735) (lf 1564735)) (lf 1558297154224275530) (lf 3244301)) (node (node (lf 2214830107) (lf 136347495333916) (lf 2214830107) (lf 2214830107)) (node (lf 15369674949) (lf 747672308155727880) (lf 15369674949) (lf 15369674949)) (lf 123710025179297) (lf 3260741)) (node (node (lf 55528894341157) (lf 1144008871808172072) (lf 55528894341157) (lf 55528894341157)) (node (lf 114912724082829) (lf 909828289194442764) (lf 114912724082829) (lf 114912724082829)) (lf 66527500738601) (lf 3424627)))) (node (node (node (node (lf 286731) (lf 1105948) (lf 286731) (lf 286731)) (node (lf 126455045701766) (lf 1080981565829988392) (lf 126455045701766) (lf 126455045701766)) (node (lf 6375989323) (lf 7453223277486374420500) (lf 6375989323) (lf 6375989323)) (lf 1941733)) (node (node (lf 42334217805837) (lf 116559775957036) (lf 42334217805837) (lf 42334217805837)) (node (lf 91882494649641645491159056) (lf 1035947767908483124) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 52232775721031) (lf 101166210220070) (lf 52232775721031) (lf 52232775721031)) (lf 2039929)) (node (node (lf 14161240211) (lf 139653010145376) (lf 14161240211) (lf 14161240211)) (node (lf 1144019871287689390) (lf 8855473108646722584676) (lf 1144019871287689390) (lf 1144019871287689390)) (lf 15101305037) (lf 3162395)) (node (node (lf 10805829783) (lf 1116994970222805020) (lf 10805829783) (lf 10805829783)) (node (lf 15637995717) (lf 8560181037701221892104) (lf 15637995717) (lf 15637995717)) (lf 1859747) (lf 3424597))) (node (node (node (lf 1335443) (lf 3489890315) (lf 1335443) (lf 1335443)) (node (lf 32438613270563) (lf 963864884029063212) (lf 32438613270563) (lf 32438613270563)) (node (lf 12396644407632502292496) (lf 8191327227616722354196) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 1892527)) (node (node (lf 647185) (lf 17046683700) (lf 647185) (lf 647185)) (node (lf 11437512780695877238806) (lf 1026938369496236086) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 135804116066455) (lf 8560181054193896308774) (lf 135804116066455) (lf 135804116066455)) (lf 16376496348)) (node (node (lf 47832446984211) (lf 126450682626076) (lf 47832446984211) (lf 47832446984211)) (node (lf 5033746499) (lf 7453115184498247565320) (lf 5033746499) (lf 5033746499)) (lf 105785658223678075989245982) (lf 3260711)) (node (node (lf 123708011454609) (lf 963886874261880860) (lf 123708011454609) (lf 123708011454609)) (node (lf 15638077577) (lf 7674512144379207122956) (lf 15638077577) (lf 15638077577)) (lf 1892455) (lf 3277151))) (node (node (node (lf 11074084997) (lf 131950724382772) (lf 11074084997) (lf 11074084997)) (node (lf 26941055082509) (lf 117653515976756) (lf 26941055082509) (lf 26941055082509)) (node (lf 8855446076609906966672) (lf 738675004505620506) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 811059)) (node (node (lf 7600842271574581133446) (lf 126456722931776) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 102816283967642) (lf 8855392020763685584954) (lf 102816283967642) (lf 102816283967642)) (node (lf 14564384981) (lf 936859785516154954) (lf 14564384981) (lf 14564384981)) (lf 3350935)) (node (node (lf 85232590831888008332066826) (lf 1144008871808172060) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 11953940565911115702338) (lf 6051252706886319079432) (lf 11953940565911115702338) (lf 11953940565911115702338)) (lf 9371950412022486253726) (lf 3473717)) (node (node (lf 11476983971) (lf 1144039658134208540) (lf 11476983971) (lf 11476983971)) (node (lf 14698504387) (lf 7231862344203410636812) (lf 14698504387) (lf 14698504387)) (lf 16577781927) (lf 3457383))) (node (node (node (lf 1122313) (lf 15033171996) (lf 1122313) (lf 1122313)) (node (lf 4228243495) (lf 1026926274868150324) (lf 4228243495) (lf 4228243495)) (node (lf 48933972254741) (lf 7453232291282698944544) (lf 48933972254741) (lf 48933972254741)) (lf 8523817079)) (node (node (lf 14026940553) (lf 136353669906516) (lf 14026940553) (lf 14026940553)) (node (lf 35738356211759) (lf 9150566962934502342742) (lf 35738356211759) (lf 35738356211759)) (lf 122610379350219) (lf 3211535)) (node (node (lf 18143888187405) (lf 112155286749212) (lf 18143888187405) (lf 18143888187405)) (node (lf 125907840311429) (lf 7969741112153366380552) (lf 125907840311429) (lf 125907840311429)) (lf 1013431976714764496) (lf 3227975)) (node (node (lf 125905692565637) (lf 119852807651368) (lf 125905692565637) (lf 125905692565637)) (node (lf 130305886871693) (lf 8560145011103226118156) (lf 130305886871693) (lf 130305886871693)) (lf 13282196226605860044840) (lf 3408249)))) (node (node (node (node (lf 548899) (lf 1105972) (lf 548899) (lf 548899)) (node (lf 22542605918217) (lf 1035953265466703912) (lf 22542605918217) (lf 22542605918217)) (node (lf 14966989007) (lf 8560027921910960783380) (lf 14966989007) (lf 14966989007)) (lf 16175177933)) (node (node (lf 81000834017453136398098442) (lf 442420) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 3557187619) (lf 1144037459110920244) (lf 3557187619) (lf 3557187619)) (node (lf 103367511432038939215151174) (lf 999890383049981990) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 206716307046488)) (node (node (lf 46732801122323) (lf 131956831289446) (lf 46732801122323) (lf 46732801122323)) (node (lf 1581121) (lf 9150666050922397696102) (lf 1581121) (lf 1581121)) (lf 53332690034775) (lf 3293467)) (node (node (lf 12819095707) (lf 1008911876090232860) (lf 12819095707) (lf 12819095707)) (node (lf 14027382921) (lf 5534689831825006821388) (lf 14027382921) (lf 14027382921)) (lf 1603338648727339044) (lf 3424599))) (node (node (node (lf 1089541) (lf 125353654517788) (lf 1089541) (lf 1089541)) (node (lf 11745468587) (lf 1035922479140732972) (lf 11745468587) (lf 11745468587)) (node (lf 14027448525) (lf 828753600967917590) (lf 14027448525) (lf 14027448525)) (lf 1974385)) (node (node (lf 647215) (lf 14227767350) (lf 647215) (lf 647215)) (node (lf 2031801) (lf 1144034160575987766) (lf 2031801) (lf 2031801)) (node (lf 9076770979996205891734) (lf 8560262118987189125158) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 1720444884563509310)) (node (node (lf 10256777044239291965446) (lf 94561490010140) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 14161584323) (lf 5903624711100845686792) (lf 14161584323) (lf 14161584323)) (lf 123710025195679) (lf 3457321)) (node (node (lf 1008911880453079184) (lf 1144030862041055260) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1044953874094915720) (lf 6051207673089068548108) (lf 1044953874094915720) (lf 1044953874094915720)) (lf 13208400238713586335782) (lf 3440993))) (node (node (node (lf 13221601413) (lf 1117018061242564708) (lf 13221601413) (lf 13221601413)) (node (lf 130303739076749) (lf 864793387331960884) (lf 130303739076749) (lf 130303739076749)) (node (lf 14430150867) (lf 828753601236353050) (lf 14430150867) (lf 14430150867)) (lf 2007219)) (node (node (lf 3288473613) (lf 123158993305676) (lf 3288473613) (lf 3288473613)) (node (lf 483373) (lf 8412724206189379584058) (lf 483373) (lf 483373)) (node (lf 16711885015) (lf 8191327254005001420868) (lf 16711885015) (lf 16711885015)) (lf 3178761)) (node (node (lf 120409073901723) (lf 112155286732828) (lf 120409073901723) (lf 120409073901723)) (node (lf 11953940565911115702276) (lf 6125057697579801018376) (lf 11953940565911115702276) (lf 11953940565911115702276)) (lf 53332689952801) (lf 3473719)) (node (node (lf 15235113123) (lf 1144046255204073500) (lf 15235113123) (lf 15235113123)) (node (lf 44535388921869) (lf 747674507178983436) (lf 44535388921869) (lf 44535388921869)) (lf 62129454243941) (lf 3285391))) (node (node (node (lf 1188972292462395396) (lf 16643981340) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 12819226791) (lf 1144019866924613684) (lf 12819226791) (lf 12819226791)) (node (lf 1531272257522401300) (lf 747687701318516772) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 8523800679)) (node (node (lf 1543675923) (lf 125358687682646) (lf 1543675923) (lf 1543675923)) (node (lf 69823216672799) (lf 8855464093750886432854) (lf 69823216672799) (lf 69823216672799)) (lf 122610245066955) (lf 3326223)) (node (node (lf 1302559) (lf 125351036895260) (lf 1302559) (lf 1302559)) (node (lf 12027664488512300269574) (lf 101164196954120) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 1859683) (lf 3162443)) (node (node (lf 125355399856260) (lf 136347495333928) (lf 125355399856260) (lf 125355399856260)) (node (lf 121509793800333) (lf 8191029990041315360788) (lf 121509793800333) (lf 121509793800333)) (lf 16712016103) (lf 3506553)))) (node (node (node (node (lf 1335429) (lf 12886007872) (lf 1335429) (lf 1335429)) (node (lf 57727112241161) (lf 1080990361923141672) (lf 57727112241161) (lf 57727112241161)) (node (lf 1695947) (lf 8560036929110215540756) (lf 1695947) (lf 1695947)) (lf 15906480301)) (node (node (lf 112711552835717) (lf 14227767348) (lf 112711552835717) (lf 112711552835717)) (node (lf 12550824099) (lf 1080990361923141684) (lf 12550824099) (lf 12550824099)) (node (lf 122610110881943) (lf 891813892429758502) (lf 122610110881943) (lf 122610110881943)) (lf 1121531563521933528)) (node (node (lf 10182981059645083369476) (lf 94560953106460) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 106115624272032) (lf 5460866824533992112136) (lf 106115624272032) (lf 106115624272032)) (lf 53332690001951) (lf 3244321)) (node (node (lf 14966841503) (lf 1116998268757737500) (lf 14966841503) (lf 14966841503)) (node (lf 14564335813) (lf 6124985642184786214924) (lf 14564335813) (lf 14564335813)) (lf 125909316706469) (lf 3227993))) (node (node (node (lf 4630585349) (lf 9328574504) (lf 4630585349) (lf 4630585349)) (node (lf 12550758563) (lf 7896161321232462676012) (lf 12550758563) (lf 12550758563)) (node (lf 16174948557) (lf 7969930271034297679894) (lf 16174948557) (lf 16174948557)) (lf 1657386792259289136)) (node (node (lf 1433745) (lf 15435874358) (lf 1433745) (lf 1433745)) (node (lf 34638576050203) (lf 1144040757645852726) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332287348821) (lf 1044939574134423600) (lf 53332287348821) (lf 53332287348821)) (lf 140204243140798)) (node (node (lf 963857191810515078) (lf 918828887084204060) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 15235342531) (lf 8191020976244990836744) (lf 15235342531) (lf 15235342531)) (lf 122610245099679) (lf 3309867)) (node (node (lf 2885984291) (lf 1008926169741606940) (lf 2885984291) (lf 2885984291)) (node (lf 50033081294923) (lf 7010456379322219577356) (lf 50033081294923) (lf 50033081294923)) (lf 16577798375) (lf 3375461))) (node (node (node (lf 73735) (lf 11543085084) (lf 73735) (lf 73735)) (node (lf 1062944631225090188) (lf 1008908577555300404) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14698602707) (lf 972878684917268506) (lf 14698602707) (lf 14698602707)) (lf 1859795)) (node (node (lf 5435957257) (lf 136353133035596) (lf 5435957257) (lf 5435957257)) (node (lf 532509) (lf 8412679184486756958292) (lf 532509) (lf 532509)) (node (lf 16711950553) (lf 8560262142076933308496) (lf 16711950553) (lf 16711950553)) (lf 3293449)) (node (node (lf 981886983952621706) (lf 123151745187868) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 125907840311491) (lf 7305649318299359805448) (lf 125907840311491) (lf 125907840311491)) (lf 1585320401054597152) (lf 3350935)) (node (node (lf 55528894275619) (lf 1008900880973791272) (lf 55528894275619) (lf 55528894275619)) (node (lf 1495239061920055308) (lf 7010528436916257636364) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 62129454243881) (lf 3457393))) (node (node (node (lf 221195) (lf 442408) (lf 221195) (lf 221195)) (node (lf 35737416622125) (lf 1035944469373550644) (lf 35737416622125) (lf 35737416622125)) (node (lf 119311307415701) (lf 8560036937906308562980) (lf 119311307415701) (lf 119311307415701)) (lf 7986798647)) (node (node (lf 10134659219) (lf 139652339056726) (lf 10134659219) (lf 10134659219)) (node (lf 106115691405487) (lf 8412724223781565628506) (lf 106115691405487) (lf 106115691405487)) (lf 999920078253867162) (lf 3277077)) (node (node (lf 6375612447) (lf 864793387331960860) (lf 6375612447) (lf 6375612447)) (node (lf 13893165251) (lf 999873890375565320) (lf 13893165251) (lf 13893165251)) (lf 6913024067) (lf 3391821)) (node (node (lf 56628540153895) (lf 125351036895272) (lf 56628540153895) (lf 56628540153895)) (node (lf 8707854109071898132620) (lf 7010456383720266088468) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 16712081641) (lf 3416479))))))
set_option maxRecDepth 524288 in
private def p28169 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa2a706c069031e3832715c61f07f137360c1806305523732615c569185538a602981229c4f064c2b381b29c4b159c0da438980da0e22711c54b0a9a117c2814e218c2609723aec7b10eb91df63af877c8e1f1fec3874e1f81ee04c270ec03106e5386e0b881a69c33063c09e473b831e033a379c73b046902e637980b89aeb012c0338d749c2f013c6874e15882e033a03dc027003e01ea394c7290129384e4b582f112fd384622385749c1b383409e4e0f80d204fc706c01d1aa51bfe3eb86fe9c170c640d24e09810236926c6c76b0dad357e6e081aa8ef30cbc1e2476f84d6357a376c7fd0ef101d602f80b90dda1fec36b8075000e07ea378c0b91b1a04ca039c0b90dda1bc43fd87eb0dae1dbc039800906ed01e603c8e079b4e06aa701c18300fe380a702c551085d1cc615487309c0703ec1548da49c0311040674dff80720252364c0dd081a1b226fec40700be0cbc1bc4dfb80be0de26fcc0b90dda1fec3c184309bef017c00480728def1bdc05c4df580be04ca682c5571a0937ce36d87868d93089c02f86c88d9b1b341be4df18dda02e20fdc1fb04091f963ff87e50ca137be3c1842e9bdb036c6f5c05f00f137a602c81229bcf1b6c3a24de59b0a01e26f1c0db0436099c3984de180be01ca6efc05f007e01ca6cbc319051d35c62ab84328e63017c6cb87b10e62080c00980071ae1365e02f86df0e16365a3adc7d70eb535de05c8d770355377638387129af7006405c8d7b0d891cfe3d8873e9bb701a40ce849f027d1d963f587648eeb1d7c3ba47298e5202e26ecc05504a6375e0e481f08ddf1bbc05c4d05817210cc68286ec9bab00ec02f80db02c601cc37d811a9ba7369c0d24dd180be034c04880731b9f1b6c3734dcd81f604c2118c2bf0461372e22a851709d1372628b8b0a9b8f114c2384dc5810208c26e1c7370fe93706383871e9b7f019c0268d529b7b1e2c3af86ea8e6f1f8439b4d59817235640394dbb870e12ea3dbc7b70ab936e633786929b6f20143d2c7ff0f491fc63f987f08deb1bd405c47998f321ef4405478d8ffe1e326dac6790a3a1ada6d9c197062936c62ec8cfc9003200c4008d4c8df71bec3fe86d89b5f10640674dad884a152a367c0e70d9d24ee16a893a9b5701a40cd813c8e7702e46bd873a8e731fec39c4da98aca12da396c7eb0e59369e38f86db8fd61b6a6d2c0610172363409c4d958e76365414646e58ffa1b926adcd5b0519368e67587be9b43165c6b2c6511aca1efa6ccc08100c607046cc82330e56367e3fe873a9b13018c6cc47298dda1fec37146cf810a012c05046cd8eea02e436786f68d871ca439886c30d9a1b5c3b98d889b3b1bc405c46c981721bb437886c30d921b5c3b78d899b1201d26cdc7eb0edd36660e082049b2f01c400281309b2b1ff43a14d93809a01ea6c8c08b1b1f104c0674d8b9b1602e2383c7eb0e0d363638387eb0de1362e3798d1d02611d2636687489b1300241bc4d57810a355a381c7fb0e05361e0388d85817235666ac86d69b0709dc105c06b04151c563eb87149adb35b43944d81830204c26bfc7fb0e511c463fe87108ed71fec3b54d7d81721c446bdc7fd0ddd35e638d81a69aef356438d415f810e057a6bac0e700f535ce07f813c8e131c243eb872e9ae304c40388d6f8e0635b63fd86d69ad7069408d8d698e3a359e3fe86fa9acb200c3f14d638d9a1cc26b0c0e3034907ee39880b90d9a1bd20f9c1f3003e07ea0b0c08702c1357e0e0820282c3041c0b04d5d8516356e05c87411ab31fec3764d5780a602823efc06b04ee071c10546d18da21f7a6aac021006607c26a9c0ed00f533be0438160862319bc677430f8622032418747598cd60d8428884828da71b4c3ac4d5183a2074c3324d4f8cce13742fb869e8dab1b544004d4d8cde1ada3a6c7ff0e991b5636a87ed0d29352e33786949a93346c01a4d478f1e11ca6a2c67b0d6d1d4e40187529a87114c239478f8fe61e3a6a0c6670bfe1a7a3f3c6510f4e1fcc3f3479590061e5269fc273048134f6288861b06da0fe269dc6110a160f2c1fc4d398d6618ec40088030fb134de3488d358ab61ede3f887f30f6d34ce33485a50d5a120a698c67b05e20ab2697c45108e134b60e581c9059d34ae18182ca9a53040c09144b9867612e2693c123005e07da692c7290ff61d02691c421033a12ac2a34d218182032c0d94d1f8ee234763eb8708828b067425681449a37072c0e686649a331a0c34385449a2f01b434f86850d0e0e22617c425019d30ae20b8d1497ef30bc5fb8493185534560c985468d4b1a143524d1381da34460c781b29a1f03b43d4c06700f5100e3fd87a8824b03fc09241b98a1e100a0dac1b9017a06d2353c4df0d4d343630f86ae9a17199c3534d098cce1a0c3514d07885e1dac682c7fb0f0512e6045841b07a112ce25c865b0965340e2b586ae9a0315843574cff832606cc2b186ae8a930e2c25943e181160cd41f045458a92032c2a243e187c2104c1e84cfd8d26165c67dc7ef0f831ffc3e04cf98c3e33de28786ae99eb17441094cf3887211240674cf18cde174c2ea8cef8d2633b635a87ed19d7200c4004af3821e0572572c65f0cb6174c13c820a95c32b8457284c115e52b8626184c515c133a633a869499cf116c22e80348427073c138821299cb145c671c45509cd) (q (ReplayFast.packedGroup 6 0x3c863dd880a8f1f12fc6da84730f1e201a78fc50d090504b6080815a824f04b400e81269e3b11642414f1b8c1a1aba78cc6130d5d3c5e34f86590b4d3c56284845909093c4e3c687c10b2a19342384f1188a21e342384f0f88b21222786c5fb0b493c2e22b84869e13115c2424f0784760b3a77fc50b1dfd351e3da855a9a670d9c69944eb8a3613aa3d3c4531a8e1e9a782c7630f0938d628586691c693c0e2c4858700693c0622c84fc9dff0f2c27e4efd89b215ba77dc6030d5d3be611d82c89def13746a04ef59b961e9c779c7f10d293bc620b844d019d3bbe22984ec9b6709cc1628db29ddb018c3b98d9b1ac6367400782049dd7021407480ce9dd300740f84ee78a16140a772c05701450bf615f82fc9dc701640fb4ee18dca1db276fc32f1dbb0de46c680709db7064c0788e149db305bc0484ed7807e0374113807085f309a418c86f50eba0be276ac0d707b2011404a4ed3807e0de4768cd8d1bc13b3e283850f02ba00740514ecd8096028a765c1071c3114ee043853b0a6a033c012815c9d930654083815a9d8f13e45794e7f812239fc0d34ec5832a04f26e9c31902fa374a761c187055204c2760c5a106e60e9428484849d7f117c283853109f93af606c804507b6025273cc60f1cf11c9e0ad815f021e13f20f5c245037e3652090c6fd0e4e1b1c0f581209d77124409c4e398b1e38e275cc0310206041475bc3890b9317242e686649d6b144433586ae867f0cfc19e86648de7020413682bf0de53ace28783f89d6335b41024dcd8552373438482029d5f145c0d34ead85c2046a755c42107113aa60b281a49d4f102c3de4ea580d2066c0674ea38d1214e435f4ea180720f6c74fcde11d3b373c0494e9b833a04f274cc6110c153a5e00e87a89af31c0c6bc4e958b0a169239dc0690e753a4e18080ce9d23067c6174e8f8c6a3a362c5860a9d17133c22b87589d1315642174e8786560dda312c625019d3a16246813e9d07184c12f4e8181fe04fa71ec19b00d238f273fc6e50e3939f61028e7b802e0de2738c4251ce130be13d8c2e9cf3161430541eb868e07aa73bc6fd0dcd39d6306860a9ce737cc2174e718d7a3962737c59d0cc939b636d8de09ccf1bf43728e669cd70f6c0494e698a221212733c11b05c20242732c559034d00660998d1d00310fd607583f50145398e2d186ae9cc31ef437b86d70eea01c400483769cbf199c3574dc18aaa12440d38dc102653976102872b0e661d8c3ba875f06aa0dec26085ec9cb71ef46bc4e5984f618d272bc46f0239395619983889ca7070439c823505760c3212bc2570d5d394615d814c9c9f346c0fc4e4d8db601c2725c04f0f5139262d98e4786560de2722c4150711390e309825a9c5f15e467e4e1f888e191221fc43f0c8936561328d950465380e30886ae9bff1af46fdc27b062537d615d8317061937c607881b286730ce419b86649bc706143de4dd5809a1ea26e8c7bb0ab53666018813e80f3017c03c472980fa1ca20fdc06303f51b2604186c88d8701943614231810208c26cbc0df085d35c62058d709b2709a46cb477981061de2693c26f1c05345e07c8dd4900701f46e847ff8cce345a3fec0591a4d1fee0bd8e1e8fe705ec6fa47eb82f6378a3f4c4091bf51f8e03e8dfe8fc309ac6cc414580d205123ebc05902591a9e33386a680e3017c038407780be01da0a6c07f0299080e0318202812b01f404a4233810208ca0a7c07f029d054e03f815286f701941bd437980ca0de2048c07d01210f0e04183c286ef01941bb437d80ca0df20a8c07f02a108260318208840b018c102420780c6081a09cc061027104ce0308132826b018409a413780c204da098c06102610f0604183c0812701f4049409780fa025a11ac08104690f1604183c48fab199c71747d380d2364a3e6c7f30f991e5e3f987968eab1fcc3aa47c38fe61f0a3bfc7ff0efd1b1e3f586c68fa31fac3e8479f8fd61e7a393c7eb0e4d1bf63f586fc8f7b1fec6f846c18ff61b023bbc7fb0eed1eee3de87ba8f271ef43c947818f7a1e023e7c7e10f9d1f163f087c48d97200c36547c990061f223afc75f0fa91ece3af87b28f471d7c3d1478b8ebe1e2a3b4c75f0ed11ec63d887d28f5f1f5c3d747a18fae1e82390c7d70e411b163fe86c48ec71ff43b147258ffa1c92328c7e90ca11b2e3f1865080331b2c00c46c78d8e0062362c6c500311b0636080189ba7036c02f8dd29c830afc0c1826d05f11dbe031876e9b0303ec0308d809c7705e471d4d4f8d0a353a69fc0891a7d1a9633386a49c7f016469443d181160f42054c0850151029604280a48b4f19a42d34cf580d633d2107c06b041d0836035820c842301ac10842418112090234fc6670d3d12163358484827b01a409e414380d2050a051c0850145028604280a0814f0214053414180d2050209fc069027d169633485a48b5b19a42d645a98cd216a22d5c6690b55122e335848a890f19ac24344838cd6120a244c66b09111a8633386a08d47199c3514af3810e2bca0aec08702b9056e043815a842701ac1094e3d84f636ba6a9c0690096354a6e9cdd300e135ce0c780691ae538ee03f80f902c6053203cc55900f138e62c680349c6f18343224e358c361aba70cc0691c3138ce30f825a9c5f135c7174e3188de22da717c6870d3d38b613480e10632) (ReplayFast.packedGroup 6 0x64c7b24f3381f63cca76cc0411db110fe30b843e9d430364750423184da08c26b8c0e31ae1364e0708d92900700e44014edf8a1a3b7a814c1d1041d3fde2038ff69feb06647fa502783323fa27edc0411fb53dce2878f72a04b063c09f50238bae3ca27a2c2791e8937fe0cf8dfe9d8b041c76247fb80c21fea3f1c0d30fc53b1e0cc8ec687eb014c1fa5021884a407e13a80cea03b10a42ad501b8cba0b2280cc1c7041521260f28848a02f133c24150158bb6078c794473584563ca43e08734823f11bc08f5013805e00740fb407380e6000c0088db6a023071c107500f8cc2174a806c5850c1e169a805c0dd0d8540266b78de0a00f0cac1bd500581d6029a76ec2451c591b0e76e86c2a00710940cf86bd0a954006286848491bb244c46e834911d93cfe01c8f3e985f019c0738c2e9fff15642194ecd81ce3b32092c04d02493ff649f8949069225027fdc1c903e93fe622c84fe825b06640964ff7865a0f541e04fdd859e0c5279fc0d31e7e01c263dcc7b04363f72024c0490b260d4a7fac41d09f6152a7f9cff31fea24dc0f289489feb07840f189609fe7247c49681e712413fc60cd83129fdf08ec12d4ddd9bba054a7f6c07f01f606046bd4121808e04827f1c16f1fc53fae30d866919ed1b5636a86b29fd313ec0ae4f6b9b8a1cfc7b54fe783123f9624a81329fc7093c0484fe185ba0a327efc50b07fd3f7610b8c829fb705bc06a80929fb301040b4811c9cef010406a8e769faf0aa43f54fd5849e02527e9c5830b493f4633986949f9f07040fd4d8984d636227e6c8011b712e4630c86ae96631a0c34f46cb82f606aa0e2cb9107b22cc20e1c1c503861b2a7e5c7711b3634746ce800d02652e062c185a696e72e045b94fc984de1cc27d3c17b172d39de0b78e76969319bc3594b378f6e1a5a59ac32f07812c8e28486ae96432c8459b8b1f02ca2cd2590cb21164605a45a44b2182de058c5904e77812639dc08e481f9f4e207a76ec017000e3b727e3c6830d413f1630a85a49f8700fc6f08fc186a63efe3b186d89f7b15e42ca4ee19dc2024a7dac2931f6930c62498c309da70cac7694fbb8dba1e842644c7b98f608846494fb9852607946d04b7d842a085c5be4fb79bce0a327dac5791e5219fc6b24fb38ec60d427d8c6850e1317dc34f413984121c2409c46b78d6e37466e8880a970308545c04faf96a208745a94fad843e089c6344fab86060c927d4cc23167a087c60c4fa785b6205a640c21b042e32027d2c5830ba53e8e27a83d09bef1b743b88df706ed1b0e361820483b3197c33181d89f4310bc726ce4d0f0d31d63b2877a98e731d410d8c729f3f0fac7cec33507a13e6e07c8169029d3e666a8820a9f2f13940a94f9580c2062437a4f9389f612e2253c10b094e04fa7c8c6050cc9304e4538871023223a25facc0d1826124c5fa4f8f80d6083401580ce9f1b19c43484e45876e39141dd475989ba1d627c5c64f054d1d460c88f3c8e9f0794153874f0ea21f143c985970c9a11ca200c3cb08013e0e2c18f828f031e043e34f898a36139a1b5c35b06d600d270ec01d1c3902a602b80a89d1b022c0448e8c8f871f0c3ee4f878116006c044802b1cf207da758ceb100e11e563ca84989f0b031c062808b0112196434286831ee93e0e2fa85a49f03135c5ff4f7f8d0a1a827bec02b04153dee21e85749ee7022c04286111ee519463288f798f2611c27bbc6150d5d3dd6305860d0c692f162838bc49ee710f41ff4f6f810a022412e82590c3a2efa76fc4d909052ff6042808917f9312e356825c980b30040b28b9c978b022c04385350a012ef60448bbd178a05940b48c04978b2ef404280891742058c5e24c498bd21a4a424c5e50b2d2046408881b0232208a419c8491ee620ca424c2d91091301e00d802b03e116ee2dd866497fb186412e4bbd810a02240438bbd189205bc5fe4bc7881a3b7a5dfc01b005607da369c6d30d251fe63fc8f6f180e05a45e347f9977e312a369c6d30ff13dce16a88309ee300e46f08dcf0fc52ffe34386a290930b8c4244bbf97fe05bc5df4f6f82c605945d34f6d80ae02920ebc1d503ae19927b5c08104ca1bd27b4c1c704193d9e2a680bd089d0cde19b84570bea0dca7b2c5670a993d8e041840f0f793d861138ca89ebf09bc0c58d9c9ebb154c2964f5b832e0b140ad4f598cee1ad27abc191019d3d560c980ce9ea70724120480190021fb2274c45309d133ee2cd8cfb0d253d4679e80cf010e0b3a7a7c3d707aa2ea27a6c63d1da31b443fa4db79da20dda325cdb709d10ac607880e9175d0aae155864b05613d2e01c83d701253d2627283c09e8f01640944f458ba208327a1c18101f605327a0cdf308613cfe6e780909caf011c72b4f3d811209cc0674f3b88de131a37dc46f0df63782187c10d058633bc29e830e9e7303dc07d8b988df71bec08e4f37821a33ba378c0610de13cd607b81691e6706040a68ddd02653cc602e8f2f8b4207da796c61f013a097269fc265037e09141194aa389422a6e0ca8a99820e04fa4fbc197058a09cc18649f5858a34fa4f8c9f513e227dc2f28a9a93e317a42f189f093eb2a8c4fa85e715313cae25f8cb48f1f1e3c25f851d1e4e0b9c3c683230f6a06842ae4f298af2165a793c451097e11ca792c5b71e471f243df478f88a21e3a6d0c5791b41))) (q (q (ReplayFast.packedGroup 6 0x1742d24e6b808a39aa878c661039643c2774c02f1dd144be19a8034a25b04cc00687bca25703dc0995113898a231a65ec2b7064d0d061a083d0990302f48894881857e22025bbc03b1bc12d6e5bb8b5b190231e2655c10b0cc9325e2c2860b1bae169a5bbccbd16ed2dfe65f8b89043632aa5b8cb7f192e089c5b84b7f843a087c5bf4ced8cde33b236ac66f0da92bbe28e8aee997b088410a8b68970b0acc6854905970a32f410d8ca89203228c29288a0919b0ba446648f391e6240429288f491ff241428b88fe96ef323c6408b7680e7019403951298206041433251278c26397a892c1930a9944868908c8f043e2dda698c1ff1a61448e34e8cca8de707043795121843a089c5b4511f8cd23c623f8c7f11691447635d86649d270bfc749511b88420ee21f2c3e50d5d12c625b8e9b096142061dc90810f512a7e2ec85e3153d44661278f3ea22f02fc05e8312a22b0acc3504ea386063a8a24cc67909321aca384c68509be1c22325c6790a4a115432586b29ef7137c7bd51138182153a6b2c4df0d3d2b7e6b2902286130c2413a82c88f33130c56f44998f321262400c66f10013bce6da8ef3100d28fe26184c5147d1e563ca87ec9deb130c77a5111899e3c22273c3bd09cd443e6de842ea21b178c4764f6b84ca3daa885c4c111e9442605c87af0a511d3e2f2874ea20f134478449f98bee1f524f3c9e705c227e24f3c9e71475441625f9082a2071a1c26b8d4091e7146c28e88f2a203078c43e50ff83fe16da87ec41d0a8d380621b8e00a1f700cc2344f8185663e0287cc33f071143de833859aa1eb014c09450f384f23e62878c5a500ba07c2877c0c10a9943b62fe8b3099db33b434a4ef58ce63bd2875c4250a8d43a62fe87d4a1cf042c0a050e58196113a871c80521454386143863ca1bf17a485f50a38cf2428a86ec7f50f9e16da786c6151e19435e34590d6a1b709e410550d98d821d841a945838b0616a286bc3870ba52a4628a8689218113b62738a9109d934d669a8694a10b432c1644abf8cde19d43388abe9523051c8424a8b8cea19cc5274a85950a2a4428b8a8a950b147428d8a84a1ab229426188a0a1a70b2c16680892195421628a9084a1a3021c04482cca19f115c83b50cd8182151a865c29f054200d2842d085218143260668546a18f0b24862c6070cc9430e08e8d69034d430618186be9eef19a47bb4d478a2e351c672501788ae405a85fcf4d1b7142f622b84d10905418630d9060a0d3115c83450a98c1242a285dc5d50b49428617189ca95db146c57649df83ce07944ef506989a241a257ac5250a362bd251bd0a1146d42e6172896895e3149457850b78cc20b224fcc1e313f142d63458664a12f07845094f799ef21f1a515c15d059d24f649e8a2b212d24f616d82e3127925261718948a0eb41d434850b385c22512858c5ff1a1542be01087a8a15b12545d950ab945a0b944ac50a98606406a853c7b10ee5279e0f289e6a14b0b944a850a38a3a1aca850c2e512c5427e172896082af055c18584ff0cb61afa6d8c5790ce236c284ec0c90361426e16d8960a133117c258493d85c224f284bc93705ba255284ac4df1a812c263388b08a12713042628af094570b7c515509185c225024a4c2e11291423e16f82e314570b94515508d80aa028a845c2e31365266e16d899aa1130dac2d2508783ca3ca2842c65d1a552c262ec869295f32c2425f8af8a1070d246975081876601441dc501ba0361afa83fc2cf20fb0b240cb815ca0f7027c12e50799ae612ca83bc6890cc941d63f787a519c929d629284e6933f267c53a4aed8a3a2bb2779c66f1de541ce08081229a8f1e946a3446188c200d2838c67b05e21ad2837c031004204a2836c3a50add41ae2878e5ea0d31a1c25850678f261f1a1a1c343066a1692832c96305be29c2831c5dd20ba1fc63f888069f1b17747c6506186c63e0a82cc195020e05724cfc2e305b6267a53ac96705be29d24cec99d14e526d617189b4a087416482147a78f4e41527e9c5f31fa5417e17189d6a0bb19dc359505ba04618f410a85b6933b0b8c16d899ca0b30b8c16d89a0a0af046443c4f35892a3cd282ac4531f11414e01a82a108c61992828cf130fdd413e32e82caa09b0b8c4b6504b804207da824c4c508ed20064008694a08f17fc21f5045887a137c2b74a7392ca0b7c539504392d20b7c53b436f86de41060f785aa8fe31fc46dc503f831a033a4cbc2e305b6265a81ec95f05be29b2534c11910dd295e3f7869092ff25fc52b499394d20b8c16d899294d3256416f8a6894cb299416c8964a0771a0c35f5039820204aa81bc4c311c540d616a886494bf297c819c2e305aa261a52fca5f05b2257a4c0c2d505c6260252cc95905b229624bfc2db05c60b544bf4a558cde19d452a503194c20b644b04a5794ae40be16f82d312a5295e4aa82d914ad3e8606f8fa09d8301747604e7f81aa39fa6e0c17f1b811bce0c186f280f3037c03c411f808e047a816c0df1ffd3f8e0708fe29f5b19dc2da4df781be37da639cfad18e53d7e0318f5ea057036c0d34f67882e3d9a7aec40b1eb90c3e0cf830e85fb09b417e453b833214ea6e6c26f1b993ae62118eb8985f02146174fef8c263fba7ecc0f91fb13f560218fd49f2f06147cb44018a16100275dc1891d7539ae06c8e6a9ecb) (ReplayFast.packedGroup 6 0x92e1b183fa805b031c061808b010e388a011c6a1018e00b42ea80230faa0e22094c21f044e3062011c6a1018e008c0458085005a00a400d80890056021c2ea88431efe1ffc6a78833059e434c1c9838d0252198418e83fb10423dbc40881f10b52092a421c5d50d0a4452125c24b108d1d7e3098e8c8be300e42f88a530ebe1b82350c6a110852f0626e869e90b730145fc4859978231140b48c008d431a8442c82b28d4317547c286a090b320cc01180c3018e02ec06285d51efa022404390d106063f74330900f1ee9215e10f8227044a31da421c8432082215c2ed85e510b2188442d51f982d22f0a807c65d201d303e3af8732908f02140458c0f184e164c4238bac849702147a7824aa3ef02140448ba1173a09145d151f5973a164c5d4424b811602141fd8089049530862a685070a05092e6088c21175e092c6144f75818e031404580891ee947ce0b281a68a0b117c28251f1806600c415151a58c36169227ec03108ca3b9c8d284fca3df00d40ac90d2a3db00c411d82a11cf20b3c20f815907a14106044808b1cf10dc630e8371208147ae20f8e58a3d3225c45b91e78232218a8f2c0f7031204ca84bc4fb1a29291618e8dfe93bf0b84401478193be425c52243df87be1e042cd51e38ed61e6a8f0c3950add477e1718868a3bb36348af4e2f854a38ba8edc76b0ec1341e2048d0722bd0fce1f98ee4a3b312ac8cb4ee181b2457c1eb8ee0a3af061c89551d581be377a8e9c4c51215474656b8b0aa2af112c32248ff808e455a479c8f311fe243a8c0c511230143fe33f90fea39f0b1c76390c6a24704048134cd586060c8264cd12319a9295e7898a56990f03b40d94b7388be0d0214cc1ff05312d966438b7316c9321e64c821b042e321a64ccc7f044232628cfc0dd044e18e48cf51cd8aae06a28d7c05f01ba099405c4de7a35e08846f34b238cd62c8a5a4c51b169134de33985171a6d430e07b817b21853f06283815c98eb0cb41e18c7506a5029602580a49d67016c2414cd18cea3122601c61304760b341648661021a409c3054bfb8c3616b25dec101020a13fa5ddc5d70cee34e2221c4431d652c5e044827519a12c4e0b7816317752c461378206961f124c8a3488d807e0cb41ec8fc114a5092e12583d91119294e0698070944f317c35f4a218a22122a50fc4db0d3d286e5cf8a1997f605946014a178bc22c4450d8a230bae28822f0c5e1143e28642ee8a1683c7078c52981e11479078e0f281e3144d287e2ec85e3143d17862f085e70bd22c3a588cb171626177c5884b178bb6179458b4847906e211c1258bbc9efb3df40674bdd84362f728d7c03d235d472e1138deaa3931c843a351c7843645128e2c02f0245470e01c8090a38303ec09951bfa252048a8dec0fb029d075e0eb8240a377107427d8f9c8e4f065c1628726a37310747ce51b782f645328dac1cf0b8608328d9c24904ca0a2a8c3c5a1230d379e6f3828aa36309a46bb51af844201c28d6c721035546ae24984c6a3530cbc2068378a34f00e46f051a58332056a8d1c19d0285225644a808f11c1357e0bd8d5f026146861d18574a33f0994147519d8ed21baa8cdc04f03ee07c430e85a4a3332294450851d115d39960718e6484e3073c138820aa32f106c19d83889ddb3bb41bc8011002e07ea157c06100c60aba8cac61904b5464e1e58ee6a323141c29a84fe8d671484359518f84f208428c6c19b028538be3388e2ea31703747db8070a313101c218518780ba07e2779c4c31de5461676284baa30710741e851818c22397a8bfd17b22ed1f0e31d87c30b292b5e56b82f3157145f6188917b85ce0c828bcc7cf101145de7ac8da3204545d602e912ea29713048a5517389ca315a805c267201545c63e0878d0b360a9423a4d8f831a021c0788d8ea2df017c6c3516d9aa2083a89bc03b01f2058c06d814f226e3782024c3d5009145ae1c491698066083a8b3c189092244aa8b2c4111d0d458e20484931d0d38560778067033e38528b0c08904e2033a8afc40d065e0dda8aec0f902f2053a74fc3d91d3d456e08390268df700ec37d5159830204ca8abc32b22ab11bc1a8515381d6104c1f380a300420f427fcc5091ff1331e65282a9198d454606e8070a29f1b746f04dcb8292372a239d0a909f903f607e80f708e50a6614c82ac892f114424b514d81b606946d3cda71bc1205e1b38f0c901f205c171880ea297352c78887eea0b715e4402880710121f043e686d120b5356601f8d58a2930d9c7c150458a1e41127f1c0411fc537de2048df685fb060c17e513f8d0e44fa7bdc50f1ef50dbe30f836e985f067c617502f85b640ba7eac0d71fa9100630884009db3035476c4af58c3a2bd278ec5091e393f2e07f90249b1701846c542f982fa0be2729c26b1ca50ff60308fca87f70ff435683faa28f05ec89551458e5e1b740388007040936de6fb8d1d0fe600540028db6a287013c6a4514184f640ea89fc4d50d3d44f63e0859a9e6b366c1bc4cd181e236ba666c32118bf0c1c18280ce984b06bc1924beb999a30f45f58c5f184a3cd4668513b810e022c28151398cb6197408840a581ce029289bc7110db12c06229847491630bb44584af58b1207b42d34aef95ea2bbc5805135810e0224167512f811644ba899c4170a99388e7118500992f16142d38c972263)) (q (ReplayFast.packedGroup 6 0x9c40408ba09d770e2c5d44eaf8192082a3b9c0df22dd0a363d48b1e804f073c5d081c7173a00ac0138eaf0ba20a343b98baa9d5f1234019802b004e39745d5849509262ecc5d884251d221af40cf8f65222a03ca72ec423071138360cd813e9ac72e8c2c1c26504e22e820f4c407065a0f0a024cd0f003e07a45da8d63175638340248bb1201e2ebc1d18e1723ea00dc138820f0b063aba706c1e9176a385c5ce82231745358e01b8f751e89356e31c8b2693cb0aa43b787330eea124c803470b872e2eba01bcb9f03d22ed45d1821d006e2eac3858ba11c2e0e441cb8b9d23ea09645d782451d5e18e42d6861513c900de0f48bb5043a01245d8900f175e0e8c5d4832b0b66099c07687a91c2e00dc5ce91f5037a3972024c1e9176a0eb470b8baf07362e740248baa83d30e745d58ba303d238345cb40498092403c7d4470b884603b403380890ea209d45d380cf0e7609bc0c9818d172e2ecc1548f391d761c2c6b18d5b037a080c10a8ba29d773aec6fac39b1761356e70b8b9c95330c640d54139830e018415481391b3a36943968013041104e6006800f02710a3604085d1175601942e18bb501a237d458f80ef01da2ebc5cd8ba3081218e413282450446356c146817f0e962ecc3c58a9916ca2ec26fac5c3176a034401e822500e21b5c39c8d3f174532ae09f81091955371613282451bce37d46e25209891a12547f64ecb831206140bf8b9717323b2c5cd5207884e06848ff80f2a40b12ac5d94d0588163412901c0d1175e03bc1ca8b1f23962ed2900c19f0d7a1824610854e84e70b140cf82730d7a0c528ffcba3073a38445da821d04462e7c8fec7df173938460768b9b01de2ebc5d1839d07362ed45d886390ab2222444286450d5a3842896c7870f061c1c89651fb82fa09a43de51b5810209b46ce44a7815e02d4204840708162eac5d68bb3232e129c5d1511588321af42b2854c953305dc0bd8179172e2e6424f8a98a15b038c1978065080e020c5d190f1215a1dec6ce817b02f22e5c88a8b98a313376c5d85115880e0f142719058a16b067409f50ad9b36457c24690b502f605e485650b5a1e20194041840701c61ef43c183b101c6101c5d890b51d1143c6131826504ce2e848da8b9ea16b0ea47a750ad972e2a6c5cc50a7848a2e8282bc03d214d3fb609f8b969eeb071c7ba8b9c9d5f2e845ce8ba304b209147574f7583a6073c5d081db17460964122839d07222ed42d491f51d5f088c4f047739d2242b2392c4111d5e2eca0f4cf75173e099c03283b107522ec45d4832b174a385c6878b9d006e0ebc0de8215175e102407291631fda1db43b98b991b3e1c946b1820305522e9c0f4831d13ee2e827bac2790b86083400f8d0e9e0b0ec45d840498656102401185931746039431c8f750b662e7c13c905706ee42d420f8bad164e3c1402450b581da019c39d80cf172e064c85650578b260cac3b6876300922eb43b987b1083e2e8c31c90570bd5429e06f8070a0af16cc5cf827900d61dd43708d9b0046102403280e51dae3e1458f80ed019e05dc0c88d9d04d22e9a7bacf7506f1403e2ea8375084e12f41d980511a1d3ffe072863908653f3e2d9821d04093ebe1d88bb49f532ec41d38ba89f0b020c5d680811efb18245d04f75a14e17aa7b8d019173907ee03186f703f61df400b83c49df702047e74edb974227dc5cc4eb18102020c5d08bad08263cf2757c40d08122eb45d7808b1c29388e5cd80f302fa35b67488ba69623000c0078eb0894f16bc0c9842100da17442e08b9f176a099c10e80230c5e3b6c0678baf01da2c7c58884a717592c46041840700e9129e2e08bb501da2c7c2e88b9f043a16bc0c98b191d5e2e9c2538b971c460aa45d48b111ada3b5a253c387094d3abe1c380ed0b82108435e8f651c460eea746c187172e39362558a9a9c472c642778efa894f04fc25381090b911cc63988b969b2b2c6435745bf8b7e2e92674c221173931de18c8ba698e709ec35e882a8b7f16fc5cd8e19020e2e640c28183176629165228ba68b7f05e47628b9883d306fc12281e88b7716fc2dd4c4590d221bc262887683d7088c0f54c2d894612a46a848d181ca3652466c843119a2342421c843118530a66748abc980b036c0d24839907223c2600c4af0cc9223e447885f0232222a5fccf4f18512f8e5f18c2d07b22eba5f1c3db07aa2eb25eec2bf04692f5e06f8e4d164d2d9e0bd8493026d2d962048ffe83d3371416a81e896b3036c6f04b5780ba0dca5aac0d31ee12cce3c28b298dda0f0a593c3d5231124160c08d1d0e2a1c840998eaf029d22c606f84331be63782441cdbd0861215e37883fd109f00541bb484d859e065c164484b90962134594821d164d213610f822717ad212e5f18bdd1665211e8908904908722c4459483b98e63ebc5aa4839a0ae22ba41bd0f103e520ae33086071fb920860ed8fee8347221444181a310b904a67d481291682086c60f4811821a056a094c129043a2cea10ccb650432215c4088b650432215c5ac421996ca088c112821916cd204610e8b5689df0fa427791b88d43115c85a455f8852157a011c02310221a8482088110046212c2ec8621109920461718821102120a626c8e1090430b845fe882a9023410401188110bc60b8c41b481185c620e2350c84f0bd220ea011c0231051) (ReplayFast.packedGroup 6 0x2c603d8baf03fa00dc5d58027173e01fc0588b99032a065c0cc8b97174e2ecc09c84911be9003603d8baf03fa009c5cf826b00fe000c0068b99032a065c5cb8ba720123b0a135c201173601ec5d781fd03a2009c5cf817704d62ed410f921300ea2ecc1378ba70336065c5cb8b991e7237ac36e8167120909ae1008b9b00f62ebc0fe80371756009c5cf838f17521d6c137826b174e2e840cf86091766377c5f185571ce51d6e01b8bab071e2ea403d8baf03fa009c5cf806302ee356217ecddf040f0e3c5d4420180f62ebc0fe8027173e05dc0c7818d03222f745cb41fd81be038c67a41d18b5e00dc5d5807b175e074458f804917360e441cd8ba9176215647c28037175601ec5d78027173e018c0bb81fd232e123410080b90f7a1ebc3c1842f07a612e4271853f0a522eca100c027242e2e7a0fec07b175e2eb45f1832d166610ba0e8c207004e2e7c137820103fa2e9c44081d0840f00dc5d58027173e081c5d882fd17520e3c5da821f1ebe000c90842fd804e2e7c0318177007e377c90886d703fe1c0c3de807f001a2e640988195172d081e01b8bab004e2e7c0bb8399071a2ed45d4821f007e3e148b7403780f62ebc0138b9f00c605dc06580c9081200dc5cb819b032a06740c78ba717322ecc5cd826f00fe155c0718d9d01721ef46cd875b0f06392458f8d05085e18dc103848f176248342d785b30c6a2ed435883a5175200fc5f1916f0c1207fc17e520d8d860de410f832b176a0e945d44f5d807e2ea2103c027173e00dc5cb819b174e09bc0bb8195173201fc03d8baf031e2e6c071819d1766018c6828637081202e43d78d9d1b36155c06580c9040e14b2724c07b175e102401b8b97032a2e6403f8177004e2e7c031818f1736038c0cd8ba704de02e43d78d9d1b3606745d980cb0192341431b86cd1762123c7ae820786fa1ac42d78634806f01ec5d78409004e2e7c0bb80371736038c10384951766067c0cc8bdd974e2e6479c826f055201fc6c546cd87620e9c5da8e491751081e03d8baf006e2e6c0718409004e2e7c031817717ba2e9c0cb8b9900fe4834366920d00f62ebc01b8b9b17ba2e9c0cf8bb30aae10240718db7163e081c5d88027173e09ac5d083a706fa2ea46cd8787085e18245f1520d80f62ebc01b8b9b0812038c6db8b1f040e2ec40138b67173d2f7603d8baf006e2e6c20480e31b6e2c7c1038bb1004e2e7c137813916cf16cc7d7403780f62ebc2048027173e00dc0c6819303222c7c5cc8bb3174e037c24a8d26840f01ec5d78409004e2e7c2498207173600dc0c68191163e2e645d380df1a4d081e03d8baf02ee038c2ac820713b71c1c38f8e6505be06aa03dc07b1745081e0138b9f16ce276c906407b97ba2ed403d8b1f00922e6c0138b9f02ee087413380e1075a0e5c1d18bb117562ea42d9832b1dda081c208873317661dd40ce837b09262e5a5eec07b075e2c7a03dc07b176a2f745d381910336065c0cf8b9b172e3ce45d980db07420e545d48bab007e40247f34bdd97ba2e8a8acc4111dbb0e545d54bdd9dba2e5c0c78b9b01b606745d9807b176a009c5cf817704360c645ee81ab0aaa0eac5d84bdd9dba2e5c0c78b9b01b606545cc807f033a2ecc0138b9f04de018c0bb871d0e36367c5ee87bc9dbb009c5cf8edd1f93086c5d14edd804e2e7c0bb8fc91b9b03745d1407b804e2e7c10f8edd01b62e6c0c7818d03222e5c5cc8ba7055201ec6e68d1d000e1b7403b4edd9dba009c5cf821f02ee45645d585b31dda09bc5d3888113b53d7e0138b9f043e484c7af8bb2a2b348645d68083004e2e7c10f921317663b741c98bb11ebf37ac36b86db0e063d7c5d3819b032e2e5c5cc84911e72456290cc027173e087c76e838b175200fc908921784d63df2908c027173e018c0bb8d8700fe2e640ca819724213b760138b9f043e02bc9098bb308222eac76e92158dae37aa909c027173e05dc0ce819f172e3f245d352118e622e9a103c0b7004e2e7c2d98411040e2ecc0ce819f172e48361548ba69dbb35fc38180b7004e2e7c76e85af1b1208141038ba1002648345cb82a9174e06440cf8b9b17661fcc2488393176148360ce8bb3081e3f963048bac9dbb1c0c39c80af004e2e7c0bb8edd174e2f745d9819d1f922e5a76ec1910336065c0cf8b9b172e3ce45d987f3081e12348cb8bac97bb02bc05b8027173e05dc2078bad0e6206545cc8609174207045ee4eaf81c2037467acb9b00922c7a4edc1770336065c0cf8b971e723f945d9407b831e063403d41d18336065c03dccf5172d009e013807b163d009e0e88027031e2e6c06d819b174e483406480710dbe1d241058271038e2e8476e8b9c83a3032401e8f70804f01ec5cb802703a1220668e86dd1bd509165d08b9d1746096412289da83a303241058b9b03222e9c0c68b99241a07440e788811741009e58f920d01b63abc0e381cf173a2e8401e80710dae1b7c3818749004e2e9c76ecedd1745009e0bb8197004e3ce4099407b8192082c05e807aa41b0324105801f017a1ea4906520f83321afa906cb1f0192082c0e3920b973a08845d1488185a22202807c20b173d3ea624791650a5a1ebc3b842fd85fa2e82741c2131d0533d66c08b98978f2c7c1138ba7063209a406d9019173a00f46f38245174233d41098bab0b5e18245e38bac9eeb)))) (q (q (q (ReplayFast.packedGroup 6 0x42c07a802f1632091415e81530e2e1c5439f80b9046210441218bb303ea12b473742bd803a07ec05f8279173e2e8c13587a9163e018c7578201020e2e6403f84e3057a1b64377840d08122eb45d7816707c23d7215ec1fb04f6041c13a8b99174e2e8415f827905790a3610d828c8de707ec13c8b9f020e2e6413d8ba704ea2e8415f81c104d61caa15ecb9f038209ac5ee4207840e2ed2100c1fb017e041c5cc8025005206140c18d6d176507ee00681fb174e041c085810916320af4100882b0cc9080615e86f30efa18d431b8b19001a041c084810b03f62e9c4688bad040200a401280cf01a22e6413580f50ef20c5418982bb062e2e8c14787430e223e5c5d984ad07f91df658c800d020e042408581fb174e23445d685af0b921df45d548d18c0a18243bc86648efb08040148025001a1bcc06780d10eb62e7c0838b9904d610347768179173601243618b1e857b00a4012800d0de6033c06881fb174e1d6c5cf8063020e2e6403f810b021209ac0188b190d621aec35e8665176606143028bad081e139405c86f70f5e1df4297848d0b160f1472e832f175508063ad8b9f0e5e2ed41008bab073a08b67e48b1e84031d6c5cf86f30e5e2ed40fd8ba70216042458c85bb045a2e8410086350c8618245d18baf175a086c58f8049215a2e6a100c10902160802116c031020e042408586f30052009400680cf16321d6c5cf872f176a16ec48280d103f62e9c0318b9900fe09ac07a822d0ef2199446886bd1766061405c8715057a18145d648d1801a3f723bcc6bb1fb91bce46886f2857b0af47cb46f38b7e10143ad8b9f00c6041c5cc807f04d61bca257c4050846109420f8bab176612bc5d641fb8eb62e7c0318107173201fc135818311a207ec20286f38846109420f86f717562ecc5d6877d095f13943bc41fb91a2041c5cc81830eb62e7c03f810b021209ac0068b19095e16bc2e485bb17562ed43978c0117421bcc3048bb3175a104427281fa980309ac0e082bf1b121cae3958bdd9b3e08d2397c21d17451bce30386090c5619943458c210e5d12be0148025001a033c468810717321d6c5cf810b021200c448284af17ba2eb2257c031095e1d1c5d588d1020e2e6403f826b03061d6c5cf80630212042c0148025001a033c48286f70efa0cbc031800d16320f14271872f0cca181c379472f8d7212b42a744af91a2041c5cc807f04d6060c3ad8b9f00c600c4084810b0052009400680cf120a1bdc3be872f0e2a03d458c8bb318022eb42728f97057e2e843038665078a0cbc5d584af1cb930065cc8bdd80c61824379c6f31741241658c8905176610442078bab175a2cce72e8605180124160068b190e8e2eac2048baf120a10345d649059666113430286230cca12b42a6474789563972397c8d1020e2e640c1875b173e018c03f810b021209ac0128029001a2c6436e80b9080a033c4828bb30e5e10242038bab175a12ac2e491968e5f042408586dd020e2e640c1807f04d61d6c5cf806311a202e40148025001a1014067890517661d1c3978b19175e0ac40778b9b17462c7c18c821b051e18dc9018bab081a2eb459985af1b123df2599c6350c0a1ae43324905881610445d59203174523460128029001a03440fe80cf08322eba422c00d108a1a2c0a148458216042458c858b0cc909ae131802f041609aa3e8c02f1e891d6e017820a8d973e5c5d643fd8d7a4804233854e85fb00245ac426b973e09661338ba284031aec86241f997462c7c2a9840b03fa07e45d4838f176a472c6f98ffe83f32c7c02f840b03fa377c0fc86db174e3b2c8da8f7c83f3106c01f8553081607f46ef88b10dae1b8431b84030f16365c72c83d30d6212e42718526827f003409f41d182fe34120b3c21b22a104e63d98775175200dc5d5840922c63a1c5cb848d091e468c5d940378ab207f401b8bb3081605fc7ff842f176a0f4c25c85c109c6465c2468528806f04e419d8559097a07f42138b19176a0eec31c843507a6181425c80370c12180c74a84f7173a2e840b38e5d0b9a346c8cd4167809e18e458c84a91a363d140fc8b9f048608740e088d0827315640d081fd084e01b41ce838f163e03cc5d48ddf0dba1b84390878b00f6022c7118e9118ee06aa03dc1fd084e2eb45f18407085d00de213806d03b601ec1ce838f175200dc044808b23ee09641fd8be3108900de0d08427006d01ee0d0842700da2ed4011807b006f388c01b407b976a088c01181db00da0e445d491f500f62e9c9038e9080f718e42ac81fd084e0c646c987450e8e1d2c3e887210f1617ac36584350b5e2e5c8ec8be2806f06842138b1f01e608847488c7700f1009e10e83af1769004e1fe8376801b01ec5d781fd006e2eac0138b9f001a102c5d9819d033e06645cb8ba717320aa40098b1f2426360410f8d1d176a1b7417e40b19bbe2ea2009c037175637d40138b9f00f62ebc006840b1766067c5d3819d172e0aa40c98b9b03323ce40fe85590272357a006c07b175e07f41008b9b00262e9c0cd8197033e2e5c5cc8f39176600345d881671b8100360068b1f006e0e6c5d5401380f62ebc0fe81d1001a2c7c05882011736009c5cf806302ee09bc05c872100262e5c0ce8bb30aae06ac09cc3191745004e0138b9f00c601ec5d781fd016205dc1378d9d0e5a0aa410480131b15) (ReplayFast.packedGroup 6 0x42c5cb8493176212340fa8bb3004a05ec0c38b9b04622e9a012cf8502162e5c03a8b9f004a09145d380371756124c5d8806104d6367436d81fb04e62e8c10d821d02a509ce03a8b9f01622e640858b9700c209ac0178efb174227d44fb8243062e35745d141fb83fe16cc6f58152804b09145d380371756042c5cb84931762123403a8b9f03ea2ecc0128029001a3e1488a82311d2207ec5b380f2848b042c5cb8075173e09ac07a82a91f0a362a0fdc10b172e09ac0308d9d0e5a366c03a8b9f006e07ec5d54231884a1af47b24209883a425a103c0250052003406881fd019e105c5d741f59746042c5cb8189006e2eac24a826b01ea3abc7c286f082a73ebc58f40b182162e5c0c0807f006e2eac030826b17463abc10386f70eea02c420f8425175a2ecc197849506ed02c65d18eaf02162e5c0c0826b00fe018410386f70f661bbc6cf8075173e02c45d282a9174e054c0a39139006200740128029001a2c641048bb304622e840fa8075173e070401b8bab02162e5c24a818104d600c40068b190d6214bc29684e309ca2eb41e88603046a0aec186831d17361abc2ab83e3175d08c601b8bab02162e5c58c800d028e44e45d18153016201d45cf82a9174e08245d984951d5e0604135807f00c2081c37b87b30dde1c4407a82310d6214bc2728fe48463003418a860905761b2a104c029004a00c400e802f0d7a31cc18a90cb20a60ff4167420782162e5c03a8b9f01620aa45d38ba302a6051c01b8bab006200740128029001a10442068bb3175a1af430481f5862a432c7ee40b19746054c03a8b9f006e2eac0858b97004a00a400680b1174e07d420284090e4a033c1588b1f0fd62e6a0facba301622e9c7578075173e042c5cb818100fe00dc5d5806104d603d40128029001a1bdc6d28775091a12542498bb31762109474886bd222a3d9436680f28163054c7578075173e042c5cb818100fe00dc5d5806104d60094014800d03ea1bbc37a8d2701621bb43ae848d092a124c5d08bb3176212bc0678609175a0cbc1e284e31902151c358856705f60c645cd41f5806e2eac0858b97004a00a400684050812033c5d780ef05622c7c7eb8b9a82a73abc03a8b9f0216051c89c8b97030200dc5d5826b01ea0034066827b04ea2e9c5d082a9057e07d40588153082210242718bb3175e18cc2a78dad08c636a2100ceaf174507ee73d820882731af464041318b862ed2058c0371756042c5cb807f030203d41358da509262ec424a8bb300c21bd43ae82bf1c820be418b8e25173501d613c875a806f02c458f80370b5e04c40858b9704d604e45cf82a9174e2e9403a80ab02f606045cd8b99063a27dc5d08ba30382086c102807b9afe485203ac139173e2e8c0588b1f00f600dc2d7826b1d5e086c58880748273174401b40b18262042c5cb802f016204e45d340b1806e0094014800d070a02c203dc1fb00f62e9a0fdc13102162e5c01781398552436c5cf407b80f62c7c202802500520034058d1ff04f6033a03dc07b006e02c45da8227174502c62e38fc9173d01ee03d80af1bd501ee03780b5080a00dc0858b9701ea1b5c3818d7f026612340588baf094e1f442e08b9f176a087c079807a8163101407a80b502162e5c36b87030266123401b800d07260e545d88bb509222ecc5d1822701621124315854c81631b5c6bf8405006e01ec2e88b9e80f700dc2d7813102162e5c012800d055236245d38f3d174100de0858b9701ea00c409c8389091a00dc5d78397163e01ec05a80af026635bc058407b806e2ebc1cb8b1f02162e5c03d8bb3031237340fd407b974600dc5d78397163e042c5cb802500523abc0fd817b030e2e6c5d382b11d2100de0858b9704d6109c0fe8201176600dc58f807b016a061c0c08ba717322e8c1398ba1040e0e3c5d48ddf0dc21e2c118843107a63e4c5f142318c6e39c2103cb1f03fa2ed48e58639044e1b7c3a48fe1233d01ee01881390712042c01b8b1f03fa12345cb80f50266347436e87d11bbe37ac5cf8ba9043e059a01bc03102720e241008bb309362ec4246810b172e03d4024839117362ea40bd855902661c343c587b3174600dc03d420183fa109c01881390712118c246810b172e018413580f50a2a062420581fb163e01241ce839b17362ed45d884b50ae61bc48968d710aaa1a1c41385dd10a907ee0188139071212340858b9704d603d409981fb0de104e60858b9704d603d42028421083610545d98bad175e062404181fd0de210545d781fd02162e5c030840508422ecc0c4826b08362eb404187bd0dae12445d8838d07362ea46ef8b1e8263108c0988d1d0dba04e458f8ba31d5e377c8e5820682cf0e3c5da40b1871602c209cc1310e1a1e2c024839707220e6c5cd8baf17522ec42ac807b02722e8a09ac21b02ce001c101413182162e5c0188b19026206045cc810d021e3adc0858b9701ea123409a413182162e5c07a813083f73474001914e83eb1c5c3ae873f0e261cb40e082a90462080c1428e40821709ac07a80311632041c084810b173201fc0fd820104f609d413c8ba3174e2e845cf8eaf057e018c42281f517561d1c5d98b33175a3e5c2078d7c83eb00340a181fb04f22e7c379827517420704135801d017e2e8c14682050b662ed40318107173209ec5d382bf1d5e0424168820100fe)) (q (ReplayFast.packedGroup 6 0x3e3a031c03f17ad01261548fec802700446f58b1e80232e8c00882850b5e018c5d58013176a008c0338025001a01245d784190746033c5d4827904ea09ec1958b9f17422e9c1d6821d1b122ec439989e50eea2e5c742837a8093004414285af00c62eac0098bb50046019c00684090c720a3413c80cf083e091c5d68787065e3cd2008c013176a02fc5d181fd173e00441118f7080230a140fe8b9f0b9e172c0098bb5174603bc5d78063175610242d7800d163200445cb82731ffe1e1c6cd837d091a32aa008c28503fa2e7c0778baf174603442d780631756004c5da80491736160c0bd840900ca0af43b587bd00220de215ec6390e820c6c14741fd80c62eac0098bb501de2ebc2048ba301a20a142d7804917361cbc13382bd03f90a160318bab00262ed40248b9b231e2e7c2d9828501a203bc3978ba3175e07f41338409057b09cc7d38eec850b463c1428ba3051b2e7c0318013176a008c033800d051a033c20c8245175d0a360098bb5043a018c5d585b300922e6c13a827b17422e9c6c48d251b250a160318bab00262ed48c78b9f0b66008c0338025001a2e8c31c821d175e10641d180cf175209d413d8ba1174e0eb46c48bb10e6627943ba8b971d0a401a0dec0510f51018e0098bb51746018c5ce82230509018e0de8013176a2e8c03180bf1ed22e7c10e82859c22018a102d205172d06f60098bb51746018c0778baf0c723abc0118067004a16bc2e88b9f04ce087414687450e961cb43c58205037606f45ce804f006a0ccc19d828517510a365d18013176a17445cf821d00c603bc5d7863900922e6c6c99207174d018e5d1842300262ed401180491736019c00680cf04c609e413a827b173e2e845d3821d0382018c2d782050e5a1d146c986390e15018e0248b9b04f62e9c0be8275174202045d18013176a09e45cf821d00c6098c7578397175e18e46c987450e821cb43de876f080e102c1548bad176647645cb4285964e2eb20fec267081216cc7ff87871b361cb473e4013850a2e8c87883af175e07f40248b9b02162e5c782840902f6124c009801110ad04fe012813e850b0e745d5427380922e6c01285570ab246245d9401382f6124c009426b8812391a123c0491736102420f8425175a2ecc85685571ffe2ed2122cbab173e099c03281fd080a0094006841f084a2eb45d98083065e3b2c6ce8d9b24120dda118c41f175a10945d9808300ca07f420281c7039e2e745d082651d961bd439f8d3e83d72e8c31c8eaf041a071c0e78b9d03d62e82103c421163245a41c48c2d041d080610d8eaf0db637aa0b3cfff02cd07ee5cb81870e61054e2c285aa804f08045da85c1175616bc01380ef163e2e8c5d2815303f62e7c10d826717363abc6f5914520161b7c39080b522b21d241188bb3062e0c646ff8ba68403009c0778b1f17462ed420c8643174a054c0fd8b9f043602fc5cd8eaf0c6a1ac41d58bb11bd61b7c3a4839507422eac5d4803f040e2e9c7388bb322b205fc2aa8fa883f702fc2e18210804f10645da800d03f62ed45d28ba3004e0ebc58f826700c6054c5cd8eaf083200346f586df0e920e845d4803f0402081c5d38813019e091404381791731091620c800d019e3ac40578d8684630a2c17281a4840f38b41728dd2840309ec13a8ba71742091c71641f582fa2a62013c419001a07d45cf821b004e2c7a0a9c419001a01240788b1f02a6086c0fdcb9f03eb09e42e18f8e82a703c4757841903ea08045d086d70e7207ec5cf827902a508060248b1f00e200fc1d08ba883f700940068d7f0ede38645cb82a9174e09ec18e8e5283eb012458f80f1083200340448275162e1cec0368b9717560eac5d884931bd636348af8fe482a7003403585c322c23da45d08d3f1739042e012800d027902c60bf8f6280eb00dc5d9841117560e4c5cd8bb10aaa221201bcb9b163e01d401b8ba280eb01d4057c08b00462eb45da840d1db900de01b80af016a0094006806b00da2e7c5d58fd7043610345d38bad1bd637fc35e86dd062e409c18a87211e722e6415d81ab0aa202c203acb9b163e2e8c03a8b9f02162e9c18c8b1f006e02bc05b8bc720322ed45ce85c31bce084c853410b97362c7c03a8b9f080a003401b8b190d7a042c2a681531fea2eb42068bab0ba230b41064153801a1af401b8f39173202c415d8314821700346794075806e02bc05a80b7001a3f5c5d386bd1bfe0c5418b82bb00ea3ce45cc80b10aa23bc40d58e710e4216bc8e340b18d7a02d4202854d200612342718ddd0fe501d635e8405001a009458c82c3204e2eb42068bab00ea153480184a3095213c433286010d5d01d67788e711d8e172201bc27904f62e7c7eb8ba6804b2c640188037175602c45cc810d021e00942028411081a10245d98bad175e13ec1e886050cca1ae421e8ff4804b00940fd8b9a804b08040a981f51766081c0248b1f004a1dd43708dea804b00dc5d58075173e07d45d98ba30402012458f900b0b662ed42d7810b172e09ac030802502a6081c7c28e61030e2e9c7388641084a02c45cc803122be0ddc5d6832b09f60f445d483e91b29080603a8b9f03f62e6c024822c83f7054c7c281f51766081c012810b172e09ac07a817b0de1054e100802500ea2e7c0858b9704d603d413d8275174e2e840c382a91c11009610080371756) (ReplayFast.packedGroup 6 0x39541dc472f8bee3dfa396cec7096d1cae82d905c8e4b136c24247178f2a1a42385cf4d0d251bd62868efc8de715e487f46cd883200da365c3492106419c2ca46c98c62033c2a18a268d87042415146418b0a18961b18f0c84eb182c13a86348c031444241433fa3e20cfa2e8c4b701fe12c22e7cf5922f216da2e5c21104ee0b222e1c4db1e3916fe0ed8db08b2f117c77f45838fba1f3487f454d881210c2297c04506a24674049452d8c8e1ad2257ce391ce9129e2048db682a705ec0d340758b0a01ec30d815308020154129807488c7170c8c7446186c62fea1fecb8d07ae2e2a1f4c039008601145ae437b817e42721bcc87311d60464454431b88221554247837723c6131a186c2250b2601dc7df835485f7104c1e842f99cca35a472b42d181f21bea15fc40f1e910af60828460856308ec8f6907e855304040c6815c851b03a4142c053014509ce5778b0c84b3194c68642478bc60c42122c245048e2d4c10b8c68848f088410a8b50848b318c5a7821b18c108d6309823b04bd08b6214863a84571f043a68f8b0b2d083630c8644841317a46248dc30455081e3138624840b0d242ca4203870e3e92100c0310042048a0fec08b083a3d520fdc18d190d07e60e7890d11de12fc47e41eb833243f20e7c1cf2216239a0e7c4c5206d059e2eb85790f85052e37e811c827f130484141358ca61aba098c4250a99042e0cf854c815f184c11d860a80f70f2c74c4075814203ac69d406d969a316410b8c5080d3102c0c587bc806f09ec7ab402782020572012c843119a0bc417988c48027038c753401180ae44ba007c635083e182a006c00f173e358c006400f84b20036085802701a2004458f800d001e0094158840b00262ecc5cf81fb148a2e92007cba300222c7c10d800f173d00960068011004e03cc0858b97089201d2007cba300222c7c0078ce88027004c5d5840b17661744103401382162e5c0138011081210445d782b1006e2eca007c1c7004e02fc0088b1f041a2e8c1138130801b003c0348b9f001a004458f87df24150036013806d00261b5c39c810b172e06045cc800f00d22e7c5d180d1017e004458f8025001a3d6c5d091fd037e3712036c00f00d22e7c03d802701a2004458f805f00da361a03dc025001a2c64040808300fe2e845d68b99039e0b144fa8cef0c2613d4357406980f6003c0858b97004e03440088b1f174601a418b81350dba1b7c05787210e922e6c145817b05ca301209ac07b002502be18e8ba480d3003c0858b9700d202bc0c48dff1765004e01380d1002502be03d802701a200440f58b1e80f700441164069810201fc76d400f9746009c0688011163e017c0858b97174e061c0078d9d0e5a1ef436b8069173e0aa409a406980222c7c034806d807a2e740e38027017e082a034c10b172e2e9c0c38011163e017c01380d1001e1ef436b80bf203201a45ce400f974e042c5cb8027017e0204001800f174201b45ce81c9015e01ec36b8d7f027e40645cf413f8552080a057c027017e004458f821b201d01ee01380d1002201c458f406d82162e5c5d38011163e08847ba8b9f055220f2035c567041101a60088b1f0442009c068807080931b746ef402780922eac0348027172e061c5d381811732021c03681891d222eca013c13f00922eac1c380af174e01a40248bab00da009c5cb818103122e645d980871d21009e2468027175e01ec0248bab00d62e7c5d18eaf00222c7c25084ab17622ecc2a981f904022eb43c3842f02ce3d3a057c06900922eac0c3818b040901a60578ba1011201ec0248bab00da2e8c0358b9f04ce004458f8eaf00be00340348d9d01062eb420d901e815f01ec5d1806b173e099c0088b1f1d5e017c0408d9d00d3004458f8ba300d608045cf402780f601245d5806d174601ac5cf826700222c7c757805f001a10540138023019e09d45d08081015e367436d8068815f01245d5806d082a00340138023019e09ec5d3818b03062ecc7468b9880f701ec0578bae80f701ec5d98ba300d62e7c1338eaf00222c7c10d810b03f62e9c0248bab00da101c5d6808b1d2102be03d8bb3174601ac5cf82671d5e004458f821b021607ec5d38049175601b40578e9080f72e8c0358b9f04ce3abc0088b1f0436042c0fd8ba700922eac036800d0816103c5d78bad04f63642034ced71d75012602480b500d101260248baf00222c7c5d18eaf00d62e7c133821b0d8616cc013406980922ebc5d1806b173e099c0088b1f04363abc01385b30d922eb43048ba100f63622024c375174601ac5cf826700222c7c10d8eaf001a091420486c30b5e16cc5da80491742022413a80cf00d22e5c0a5880d03d5052e0c38247174d01260358b9f00222c7c5d1821b04ce102475786c30b662ed42d78375048a07040248ba704f607f41238b971d4a021c0458b99175a0cbc100873d0ef608d40a583c4848f00940068b19030206245cc8bb31ce21904357823189e205720fec06b173e02042048011163e2e8c133821b1d5e07ae02f8de4809301ac5cf81c1010210240088b1f1746099c10d8eaf00be009400681eb1b3a3984396848d0092080a0f5c1870b7e2e5a035c27903d62ebc0358027001a008c6d741eb80d600340fe8bb50046033c31681ea83fb170c0fe8bab1746003410682311f1d07f62e3800d0846))) (q (q (ReplayFast.packedGroup 6 0x203c8c981591dfe0f2c30682c5095e3a44222809b1fbd2ebe11d90b7015d1c9e39382c523251c9e03d858b1ce1140677f865f0a160f2c03d87270a012eae5d58664975b0a840914bab901e38e229ac80f0a6a2f141484ba98a16380a5d3c4c31a692e96768822c9747203c04290f5006a339c1aec35d0c012cb6162815e87fb0ff45964ba186560d4214dc29b0fc92e7e2618d36973b19ac2868f189737306459e821718152e662838f1a943f1424787484b842e30d226dca1f09b6196c800483b907605bc4254b9781f62e2a5c6c40906ed2e2e271814e8e67130c39940ab815637825c0c17f034d2dbe6638c3c96231a143514a8d8af243723a2cc751ddd15fe2bf8744950b08845b74a758af2175c2ca48298a1a20a2539c23f059d28d64a4909f146928e64a682e31471075e33282c703ad174e330865d0cc643cc2e94a5786c64692521c5fd178116a62fe869f0cb216a2520c6590cb613746994a3f8b12071c2d349bb947e290c2608a4092c328cc2628a2c90b70f5c3f148319062216a4aac9bf137614944e449339d9a1b3c2878e2a90b3021c81f483190b205bc0b18bb8903f2a144998a8c8fbb13dc20e83408fb319cc52b4757880e0f5c2178dbd0129186630c8e1e8d6b136433dc50d09151356249849119811196237831a86ab11bc023835486171994178c46708ca00d2156c62f04e90a4635f85710d9a15ba04cc0990c4618ac1564099927a2554817823b20862544178867b0d6a201c3aa8099109a0a44185862112c634c4490430b92aa40bc49e823b0132213414f82a10eae1f640578613103e29cc00784d512c23fbc1859175217502664aa902f127a1d5c3ec864b015e08ec418881f0626033c16482cd05420a7c0ae83cf23de02645b347d98c5e189c156c2ad14e51d5e49e8955205e08ec33082c9109a37ea325c41f015d13ae02a81f6855b255431b896309d60ab42bb8921051218f43ee87cd21fe2542275c5df12410ab64aa902f127a02bc4b1883106162584817893d015e207c5b38fef00aa076c6d8899f17020ab41e790ca89ab2554315904312a241c440486d109aa179449044d592aa2c4431e430b92aa29cc49082890c7a1f641858ceb0c56410c838895086172554539893d205e3fbc4908289083e1614045881f12c60c2c1e782ad133e19c4385430b8b0a19a411d81ef03da432c84280351e0e3964087911c855b24f48178b810cba0a4433182df05b62544057841f0476184c418881f09aa0b341738dff04f613ac31586230616258c53980cf0cfe192c19a8a75124207fc14482ad0c7a1b443ab4a758baa175c41e89608c970b7c16d895d052240bc49e80af083e184c418881f07a2432c04e8eb506de08d44c9896103b6114c2eb8da089d70b7c16d895d12a20ef48218ff120e220143d284eb12be4154672899312b6134425a44eb85be0b6c4ae83bd1cbe143c28684b9132612ec2298a7512b5135616f82db12ba40bc150865d0cc60ef40a382c3204e416481d904320e2192c402895b0f4a12d427584d512bd2e0633380af0476184c78382c9109a09ec357831309ea1a0c579866492cf0b6416a8966910322040994b67847638825b2c0e51ab52d76044902096a701fc6f14af189221eda532c197058620424e9c0dd044e3edc76b493b94ca0ba44c845998af207942cc4933952e1494543492f95e22c2a364c6c91266176449746c98bb6179c4e9453385c60b8449d43cd80a20dca18ac45f0969019e076819100ce051c0d981b10a0e1b241e6831505fe033c7a8866322750f361e685328d930c148c88bc50cb61b2218ac19104f60c525a8c875023222aa3f0c2490fc114ce28385330a012d3e68f87b6969b02041328d9c8b5b18742fd85ad15ea0daa2ccc5db0b312cd60cc815e96670d8c41e4b1f898a350a58cc5f51701219606c8864962f107c1e845ad8b5a1692588c289124116b678181ef0b592c3657a908892db25b438f4b0589720d0425b4a6585d2384a145c0e1051647240d5496d8e0e1eda174c2e913420bcc4b648e591ca0464451426f84de2262432c3d710c9231e22b8f1e90cb101c39442ed91de21dc08c88ac85d30bb4174897c84df219408c88c684db09bc1368c8c931b299416a82e313192ace0848e0c95330bcc6a24a8995120b545694a578cea19bc5594a5395de2c123e8c1790fa11b3607886cc948b05e489b4a2b833e4452350c0e316c913f633586a0878f0f1c27e49f781ae46ca4f2c081235d241606e91ca91a3086c7b048cd881a2cd20f4c3d503d11c96286872484b3143c12c461788123a1a221c6170885231606991a6910b00e45294857891e459242ac16322b9211630c826090871424780483d8c1e3a520b0c19502c10fce07583f29057019c8a145438a0e28aa0abc54302ad1226199833d0911209e3058423203d204e0f981f70392312a406c0e91dc907ae27d81ea8fd701646a447d181aa47ca3e1c123024e016c78e47b783024702133c2671f9d1e5612491c28463066408082308efb143426d856e8ef309dc108476f8692131452b475da0a21a5a3adc579220a175c83382048e971d6432d8ef689f3198c32d90c109f234aa3a3c17b02e235aa3a2c5790b02436214cc67f05311d0e30f82c720f6432a3a0c6150bf6455a399c7b71fa109e63428fa5170209e480c47318776) (ReplayFast.packedGroup 6 0x36be1d0906c89830b542604dad85c625e26d4c2b722f905c63fb87bb0fde1e34262817120913656171897090bf365442f8fef1b4b0b8c81a485f90be36566c58fef1b23226416c88609b1f28c4172895c9b1b0b8c4d449c785c6271a6c3cd8712bd339e67390aa9b17362442fc2e305c2217a6c4c88b05ca21826c3c2e505c628ca49fc95705c224fa145c26906320a2a6c1c50709fd360605e90e48e2f19cc38b4d7f82b235426bec6150bf6387a6bbcd7504b935be05e90cc942b014468791a0942331ec5b6821516f5178631585e0928b28445078ef51429250e4a38945173e250a67bc6330c62033a4d8cf291e461bca4d7ccf7135e11544d84af9a31a050c0c783248deb2b0c37a4ae995f22ba267bc45308a226e2568c429173d2b2e307820f08c628fa385c2870e152b1622f90769587446c39844b582be065c90742bd806a0af407f84b4917f2b0c56245b78752120a2afc5790b6d0fe62af83f889832b2c26084c515a122e63088cf68a43148436a43138592213418948b78a22380a3adc8b9116e230445f88b5117a1d6c45d4cbf817e030431a437f86760dfc13a4cbb887a18440dc4c958bae246a642c54f0ae52c0e65d8cbf04922fba57ec38907692bbe6e48b0287930f2474c4a5385f612e41d9427395de09cc529851715f931f632e86631b75309e25a839909752afe55f869296430f2473c46cd8d9a2c8241dc83b02512fe60ff887297c73e7413a4b3b97c62fe461344fd8b1613f250dcb39042a2cea366c831042e286a193c6cd064d2fa63b9916f01a62fa25bec1ff14352d8e6c18324950b2a145be8b6304363212542cc95150a31f2681cd031be11b365fe86cc9adb03546bb4d6b817e03240d94d69807600e40064d6381b606aa6afc4170ae135768c691a30d7d3126078844e8b07160c1164ac78a1a137c89f845722221a1c85e838f0ba12b0e5618517158d2fc61ea83db17e11f6e3ed917084bf0224042825e932b0b8c4ca4a878bea312253dca8714f6130c53e455fa32e0ed20b8c1710abd356e44f84c51149356602c8ffa9a93242421488da95eb17d457a4d4585b6325a69bc1ff14e1325e16f886096a32d444764b2d81a6325a148c6890521165626285948e5719dc395479581a61e52572c0e315c92b060718ac0894f036c25342038bea080a520c1971659161e2fe8a40878f142c1e3435f8b0e0d7a699c2c5239d0c3601e830c884b10949004d318bca416a64bc0451d3d17ce01d8e6c84f317cc13c472b8bca1caa602c0e123f5004e0bf801295cb10247444ac182fe4732537c60f192d29868688c0494530e1c34584570ba23c2a503ca070bce2b62506ca6115820b54537433d80660cf4572496195ce179c50642d794520b5c49b450588be14124a9c96105ca2564262895e85af0b5c4a94d2785c6249a673c2e321212a1e26284c1150d24e61718ce71271280655d85e7140133a6171887492f70b8c4bd4a9f99d22a7a282c3870d1646142824d258ce619d4557499ba0ca0b8c4cd4af595ea312686d8202988f178c4ce49999892426c4cc4aed899e3c2a497caed125d174e32b85d29627176447b4a1b94362c4c8fc8c468f33424c3cc4ab18ce22ac248fc2e305c2247a682c68b070e133c22b85d1222128a617282d91451080e3458202814b40140524ce785c24292558c6730cea2ac2639cc7304b52d760cc8b5c947303ac84649659472339c172896485e30bc40aa8ee699eb0b8c4964cf381fe42d2677c0c921910d7e1af91a487ff02741ff4ce985c62742673c2e1147133968e988ec999f36fc2ba84491ba933362ea8c76961b18745864ccb817e03342274cc98baa20f2663c19f0a95330672e908098ef0d9c41e4acd817e028a565cacb09862b3263ad19707f531ce846825c8d9b08343668320815321c446c808f1121029605480a50775298616982db14c131a628386ae95ff1064225885906491b2634785d90bce1b2417189f2925f24bc57f4c63817a43ba630c369077601342454c5f8876112c0674ae39e2220123ccc79915c5140e0cc8502930b260c292898489d7096c275825c98b33acc2424539913e130445042918a720a4229ac5070a69314654e82d515b5312616f82e314dd30f628e84c30da9284e58385e91425231e5ee8c04899b13344634c358c5a18bc0674be784ba346c2754be588aa11125dec0e906492cbe5de87c289f3063c0a141b18182032c0d843fd89f20ff41eb83d517c90ff666483db17cd07161fe81c507aa0f6c59744f997d2333c1ec8cca88e713e42394b5d9d8e057415090c6901f203c5ae4859901e2162616c80f19990c2e407830a85e3203c1784291901e0a423f5c80f0fd516b640785ac904f203c4134b0d901e2c32366c80f0d991d0e4078742895f203c25741fd901e07f215ec80f0579081e40782069843203c6c84011901e004260cc80f22e900de4078036944f203c5134c05901e4212600c80f18bd2fee4078d8e97bb203c7494bd7901e38025e3c80f21952f1640790d286d7203c1b54751901e1d425e0c80f1e792ee64078eea976b203c74840cf901e033a5d9c80f19e500d640780349763203c6734ae5901e2b9256fc5790cfa2b7a3edc64d04091dbe30f8e5e8c930d2478986478fb608b22cac3490ede191c3248f790b2911160f285db1f69056601790fa8137)) (q (ReplayFast.packedGroup 6 0x1754011843f049a0a742c580c3054e08ec157864b1e5a2f7460182cd028e416463e8944854f178c4c640c38b161844285802d06960f2c1e3862f00f608e401a80c3186a2f5c1ff429d8bb2178c54f424d8c22143c5ce82a70d5d055e09085e312ca04842f385910c42357c4f041218242055c1268de51b4909366e282e310f100b6285802d0135077630f850f1ee61abc32b8655055d05ae171897c82af04840ab8de51b21055e6e288ae8243048445b80e48243371407284fd0242253c16b82e105c6339c4a384c50d2e1d743f783450f1a055c17a8b1f0e4e18ac4a5412189fa37140728121126e28ec5168a33098a1a5c3ae87ef05ae0d143c687a502ae28c458f816b09d22a44517412189fa254c6e284e709fa0b5c4a780e50d2e1fbc3fa87c10f1a1e9436882e51b0e2594673882f12a220b47898675068a055c4ae8453163e13b43158a370af236c480a87e503ba093414e863f02421dec0f4415786064344285815708e634ec2008ba90a8203ac32b8309019d13f616b80e51b8a253c2878e030ca6195c1818d2b06124304612853a89cf3714311894e88571ddc6f7434b813e0d9420042f785ca222a04dc3cb015e2ebc32f809a85eb42cc6c742af84763be43258f2d17b90a9e15b812716a22c6a072c59101c904fe11d862f062504be28e89b881cb04bc07281178bc617642f38a0b0c422822072c0e5027e04bc42f81db069610ac33a8db11b1a1a4c67e87ef0af615f489e82e31356269442f81db0cea1a4c3f7874d05260b8c41a82a7008e1fb467587f50da21b4c157862b135a14b43f8863b0d66148c17a842d00d235ec3b0811706a1039607285e70bc604bc42f8a0b0baa18640f940e5869604fc09782f7085619d4149885f03b61b4c1578cfd0d260b8c2bd857d0fde1fd441a893f135608ac89e86d1173a18ac02389a3135a045c12387f1217e18ec362818b05ea102c07286ee88570b8c4b7434b8c420bde09f812f10be076c6d88d8c827f2274097c12f05b6325c097c12f05c604fc2f385d90d1e27c209fc12f05c60bdc09f885f03b629dc6d8862b14e10bde09782e3027e04bc42f81db05b20bdc0f984e7069618ac21544e790be076c27386290855139e6d88621154110ae6d88de514c50d2e52a8a97154a2e9434942f790be076c6d882f70d261fbc3e0859b0692253453c862b15050bde33a8a8b14aa3a8c525413f825e217c0ed813f0d620b8c6dc8db114e21fbc3fa908f12fe1f0436886210476166c4ce862f068a0d241168313132629b43318ede827f19bc097885f03b60b8c6dc8db119fa1fbc3fa87ed0f821b44675859b068a0d2409f82f7069622ac21584fd1b72076c3f787c10b360d1435887f1103e1ff450f442b845a2a521a5c60d1646188454a8b49151d0bde6dc87f50da229fc53e8621045a2a0209fc85f129a339c52c8613047614b41738b67177a31ca097c12f027e179c2f08934827f217c0ed82f7025e04fc1a5842b1b6219d434987ef0fea08ac89e86d102260d1450f8aed09ce188c31589d1138a26f456889c089cf27244ea862113ad10ae42f81db12fa36c431589788697217c0ed834b0cea1a4c6e187ee86972e7449c413f90be076c1a5813f134236c4315899a8697217c0ed834b12e216544ba413f827e0d2e33a8db106961a4c3f787db0c5626ca1a5c9b7069233ea09fc97d12e20d2416a859b12d61f1c7518793027e25ca17bc12f12d2217c0ed8db10c56258a097c85f03b636c409785d50bc6179c49082d505c224c4310898b1296083451c8b66825f217c0ed8db10cde1ac46dc8cfd0fde1fb42bb864d0c9e1f043a687a519d6166c1a28349025e0b5417082a702260bdc50f86b515da0d2c21586210d6236e43f787a506961fdc3dd894309ce02bc1de8f89187a26e2273c98d130626146ee442b9316252c4e080af077a3e221a5c987128e26fc4aa84e7015d0bde17089411302184c11d852d05ce0b240e584ea825f076c6dc87ef0f82166c1a4834b068a19bc67e857d0af619346d88951105e20b44b189591406257c27e895b09863bcc28e8d350e2e148417b82f5085604bc6bd44fd89fa2bb40e58ee294070d244ac894d973a07ca16fc5e91405026616f809888eb0d2423a4943928e250c214894c9b9b36946c84a939b9a229a4e1c9c305c62a4a4ebc22d13ad37c67668ee507692f5682e848f1f592e8e80a888a93132624818408f811e2f52379c5db0de5030e00e80c2948719ac86748b78cd622da1e4c58d07910d7622d835c8b0f161c52147278bb238ba280c05317450bc6283857483a3038c0e840c381860bc204dc09b0e4e14023a1c0870e852cbe2848b2f1e2937063478dc08bc3188c2f04de7974a33426f2c3030476300c80d4a2f946628bc77a8a309bc70b8c49a4ddd898640726e1c7c11b85374e057864b07a11f6e3e087da9b9b0b8c43849f383ca44f24c4c2d505c626224f8c9f10c4227ca6e1c22b0b36044c6e14a7994f20d2453f494f929e0b8485c494f94760b8c4a747db86921f6a6e4c68f1979357e2ec8d5e93c327842ec89e29b8b1a3c6d44dc3868a1ad26e0c2b7064136f63bc83249b77273c1718a9c84ef084413b83209abf0b844f9475781b21d5a611cd5f0ae911de23b8dc70a67239443642d78a660b5a5a0cc17184608845a04db7974a1a5a56acd2f15a9) (ReplayFast.packedGroup 6 0xf6c64e8391234e2da20d1cca702fe01f40758ca30816034432b87bd22121e0c271842f07a60f5c0d14657834203ac02f8b69073615cc412465398361b1465041a389723282078c16f1af2451a075c0d101d603bc5ec8b69007203c46f041319ff63232078c0f118d6194c36e87210db21b9436b870f01de2da40788c6b01d62f6464780d1017e04c460d816f1fc63b640d2879518f2090c18c8c8d1ea6072464d82bb13ea38ec62b41318cae329436c86e50dae1dac0778b6901d62f640788c6b191e034405e81310346327c36183a1193a215c65386c50f2a1132362c16518ae04047f446c38db21b9436d8b6900be0edc1f08609191a2d343ca852302ca13ec62b46b5a04e315a359cb550d1b0924226c6091919068e36f874901de03c463580eb17b2323c1ca8449108e182464689f7062e068a098c6d90dca03bc5b480eb17b2323c6508131193e0e541c58847193a0f6476a888d1faa090c124859118f2356464641318cae329436b876b01de2da402f80eb17b201f40788c6b191e02f4206915f23523014246848f0b5e326c6538e710d7a1134098465781e231ac0758bd9191e19bc3468c1b0726195a346c6d90dca094476c466f82fe05f40bd8ca7193630dc24f8a2a8caf327c36e87210dae1c0c0778b6900be03c463580eb17b2323c06880bd0cae10342918ca10cde123424f8c370f6e04cc33bcc5701ea409a33ace0b193519be2b28a2b03d6326c62b83191d51195e36b876b0db601f460280d71936323432b848d1456329c208865f9d0230da32bd15f0cab1824650465382fe05e40bd8ca718ae30dc0838e9a8c9f127c61b437b947e436a0d8c7830e3603742ac81ab051240b2088c1b106f6216439d81108c9b083420c8bdd01d62d9a306c61304762ebc60190a90be332fc63945b381b6396a10ac2151509162628e8dd12145148645d88b508522302278c8e1123a10a448744af89f6460a1bfc8a702ce22aa1b7c4bf11490d0e3388a8d16110c5600f91c48617183c2c291970a4229ba157c4f10a8904fe2c2836f047602bc5908a61178e47ac157813e84f33f4c1c6827884cf183411d919516ce13ac809814700aa073414f8d2d095e192c1578fa284bb17a4385421f8bf600960458615068600941e881f98182032c10341559ad23782012c1550c2a16142d385850c2a00941a18fc500ba08345e282d6827721bc435887906fe21a2012c669082620f47ce8b99107a0e7c1c584131f3a099c0129099011620f419a8025027620f4806805d0b0a07e45e381c083f319a487386648383072c361413b907a0e7c0128d41201a099c2098f9d089642342c2881707460174045866902760c2c3048615201a097441b413ba01a0c540e381f9056e2dbc423887e804b161440b883d201a104c7ce86230b22087c01281ed0276055627a8f768277413c16b40258716188422583a308263e740458c1907e60554827862718be16cc39d813b0d1a1a3c07f8637064a18242c480250ff207022c4c5890c9916ce3eb913882ab05542d9421f838e1884107421d843e17c45c7821d16d917c6113821b195d087e6618b7b043e324a2f0c6651a36043460c45b38c4e317a133c83d09de3dda0e0c5f116562fb45ed8be117be2fbc2d985e10382303c133464d96fe1934113821f192119365bc821d16d517c62f88b8716f22e245b58b750b661f822f8c8030be22c0a2bdc065010610346ce433981fe0ce43f544c38af624bc57d43c9898641d21a5c34b20b9055e334809b0b0a08ec1b783c914c22f1c13d8f07109a055c579911c8c7f176c2bc85b88bdb1fb46758b4881af035c5a645e1843e17b22e7c40707aa365a161c2c31e6d1046381876b092a10444278fe68b7f00fc6f091d501b631c22dbc1591a3515ee4978aee89ab05040a1801d017a1ea21f2c4d519890f8e1f183e489ab135461d848f187108562bd85b70b7e08545088493168916fe5af8493168516de63d8221043630c22bdc57b092630cc4258b468b57155447a459597f2218a2c4c83b127515ee5088c828aef017c0328b828a83106431a453b89b21bd2296c3b10b6d04be171812e8a47327c2088ca687ff12fc1ff44ed89da0dc476f45218bea17ec1238e5c89fb03747e1412f8a3604ba276c61d0b1207b42d543718cbe0dc45d844e78a161dba260c6770b9d11ce8cb8842888316140074401868a20f21ffc51d078f156c790905c86270c4c43d81e511150e064b38a6705c6263a1bfcae321450d2e6d18a7483b30764241431383ce4402184d199114a407444e42cd8182110457e42a7a3b62e8214ec089010a0972126c7cb100a2f52123c38106fd08d62608a7a828f00cc8254121a2262322016c02d028e048462341478c421b24016c12101ca00b449e897f0c56027c2df899a813f08ec11a809f013a0f240428bc7109a33da016c0e5024200b414e9043127a267411d83c9048e0b9c166402d8c460484126802d054e0b6c0a3824d005a039409082a7053a0c2417a82e720863f3428d8994861304844cb42f584760f24166cef90e860b32153ca550d261fb46759043207a325c5a48a6a853b04844bf402d824209340728147005a25fa126c0e50242051c287897f04762e4431386570625055e11d8312828f24f4090c1210baa039421f81470c560a720a3c68f01ca04842f185e702ae))))) (q (q (q (ReplayFast.packedGroup 6 0x123430b449d8db21b9412887e282e7323c63c86071b9e3f52007c4f7191e2da45ec80eb19460f6c64e800f0db60e943ae400f87a6058427b8bd901d6328c1eb8ca107b632743ee80c100c6327c0a88c6b191e14543c3800f085205cc7b28623074a211c7e38a0f0e66288a0b9cb1d093a3e42007c3d309ee2f640758ca302c20f5c65087dd00c6327c20480d1017e2c747ff8433195218dc30286090b76180c33286b9001d05465ec8b69007203ac651840901a21dbc2e486e70e261c7c3bd878702e632740a8842f0fa20f4c1eb81a598ae46ec650415181d6328c06885511ade138c28f83d7194213ec62b816502f2069416981508a3f034405e8fdb01262334329417382e63a8227bc06302c2039c5b48c8f0502327428f890509ed147e0758ca302c2018c64f80e716d203a463585c905023274647840901a2030436f86e10e921e2c28f84330aa20e944238d9319361af408545c9891a127c2538c368a5712348af451f82c2018c1408c9d191e03ac651863909ef0e94654428181d231ac0738b6901d6328c64f840900ca034401f8ed31bc216bc36b86e10db61ddc3c582810c6e39c464d817d236a11360f4865519190a060758ca30ed6185c24680e918d6323c204806501a22c9c2198ca10aa207ac62b81790899018e25e81610a2a03ac651838d093632741cc8ca905022f6407380e916d2211c6478c6b1dae18e436f80630e921ec46508d93232e16bc2f788010c5618845124281991e05841c68c9d01d6328c0468b1d01820e64654849b0c720e6c5b480f3108e159c68a80631942465c27b85c882c303ac65180c1017a02fc653840b02c2155c2a98c6b194a03b45dc8b6917b2323c06b8c9f05020e6417ec0eb19460344654875d0c723d02140c16101ae327c05e80bf018203ac6518ca70aae31ac5dc8bd90aa632941ed838d1939035e05e80bf018203ac6518ca70aae31ac5dc8bd905fa328406b82fd194202f405f80c101d6328c2ab8c6b17722f64647868d017a02fc06080eb1946155c6358bb917b203b45b4803900be323c2a98ca5081603443f186e70dd6366c36d878b0eba221421882810e52147c30b8467874a327217ec0eb1946155c6358c8f017a02fc0608bb917b203b45b4840b065e0f5c17e885b0dce1b8c6cd877722be145c1e042fd81d6328c1eb80d107861dec3bb86db0f062214143843082c303ac6518ca708161c9c64f82fd17b2058463580ed16d2323c01c82c519420f5c32b875704fa3e82162c0ed16d2323c0758ca30816034406b842f0f0a1b9434687e281af323c0768b6900fa01940758ca30816034406080bd07a60f6c3048c9d191a3e7413280d71b3e1cfc3778f95030a14aa06bc24904ca0cd403282331a7e06ec00b8c791832119c16280d7030a062462b8107186d0b166cd86db06ee1d7424684951d823f2c61b416180fa01940758ca3081603440bf816103a2004c6ce87830ede10bc5b483db193a0afe6478639075232a20b0c0eb1946102c647826904ca326c64687db0f0e1e146cd86ed0c12328419783d722be0afc1e0849518ae138c61b82c502c11f6e0758ca301a210bc1eb86548edf1b6c462452b98ae30dc083813c85fb1c9c64f8ca705fa32840738b6901d6328c65387170a56327238bc5cf0f0a1bb40f4452b99420cbc04180e918d605fc647806501d6328c20580d10a5632341328b4d03a2366c31c83771952123c3b7452b80ae32840748c6b191e039c5b480eb194614ac30382531ff61684537460796d22d6c82b8c788a570cbc041806501d6328c20580d1017a2c7436b86e10ed630143c58dfd06ee326c21985af091a125431b8cbf186e1aec3038caa85fb03a4635817f191e01940758ca30816034417e86db089b2d3422642fd81d231ac0bf8c8f00ca03ac651840b01a21c5c3048c8d169a0bf46cd852a85fb03a463580e705fa2da23b7c3a5194914ae0758ca3191e102c068842f07a610cc31b80e918d605fc0738b69018202f41bb87e9091a12542d78c370c1232fc64686b113ca1ebc29584e31b320f4238bc0e918d6039c5b480eb194603443b787168e9b123454d4727994e1c9c3a68ca10edf323c132844c8e9b03ac651840b0e861e1c3c286db0dda323c0758ca304d2099464d8c8d0e9a2f643b78c9d071e1d743ebc39116d11dbe7fb84e309ca290462b475d91a222123a6c0e716d21d344828ca88e9b03ac651838f03d232723a1c0eb1946034421783d5193a1b4e3698c8e8e4f03ac6518ca70816068c5ec80e701d22da464787271ffe1bdc6548ca1071e173c64e472796d231ac0758ca301a21c5a37bc0eb1946034421783d30ded1c5e02f87870f061b6c00980031bc11bde25c80eb1946034458e84331ffe18dc65485c10c0a465c5628cbe834703ac6518ca70816034403e81a3186e01840c487bd0dee1e0c3d9842f07a60f6c1eb8c9d194212e4271852909221b261c68ca4834703ac6518ca7081603440d18c6b01da2da4647805f0d922d4c37acec518ad1b4e7ff838f19511b2601c80eb1946034436b878300e210bc46883db0d870e3c64e465796d200e402f8c8f00fa03ac651840b01a202fc1eb8757085e3e8412182490f062d6c6468b5300d23d4c62b82c51935068e03e80eb1946329c20581a3091a195c009805f09aa2da232bc0eb1946034436b8783085e) (q (ReplayFast.packedGroup 6 0x323c05e8bb917b203b45b480090cba198c0758ca3163a231436b873904a20f4c1eb8ca1066a12bc62b80f1100605a460d810300b600d43f581d518f234fc64640f1801202fc05d8243049e092463c8c8d039601745e38240816f02ec06080bf191e02f45dc8bd901da2da4004865d0cc603ac65180d1163a0f6c05b8c571d422d540b48243049e306c63c810300b21fac72783290b223f0a05bc0bd017e03045dc8bd901d6328c1ed8c8f01da2da40028b5480f3138c07840058012198432e8663017e2c741218249030d000e00480eb194612340018c9d00f22da48ea86d70dc21dac38187770f16185c64f849b0956329461b80050f6e326c62b91d7021a306c05b8c6b0552138c27d80f19fee328205bc5590b9e409c65040798006327424680eb1946034407380ed00f2323c5ec8c6b193e126c2558ca5186e15640bd80f11836013405b86e70e0e1e7c3db84c718ae11ac81c40b7801219740758ca3163a39ac75e81650492315c6468d33025901e60018c9d01ce2f6402280eb19460f6c24686170eda1bb43728466800712340758ca3000602dc05a8409080e327c650838f095630dc1c88ca90012198432e866301d6328c06880c1017a02fc58e8b6900f231ac5dc8bd9191e211c01c86391102462c07d82430492315c0c3c1d7191901e65b4800f0dae1c0c3f987b70ced003e5b488471bd9000e246800901d6328c001800f194a126c24f8c9f186e0e9c5b48df71a3a061a007c00f097a002432e866300f20e4425b4079801219743318109095612c2007c00300122da40078079186d003e0758ca3036231ac2ac80d102f6276c002c1b118d605ec246800901d6328c06887f30f6e001462b830f062e003a0d8c48d0012030405e80bf17722f6446286d70e0605b461b81878f6e299462b416d801201e60848e9a8007326c0018bd900f231ac0768c8f04d204dc0c1818718ae3b1461b413796d200e4647807d001203448b788d116b6072c79840799936068403c8b69063e04dc0b0c3a7194904de647831904d205f40018bd901d6328c2ac807d103a35b203cc17d00062f6403e848d001203ac65180d100be00e40b08ca50ab2003c5ac86d70dba1c0c3de872104da0bbc3e8813718ae30dc1638ec8800703ac65180d101ce03a45b48c8f18d60c640be8161194a01e400780030361058624d85c9193d003e2ac8e0716b100260758ca301a205840078ca500122da40b68bd901d2323c635855903ea0bf4178828116b2326c36e831902fa46b217ecb1d0812101c64f8ca1094612a47c8428183ea05b45ec8281193a015c0078ca500122da40748c6b01d6328c2ac8c8f02c2034458e82f116b222c437086370c721e2c654842f1ce20f4c19b85ba85e307d42468281193a05b45ec80e918d600245b4816101d6328c05d8b1d000a00ec01e8c1b18f20bc464f84a7186e12b4252833885e307d42468281193a05b45ec80e918d600245b4816101a212ac1c78c37108e05ec44041f581d6328c17e8c9f081205b45ec800f194a00245b480e918d6323c0b081f516b237b400181b105e2326a0d8c05f02fa30140d841f581d6328c0b68bd9001e32940748c6b0ab2323c0b080d10dba1c8417881f519350bc606086bd02720bc408542fd850232740048b6901d6328c647816106663aac2d7838f1952211c31c89050dbe1ec42f5802d0bdd0a060078ca500122da40b68bd901d231ac0758ca30ab2323c0b082810b7e1b7437087210f16173c65086f7016a358c18b831919361af488b416d85fa32740b68c8f00122da40758ca3118a2d5436b82490eee113217ec16d191e00245b4825181d6328c5aa8243049e092463c8c8d00ba3fec2d0860905fa06a62038ca082db0584647800916d203ac65183d307ae0f6c6508c9d066a12bc62b825102da200a0a2cb1d0d5d009e3628c1a8013003c652816101d6328c06880bd01ce03b45ec8c6b0ab2051464e83db001205bc0b28c1b18ae1b140138ca109c6101c2158ff68013039c5ec80eb1946051464e83db0012327c0078ca501da31ac2ac8c8f01a239ac375878b086a18e41ce8ca8828b0024031c391193d00260738bd900fa03b46358c8f001e32940b080eb1946034405d8b1d00c63274028800907a60f5c65083350fba46e425784e318ae05940bc81a9029e03d407d8bab028a30da0d4c40900ca156438c87150e1e1e2c05c871b0d420a0c0d4400981d6328c20480ed18d6039c5ec800f194a058405e8ae50f0e1e146cd86ed0dca3f6c60d846700120ddc24684930cbd119e0738bd901da31ac7ed8c1b01a202f4049851f036b05942718173804e315a031c0ed18d6039c5ec80eb19460f6c0228ae50f0e366c3b29163174223fc61b846b024a306a007c16101d6328c0688063193e019420484f717b2003c0768c8f18d605cc64e83db008a06d464d83b1195218e42a687870f0a366c37686e50c2e147c24684e3027106d60768c6b191e01f40758ca301a209a40be8df90c720ec46544173874e003e27b8bd901d6328c0318c9f081205845b48151191e003c17e817308ce076c6358c8f01d6328c20482fd0baa00e4068832b093a22140da86e70dd6366c3b2878b0c2e09ac1a984310cfa157c7919022836b030405f8c8f0ace03ac65180d10fc6090c1248287191a15340da8f530f0e33546cd8f650c07) (ReplayFast.packedGroup 6 0x323c0018ca7000a31ac0bf80eb1946155c003840b0012034405e8013191a003c121825316b637b414586d70dba1b8464d87210f160b0c0d58d7118ae0a0c5a9401380be05fc2ab840b010209944f28b4d03a21c8436d81ab051237b2007c00117b2039c5b4805f191e000c653800518d605fc0758ca30aae102c00486610cba198c06880bf163a075412081d70582315c64d807f063246c2000c003194e001463580eb1946155c20580d100fa003c21787850f061e243728721004e2b0404980010026323c13f8096804f009c60d800518d6001c05e816502e5003e0758ca307b6003c64e402781d6328c0018ca7000a31ac2ab840b01a201040b78011193a003c8878092801f001c0758ca301820f4c1eb8f9d194100160018ca70012030405e80bf17722f64647800f1836009c3898079048609240028c8d18ae06140ea824102d203e47284079804e1b9c05e80bf01822ee45ec80ed16d200e400380eb1946034475e885b012a327465083d31f39009e05e80bf01822ee45ec80ed0ede2da2007c0bd017e03045dc8bd901da2da401c80070006329c004865d0cc603ac65180bb163a040c1548c57030a003c01381cb0fd60ca403c884703ee07c42c885a1048632741ed8ebd233a0d4a03cc009004e072c05e80bf01822ee45ec807d01da2da401c8c8f01d6328c0018ca7081622145f486d904d209943728c9b191a0b0412086090486216c6504027817a02fc0608bb917b201f40768b690072323c0758ca30006329c2058b5b18f222145f4824f0db209943728c8d10b61952007cc8f017a02fc0608bb917b203b45b480eb1946016402d8b5b18f23274442824f1b9e3af2003c0030012198c0758ca309c6001c0078c5709fe1ab4285802717b205940b48c6b183603b4647807900b2016c5ad8c7904c2327412783db13b901e600484e3000e003c62b802717b205a460d810300063fe4095402780060024271800f1ff2315c00380e918d6058c60d810321e9003e0758ca30006329c2058009017a0434532815b19360b1c0c58c8d001e2f6407380e916d2323c63589e50aae0c643908d62801f323c0048007021a02f40ad82c7191a02045328c9b04da000c653818b0492003c5b480ed18d605bc09c8c1a801f03ac6518003194e102c00486610cba198c0688b1d00de017c01c877310ca1ca45ad8ca107b6178464e400781d6328c0018ca708160024068800717b2003c63580ed16d2323c013855301ae329464f8079016630dc04891bd016e315a048c03900be01f438987150db61ba405c888504fa024205bcc8f01da2da4002880281670424250902480f3000c06b8c9f194e03ac6518553194a06140c48c57154630da013c00f18d603b40038bd90006329c01380b30346195c64f82c51941009e06880eb1946000c653840b000e2f640078c6b01da2da46478079002232740048529091a009c61b8ab3193609a409b407980721eb43d587af0db61b943c4888501220a1c219400f800e2f640758ca30006329c205800901a202f42ab817f001e30dc0088c9d004e14a43d98723034d009e0018ca7092a12443648c9e80230f6c8878e6a800f002405e8007001f042409e400781d6328c0018ca701d231ac2ab80e716d2034461b81530e3e1c6c36d84110b7e003c3618c9e8007002407580d1000602dc635812d000e32740788b690b7e00fc36b86dd0e1e1c8403c8c57004e00448a64027804e2f6405b8c6b00f2315c0b18c1b00a634a40044079800e327407580b701e22da42df86d70eee002465180bd021a05748138078804f001c64e80eb016e03c45b485bf0dae1ddc6358009194602f40b2802718ae3284086815d09c63fda078c0b718d6002405e80e717b203c40b2816f18ae306c4088139809a2eb2078c007193a03ac65180e717b2002400180b718d604b473586e30e1e03c45598a65027230dc5cb8c5681e303ac65180e717b2001c64e8e6b0dd21c846478009000602dc635812d01a219d2021c39b193d00460d38c8f0aa20c646b78c9b09c62acc0a780fb186d001e0088b6902c200445b480e717b2323c0048003016e31ac09680eb1946034405e8559008605940138c571942001440884070eae0aec1638001000e3dac646404380222da40738bd90012000c05b8c6b025a03ac6518e650e461e2c078804306660cd464f8ca107ae2b92078c0eb194602dc6358009000604b4732871d0dca15640088b6901ce2f6464780d11cfe024c078816d87ae0cd4650412d82fa05ec64d8ab3186d010e0738bd90012197433180bb163a010c0208c791836040c4154011816e31ac00480eb194602f4037816d186e05ec0968ca50ab2061c64f838f001e1b7437087210f1640ac0d88ca1004e2f6400881cb10bd009e0b78026836303ac65184070e85061e24984a68023002406080111f3e040c08684e3183605465228c56825b02dc635816d186e05ec037805f001203ac65180d1071a327c204815100ae323c0c386db169a32340ea812d010601fc6508c57021a0042096c00900de02dc635838d193e0544647805f02da30dc0bd80eb194610240688057030e1b6c5a68c8d0006198c0968c9b084a04347ad418780de00240758ca30c0e003c0e58f2e825b01bc05b8c6b071a327c64780eb1946102402f8c050dae0e9400740b7816e327405d80c1017e))) (q (q (ReplayFast.packedGroup 6 0x6963eb81a50716328a0d2c1a517b20ccc01888c50dc21e2c0d483d307ae3284045841b097206c42a886d2836300042058ca70a6214dc61a838883532314370878b01a600c42a8842f080e32843598c8e834b0fcc651839116d2037c0d187870db637ac1c7884683470fcc6518001050a00c42a880df02c1061e1c8838f16d232a406f81610f0e1b6c8908dea804f009c01840cb80621544065417387462da20b0c3d307d606a4217403981a6231401c86dd194e1c845c0415b991a04f63ca8c8e826f0e8c64e40fb8746328a075cc570062154446286dd0e421f446b98c6a81cf23140698e9c81cb105c01f802300c2000406d817b236e377c36b870f0f7a28ac1318c9b019e0bac0cc8f4318ad01de5b4884700ed03761f98bd881af3ffc647403981c600e446286d90dba1b9439080931e961f441e981a481974754370878b0102365a04ac0011a2101e65b486db00f1020600083d301cd01e64238dea8063049c0408ca50062328c03c80950196327478e80dd193e03a406b40dd873a2da48ea86e10f1603742e78ca10b82465a06bc08101963c7464e809500f232940188ca308d6035c64f839d16d2475436e87a1098e03762ac855318d6329c2108d1481af032c64e8081194a00c4651846b06ea185c1da87710f42035c26340cb812a01e40408ca50062328c235836106b20ea41c78b69193e02a45ec828d18d6156407488f48153231436e86e10e421e2c054848f0926329c61b8fcb18d615643e88ae518ae0f5c2578ca08153231436e87a10dae1c0c05c84c7194215642a98c6b194e3f2c25780dd186d0256018808100f2025464f8e8b091a3294651846b00020a145ec80a9193a0ea45b48df70f42131c2ac855318d6329c0c981b28153185c02283db054d02567458ca308d600041ce838f16d2327478e803f23aa12e414286d919420ff43b180ea80f332a40118081194a00c4651800100f204dc1b380a9027a0e4407d8095070a032c2ac855318d6329c0c981b7185a4492065c90701ca243204acca9194a1cc456180950196329c7408491186d03ee68486a501f62b0c239413d9952020465280311946327c07488d511ea10a447d8d0b0c420252054c031010201e409b8367194a328c2358001210200047728bd9091a2c741c88b69118a1b743d084c9098e00b42ac8553015231ac653861319fd04e646c88df0bb2236a09bcca5194632741dd8f1d076612e465083d511ae035e2ac855318d6329c0c98c8680f30204018851106c2318403c40818062328c235800108fe11e464e84cf01020f4c06b81339baa2da208bc5d91929035e58e803f23aa1b643b18ba106a20d5c64f8329065a0e646508ca90116465c2c98c791d7217343f5408188fe32740188ca308d6035c64f832b022e04b45b4803f01024752096c0011ba9045e23f8c9d0002039a06bc4dd08fe3274235800107360e645b48ca9007e475436c876301ae039e1ed828517b1035e46f811706ad02de8ea83d5065a02067d986d88063035c0188ca1025a039c78e808108d602da096cc9d065a11ac246901707ea2f6402283d906a21d843b4876b0dc2457c4628c9f072e2da205bcca51942000407d8d09025a0ebc1ca8b69193e02dc65384170c46113a096c001195220f4311862b089e025420b8415194e123c64f40e781ae00c423c847d099e0eac26e80e7107a32a4311862b142d039e07d80e7108500c60408001163a104c2278031194a11f478d40fb8a8a23cc653403181020004209844f01ae11ac25e8f1d07a20d0425c80310652120c64f80fb091a124c2478c37021342d465340fb8c860fd45ec8c9f097a022c65483b70c4e03c46df8c6b0636329c8138e15033a315c64d8323186e0594799862305d1035e040800108fe11ec1c58ca5193e0e8c1d0836706b232a406b83e10826113c68580ed01e2032407d8ca71ff221640ca8c6b0a9216aa07dc17716d212bc62b8193033a14fc6358c3701b603ec47b88fd0bce2202078c0230002081a076c48d01d3124c2478c3719e6329a06bc3a119520e8c5b4808100020e2c64f847f194a120423d846b194202dc6538417089e188c06b848d0a8a039e281913281af457c3ba86e1120a323a05bc32f091e0c6c05c8c6b051a2f62059d1e30991020605980b7193e035c20a835d000232743008f1d0cb6115c351839707120e545b490611952008c0408d231c7a039a040c65b0d46115c3318c3701d2020463540eb865a0d42074c001185600dc073cca70d7e09cc01684c2816f02cc65283d308d602dc6358361193a180478e832b08ae0c6c65384370a8e05dc0cc819d18ae30dc07d849302661c1438687630f460d3c01684c881bb1edc62b40b7816602dc06bc3f11d6902ee24980b9a3ba231205bcca5193a180478e845718560aa47e58ca718ae30dc2488b4f10ad02ce1e9846b075a11fc5b48c9d007e0e4c64f8ba10ed21b846f0809781ba323a04ac8f901232c4c47e4081886e32941e9846b163a00fc5ac86d70db21c0c3b18ba106a2327c00a90f90fe61244653862b0a8901e60938123020a120a013c4d9024d004e7668d0d0d9d00466728d0b1235003e06c8883012500268128c36800f0f6c297400580023a5c1d38c9d18ae306c0b18ddb194e0eb41cd8ca30a46038c2ab8011000735d45ec400180022f640738b6900be) (ReplayFast.packedGroup 6 0x2ed4653412580fa009c60d800101ee0624378912b04c61c1442c86e51fb631aa084c027183605a407c86d70db21c3c3728109029d047e0138c1b18ae05a45b480d30076017c07c807f0002327475082d11946329420983930ada113c64f832b1006231436b86d90e1e1b0437281bb0212053415d822f0c4e09046464109804e306c0b48001030a060c6538c9b083a1d440ad410587b6327406c80271836315c0b480f9008200040de8b6910063784076c6d91ace3ab2054c0a9075a2da2054c105193e009c60d81090dae1b743b58721015205bc5ec915307e613ec64e8ca70a460cac20883770e9a30da054c0010cde03b46478c21012202a2084c0db004e2ddc60d4105804e306c1d68b690076036c6d38c9f075a2da406d8027183600ec62b817902c612f421383bd034e0e7c6f08a45193a1b5c6a3876b0e0603ec3db8e87186e067429140eb804e306c0b180f9194a03ac72b813716d103ee0bc8001184203b613d8c8f0122326a075c027183605e47328ca301b60b4464e83e109c6291206bc179004e306c07c80d716d2036c2f982d10e2632740a780e989c60f8206bc027186e306c07c83a3193a395c37c8703161e02e61cb8c9e812303847054081891a125454d8c36806300c41c8803119462da406f8027183600ec2a88001071e0e346f08ca90dae1b7437080230e061c843c5808101ae101461a8e54810332942a8802718360134653857322ce063c61b404d804e306c0ce8193033230dc6358c5702c6054a018c5511946009c60d8c9d006201340bb839b16d2475406f86dd0e420e64040840b194e159c0cc8c6b18ae058c0d340819952328c5b491d50dc21e2c2a880d6809b00c464e8551194601341cd8b68809b000438b8ca1011630d48cb4031804e306c64e8ca3000232940188c3701ee0134635857302f60be40b7816317b2315c0cc8ecf0ae901360188c37004e306c64e8ca508de01340c98ca70922238a026c027183600c461b80f7193a328c652804d16d2475406f86d90df6359c171811e809b32746528027183611bc0008823073a32a468588ef107a081c88688e8806300c40c78e0f031e32746518551163a2da48ea86e107761e2c2e78ca1232e17142de8caa806331ac64e8ca5004e306c237802718362a6c434816318ad009e0188027012232740268c3701fe02e4651808101d204945b481a901d503a628684cd1f9615d205cc0b9193e024464e80e9072e0e545b4803f00ed03a605c8c9f000200c421e828517b21b74390804d186e15446b98c6b0fa2315c726804d186e00c407f81951f82009c6b98570809b02e464f8091193a009c65280310aa20004026810118ae04b45b4803f01d2328c1ca80770dae1b74381872115e2329c21e8569050a31ac3e88bd881d304b45b4804d0202315c05c8c9f0122327458e91d50dae1c0c75c848d0f6d01360748c5701da03ec5b4804d024503ee6358091193a00c42a880cb0dba1c843e88e2917b103b60488c9d004e00c40008b1d01da329c0c985690ac6328c0408dbf16d206a45ec8d57050a095c40790f503b21402076c0e918ae009c65280310aa200042488af10e1a34743d186dd098e11ac09988c501d743d45ec40e98122009c07482a91e3a049a074c0e9194e009c65284910172327c0488c9d006215446358573072e2da406586dd0f42131c235812681d3024401380311d8e3c7c09340cb807e2d6205cc091004e32940188551017211ac2868483020a032c61b849323561e6c3b587030822457c3db8ca70d6a3282065c03101721434048802709060414266846b193a0cac6528fcb18d60c6c08440b981720004018802701220dd421e8dd5076902e60138ca501223274000828517b2032c65083d901d230dc0928b69165a231405c86d7091a123c3bb8fcb194e2334635819d036903a60658ca100020a145ec8027194a124c05c8132819700041428bd90196328c1ba8027194a00c42a880eb186e124c07485230ad231ac076912318ad03b64b687d081d7009c6528091193a04945b488c50dae1dac42b8ca722b603aa074c027194a024464e84931d0e1dc468e87b718ae217c0808f468197009c6528091193a00c42a880010812020406c80cb085e2da43c387d31b36458c61b40a9832e326a048c027194a069464f809119460fcc5ec80a9194203a45b480ed017103a604880fa8153009c0488ca307462da41f98bd9034a327c02d8ca5118a1b5c36e87030e421e84054846b025603fc0808c3718ae124c3db40a9804e329401885512356131c61b848d091e03fc7e58ca7204e03a2048c1a5193e000404887870db602a465081a317b2231409941a387d60a12048c1a5193e024483780270812109c02d80310aa204b45b480df085e0f4c1b983b90b42217a074cc570fa231aa054c027194a366c076915e8123327c01384090062154400080a9066a0d746508ee517b203641eb81a9085e2da43c380911b3614aa054c46b193e00040d8809116d202a43c386db118a2f641b082848153037c0138ca5081200c42a881a3085e2f641e980a8812311ac64f8027194a1024018855101d2131c1d486a706ce1e6c654876b01220df20d8c46b193e009c6528409084e00c42a8848d098e1e6c3cf876b0f0e457c65081b30a6206c20d9d0790ae506c620e91831f3e0f4c5ec80d9085d)) (q (ReplayFast.packedGroup 6 0x3540b78067000e329c209806318ae13ec1f08c9d08de456c61b80f7218639dc2a883d31fea07ac3448b0480c700646358067194e009c60d816f000e329407c817901ae067403186fd1cae03ac64e871d07c21c445c540638e3e03ea00ccca5004e306c00c8b6901a623140318c5702d20b44084800701d23272031c01916d232940348c9f118a1b743d086d90ec61b5c3b583bd00c6329c0138c1b09f601c41f08c2b193a1234237832b200e13241aa85d9068501a61de801900c6329c0c9800103fa10745b4808b004e0cec0348c5709f62bcc0ae815f003a043411e88c7022101a619d8027183605a40a9401980320e5c00c8391193a106c0468ca5004e306c0008ca3000e0f6c0b48c57031a01a442c8c3700e6329c7c984fb197618cc2a5407381b2102c24881248033327c6528027183601c41d18c9d08de006461b8073194e215c3b68d671fb21bd2039c5691a25006664f832b004e306c2378065008201f400080f7092601cc653819301da3a1c80380b52256006440787050e1a32343b187a3037e0d546d884c881db1db46b381751cad01ce8b38d1f10ad01c60138c1b02ea001a034c18d22b6344c0838fc10add019e1de8063004e306c65280d502fe05bc2aa8007034e0e8c38f8c9d1b36215c05c406396d2034c00a4051872e025c5b44015994a32840138c1b16d200ec00a8ca30aa6378436b86dd0ed61e840318051193a11bc42b84c7193e12348cb85c10775018e20f8ca080a3329400a8ca30aa62da42058027183600ec6f086e10f1610bc1e98f9d09c62da46528ca3004e306c01d8de10dae1b843c584030ed6154c20586d3193e0ee424785d5171a0df429485270662062c2604039804e306c0c7819502a231aa00ac515194a009c60d8b690076000420980150072113c6f086d70ed61c0c8b38c3700a20e2c1d08c9f0a4632a424780f102ee066c0398c9b00bb18241364051882600042278ca5004e306c64e846f10ae327c25c8f1500a231ac2aa88e680a3022c00086270e7500e658e83e2802b009c60d8b69007600541e983e717b205d407340158aa21454652802718362da401d801500e21b5c36e876b0e06100c3d09167186e00e464e846f10ae131c64f848d09722a6c8738d828073154465283e109c6145404580010716327c291848f0a52062c71e8c9a802b2da400a83a1108d00562a88ca5004e306c01d8c9d0cf611bc6f086d70dba1dac3d088570996327c1ca8447195220f42f48960802347746f0400f8716327a003c007002201740078b69191e00e44238f3f0486005201ccc8f001e2da4003801100ba16844018243049204c2007c00719460ea465480931946001c008805d004e306c1c88c9f08120e9c6528d0f18d6010409b816d001d004663c8011049e323a008cca3004e306c020800700d2014400880f918ae021c0008d0f074e31ac65285591cfe05f40bf812a8023001c0088b691006090c034805d191e00561248dd71919004600383911946001c00a8ca500c6009c60d8041193e03b41e98011023a1be4380870f0f4600e4653848f0aa6131a01cc335004e306c25791b918ae138c42a8f9b18d6060c0338c9a8023328c01c8015000e03b41d480111952024c6518c9f081203640138c1b008210cc3c38e670f0900462358ca50aa210a400840ed9946327c2048007004e306c02082bf001d024e31c8c8e80c7005465180d9004e306c0208ca107ae024c37386fd023a001c0138c1b0082328c6528ca107ae039c5b480d901261bac3c58407085e12fc7708062802b00545b48ca301b2009c60d8041011a05540768802802b0e9c003cca3193a39ac37386fd1b363a845b48027183601040828ca5000e11b400a811b008639ac37387651b361b8c1ed807d00ca04cc195861704d60d4c360867d03be175c14b8da0802b009c60d80f701f230dc62b8aa31536180c64f40079cd61b9c37e80d90082001c00a811c820b39ac37386fd01b211bc72b8015000d00e665180d9004e306c0208105194a00e464e846f1cd6001c3738015029500e631b8ca3004e306c020803919420f5c203800e807305340828ca50c6e328c0138c1b008200e46538553081622c43eb4039829a04146528ca302b631ac2ac80390fad056e0a683330fae054e0138c1b0082231407383d3097212bc271810918ad05360828ca50c6e328c06c8027183601040468c9f0812003c1e983d719420cd409b8c6b029a13bc25787dd2372315c24284e302a62da4084815482a70cd4033821f079905366518c9f0812329431b8001194e154c45881bd16d104de20480271836010400783d719420f4c06c85590d421e2439081a70fa205fc62b84af194d04ce2048136820b041402186371946009c60d8041081204cc64e813787b6003a099c3a7020b18dc65180d9004e306c0208b691d42327446280e70dae1b841e983d70e1e1e2c6508037071a327c20484330aa2041465381eb2372315c2718855021231aa082cd71082231ac61b9025020e0412096c0271836123425091e5186d01a65b48c79191e2d6c88c4037891a022c000807d071a0e9c1cf8c9f16d215dc65180df118a102436b876b06ee0054096841f186e127c653806918d600dc39d4069804e306c0b78557007100de01b826300d2326a096cdf71a3a022c0138c1b0002475c7f3812b9936) (ReplayFast.packedGroup 6 0x32840418027183600046ce87bd0eca1c6c00e8bd90096028c1e98c8f063206ac2ac8ca3072e0e8c64f88ff193900760be8027183605bc00e404d80be36145ac404982c23b92021c397194501060018ca1065a009c60d804706a21d843b387770dfe0f0408e84e302c6416462b403181c2323a00ec091191d006602f80db1b0a032a00ac009194a329c0018ca1004e306c0008015193a011c237832d003a2da406586d90ec60d441ec8018803b009c60d8009194a005464e846f194e000c6508001185e2ed45ec808707b239dc07c8c56802b00740b98027183600ec653819f0002007420b8bc1191a2d6436c86e5002a2f640b7813c802b000400a401d994e0004003801997b200560428bb4801300246534007804e306c0b780068013005464f80031942009c60d8019003a0024246849f22be010461b401d804e306c00c8c9d008e000c6508015193e0cbc20685510aca137c65180e307aa1c5c2178b690f0e0ec46cd8765195209ac1a985af0b22045c22181388033000c6508015193e10340328027183600041cf83a7074a328c5b48ca901c600ec01180790e262ed464d817d236a32344078199033a315c61b81631c760b4c8db40098006328400a8c9f081a019404180271836000464e8009082e0eb41d58b691952036c6ef80230dae19bc3de8263019e06640ce8c57186e058c0724009993a000c6508015193e0cbc2068ca307aa00641d88008803332740018ca119460f540718c9f1952006462b8199012615343c286ed1fee138c87540199946009c60d801902c605e407c80470f0e1e2437e872102360b6c6b04019800632845b28c8e802b000c650838d193a0cb41c98ca3080e0f541cd800996d2475436b87770785000e0138c1b002a000c635800917b205bc003839300122f640018c6b004e306c0b7800701520052004c051083e0024651800318d6006464e8015004e306c00e8031091a126c24f8c9f186e102474380419a3e451a018c01d000631ac00a8027183600c464f84b91f26138c1cd8c57148a2da2018c0311d9a2da2018c0091946102400c8c9d0656019400e8515000631ac07180271836011c1de91d51da61b5c3b5870f0c2e19f4018855103d6315c03f80f902f2058c68b814f1c761b046718455052a16043f340318012328c00c8c9d23aa1b74390840900ca00740018c6b01c6022c0138c1b0002013406782630062315c27d8cf70a9d00c603f817902c616ca00ec00318d6002465180e3004e306c653817f0aae386c00c8c9d002a1c7c36d91d516d2010c38d8019193a1c7c36d91d516d2366c653800318d60054013861701021044002c005186d00260018c6b002a0e4c0544003802a00040188bd90006104c1f3856d089e0024064808b040d002600a800308260e4c64f8019193a022c0138c1b000207f45fd873b194e148c62b8c37092a03e400e8fe68007006464e808b0002328c0018b6900be037c8ea86d70012327c20d8041019e07f442c8191194e315c64d840b00ba2d4a020c0151946000c0048c9f073232a400c8c9d16d2475436f874901be098c64788470c720a3c16e89d28013010400484f9186d002620480150082002400c8c9d00062da48ea86d70e061b6c06f805f00023f9c653856703d607f462b826300fe06046ce4009804e306c07a80f70011010600c8c9d00821b5c8ea800316d101062468019193a00543b587030c2e327c24d812d194d000e00180318032327400a8027183600c424680410092327c1d68ca3000e03641ed8617081205a46cd8c570f0e38140fd404980820e6c00a40418062023400c8c9d002a2da406980410936329c0968d1d009101065b4848d0032327400a80271836327c0aa86d70ed61c0c74380b50a4644ac3274031804e005400c8c1b0062315c0b48007075a2da464e804701ce200c1e98243023d00c600c8c9d002a009c60d8031186e03dc0358ca70082015c64f8523006d015e1c98014808300540188c3700d6329c0c48027183603dc030807d00323274023800119460364020840b193e106c42c839b0732098c6c280768083102401bcfe7092a007638687751d0d006600a8027183600645ec8037071a327c00e8ca3000e03640b7816918d6315c1d38b6902aa1b5c0188c37082201ac6534031820e409200ec39f0029006602b800107d6028a00ac06700322f6400a804b0082329c00e8c57194a009c60d800101460f9c1f58a21194632742a9846f00c6131c265848d09221a3c0188c37188a344c0b18c6a80c7009c60d80f90f3a1e6c6b387031cae459c0b1806280cf00645ec8015009601046538ca5004e306c0008c9f091e028c1e983e707d6328c64e861723b623fa00ac041194e0ef45b480970029018e61b8d5318d50106020801917b201461f783ed0289010600c8bd90002029c0138c1b00823274023841d003a315c07c807f00322f64000824300c60084025805507a22da463c84e300be291463581fd04c608dc64681bf04661cf436d86c723aa37841958ca300a2327a031c01917b20004051404180322f640008b1d1eda13bc78c401d80322f6404580010082329c27d8199204e057c00e810d01422ed477c40418082328c00c8bd9077a018c76683ed0d9e187c0a2406396d2037c00a4041800200645ec83e7211a217a00ccca5004e306c020801918d6)))) (q (q (q (ReplayFast.packedGroup 6 0x2294450836f0c9101a6030889680cf01944538067113e0d2402f859b11521f1c38489f90f26229488288a080cf019443e88a71a9e225c4d888a880cb229c01688ac80c7353c45440618de63c8c7de405f8af208143df87c9112e1bcc43e405d912e16bc42f9011007221f202bc89d00ae332443e88a51bce225a02bc86100ae17744548af505ed015e1a288a5113a21841b3889f1ab605c434b4031804e217c334850d1cc61332013c81b114219cc1b38cc9004e13b443e870b1115009e4508673113a229486a8ba50d21005e44e836300624184454885f03b621f42c8881b10c201d445182e51116005c74584ed1142009c45240179146227402b86710d2221843fa87cf0e6e1fbc3c687ed1032205444f847708a6350c02381150afe005c86c832b0b69005e00b81c3041213f41144031806212f41b190610c364354287843d037235d41fc4031a0c222a425e881b1d16356c287843d052222bc018906280af17742f188a920c2229a028c86102ea362c3f782d904de1dfc1ee83bd015d013689885a68097078c4f489d903ce27fa024c9e7143a29240f08a9c800f0c4c003404397ba0b22020c53d207500e615b8018806f161405781ed03de47b41e78034806314542b740278ce60db46648b9f0792109c1de8d3c8047188c455401d9a8a226a00cc1ff00010056698887c80273e343f780118f1a1004697400f801e206c04d8d8a801f226417988968017305460e8217167d00268c78c7e800f224445381e1110d00165a58c4d0436313a001ce5d23e243e2000c00518d600241e98001193a001c1c58ca300060054650400980122da40138c1b0076001c0008c9d0716328c06f8de10dc21e2c0018ca1080e0e3c6548093086100060058ca5004e306c0048b690076001c0018ca108de02dc651839500021b6403b4001804e306c0058ca508de00245b4800319420cb4003803b016e328c1ca8ca9061a31e4000876306a20f4c1ec908d17b1002e0048b69000e000c6508393071a328c0058c9c8013001c1c88011194a003c65180031942009c60d8c9d008e0cb41ea846f06a200243b040118736001a007c397000f003c0038c9f000a31ac0018ca1004e306c00e8ca30026344c5b4803b01be0042009c01d1946003c64f800319422c742a8801900262f6406c83d71a0d004e766801307ee24ca00cc01d1946000c6508c9f081a00645b4401d800e0014635801d0ada15a42b58ca7000a31ac0c780031942009c60d81431d8a3c2475f8c5709ca14ca00ec00518d602540034019800a31ac0018ca1004e306c01d80df0e2e378464e86e10f1610bc1e9801587ae20345ec400f891a001463584f9000f327c0028c6b000230dc00384950926329c7138ca4800f001c0018ca1193e457c0018ca1065e1034594876c8017475436b80098eee07a2003c027183630dc07b80031942327c206800518d600041e980071946002464e83d917b23b345b48037194e064c20b8569089e002c24686232265002e0238e870ee21dd468e86e1015644aa004cc37000e328c64f800917b205cc0018ca1073e02ec6524009800e0fcc651400787a6000c650800518d60f5c1ea8bd9101a3272002c0090016328c2ab80e30006328420780271836001464f8007193a011c19683d50e2e10bc5b4878707361d948aa8ca4800f001464f800b000e2f640048ca30aae00040c38ee4800b002c0038bd90012328c2ab80e300063284000832f000a327400a8ca5091e2e346cd800e800b000c650832f0012002c651855701c6103c1ea8717085e2da43c380051b362e3200ac00b000e2f640048ca30aae038c00083a7074a01e4007c7870091002e004817f000632840138c1b00163274023800f002a0eb41c98b69193e036c6f086db0af5005665280031942020c0058c9d0012103c0bf800f00322da40138c1b08de0cb41cb831b193d003e004801d001e00545b440058012009c2478081092a00146524015872e0eb464f848f1949003e0568263004e306c0058c9d008e00240078de10dae008c64f8411186e00546474023804e306c0008393082a0e546528ca922ce008c61b80cf000632840ca917300710076056801d16d2009c60d800b193a011c0018ca10012103c6f086d70dba1dac3d08e87193e0e4c65285551e7500760018ca1001632741968009004e306c1cb83ad193e11946524015800209a41328c9b191a022471e400f9a3a1b7405680271836002c64e80471bc1002e005801518ae021c007819502e6000c6508009081e05fc0138c1b0002017c01d80db1bc21b5c36e876b0eee02c43908263034e033c20a8c9f065e457c28b83c4801f00240138c1b186e0e8c5b4803b01b6378436b8411001d005600480031942009c60d84e5148a05ca005c027183605bc06e400980063284005840d080e327c651800907163272004cca70012000c650800b194a009c60d801516d200ec5ac86d90ec61b5c39c800108de0cb41a883d307b20efc5ec8a4518ae06644078c8d191e34fc8468c78802b000c650800b081a327c20380428017005464d817d0006328404180271836002c5b4803b01b60104026400b802a326c018800b003a01061348c8e8017002465280031942009c60d80610016019461b8c9f0096328c1c88c9d08de0f54020404b80ca02e200ec015193605f40048ca50006) (ReplayFast.packedGroup 6 0x199c1e984e711e616dc5ca803516aa01545f940a588a212fc235848d0eb62d5c222891911b614741a48cd68147199c45c40a19736286c110821b1811027e5b88c42812f115c2e84095922221c45be88bc81272f245e683d5179502460f2917e811f00444ba408d8eb2255a043c35f028d020e368863a810312fc2c4407d8baa295a03cc7bf0f9218fa039c13f1bca055a038cb5b00d101ae26f90ec80d3003c171885c806341040184043a26a010a033c46306f501968088e8280c72d7459a405f8b1a091a02ec4cf14510116022813280af17ec1068419064e2ff43a085ad107a0e7c1b38057064a189c57f873b056e049c89c8d4080af2ff4007864d206500e617a860c806f0d6c7c14031806e3fba013c511223d008e0ff827700010076176802d1825005e1718876802b0044435401385c2003a008c2e3001f003c00888a6801f017c0074011801e004401183d3002612f400b90ed1159004e008906100260044430801505ca139c4454015801e2184009801d1132228c0a48683096a00542fe8fc6802b21f44548015112e463c0ff8c5b0d3a317200ec00f003a37946c54015801e01c40114013801e004404680228023003c008805f114d00460078023004e0044456800f00262cc444e80311152005443e88a50bbe10a401c8cb300a30e7c41e4039841e183c51f40318c56003a013c00f0c5602044544015801e1a0c6b24013802217f445640118d1e217c00885f51152404443e8039112d0046008805d113a00c444f800f0c56161441e88a9068a19c434987ef0f1a004c34484d30a6a228c0288b008027227c4508539002500460088d5b113a229402e8db6801f0194455800f00ae22b401688a700c600c400a802680c7019c02bc87d001e019445588af00ae018c4528079114e01cc213806a80c7015c0078065115622bc031889d085201cc0344063801e3a2c02bc87d001e019445588af00f2229c02b91990e56018a02bc065115621f403c88a700ae109c457800f00d71df428a872b00d501e62c3800e80af003c02b80698b0e229a02bc87d001e019445588af00ae22a43958167120246641a285c280af353c0074015805a229c03280571155004602b8026801f0054453802d115a227c007889d06920194455887d0bca004438480691151004600a88a7005a22b444f800f113a0d2403288ab115e2294008842902ce27e4454401590fa0194455801511360a24457807921be22b203cc5fd21d201e400840159b1201f400a84bd001e206c2fe869f0cb22c348f68d9080fb21f403288ab115e22b42f48da8802b01f400a88af0bfa21f487480110e12137c454889703fe463c65b407d802a019445588af10fa43a42ef806b002101c62ef887c80bb17a443e40159b16003c42f81ed0c3a206c6c891ed06d63e0c02e400f80ce22bc00780110a1e22bc45086790e123dec21e904509be22a428a8015114e186c2fe846106c6385c1fc401580ca22ac457801520b9003e03888a700ce21f4308906b114a019445585e5115e27e444b88a903fe1cac2bc84c10a36003c4514071a1d2019e1e98065115622b40168017114d0196457807100ce019401690471159019e03888af113a020c04388a700ce22a403e80110bfe137c30c887d000e07cc44580a510c2176c04740879afa17e43ea801080cb229c6be8065002101c6457808700e222b401688a700ff17ec63b407180ca22742c385ff09ba353c4538071088e20a429d8dbf09b501c6032807f00e1021e3a58083915a00b44538d7d00ca22944578c3d1141020644b81ff10f90196881862100bb01744544011913e229435888a123320dbc2288081010617fc00888a7010e019423840878c6e114433c8819102a0d1c1a6834921c61e34851858909323c9c403880b01fa1e5c3dd84970aba102407184310f0e1c1c36387fb0afa0a6a008c8a10022438a041c8a1115a00b445385fb0802452a040c087114e22ac04180810bfa02361e980171159021e45586b1233200b4456808310fa17dc39588a8810722ac040889f11420dbc3589199114a020c43e90e30bca11443c68f131e4e0d34851858909322024405842d01ee1b443dd863d0aba0a243a340839666229a040c89f11420dbc3589199114a227418484290f6a0f1c3c688a9220a34bc45383450bea20f2038c8a10cf21ac48cc88a507a600b445685911b6a20143e0878d220a227c03888ab00ce17fc45488970102109c1068ba310f902064528db5100e1f343aa86b710fa15e42ed81ff0b72124c155407f805a22b46a088970cba1ac48819199115217fc33382e705e6226416482cb10fa3c6c10985db03fe0abc65c4071805a22b445286b1085201cc8cc807080cf229c01688ad0d0a019c77b889e80cf229c01688ad0d0a227484a88a7114a00b4456910300cd01f6453802d220622b203cc2b30d4d01de1a485790bae29d436587c1049901ce31b859100e6229426683450e120dfc454407380e6228c28d807080e7164426886370a123c741a2837f1a0a22a2038cbbb00c501ae38488a880bf164443e862b1152176c02f889d112e1bcc3e587c1202a3ca444581db013e3642033c8a1220a01963c690e280bf21f4453806500ce001c44b805f113e01ac5ce88a480d7017c44f8d4f115215e43418ef70b0622aa02fc05f115218a438489f91156)) (q (ReplayFast.packedGroup 6 0xde2031c03f0c3e449c004803d000a123434f80870cb21a1452b8e4507ee0d94409403d800a12346ba8e17011e43b42fe803d0d3d002630f80091aea0982029cc1323d2018c22283788013187c12f84e7007e4604002848d0cce00248d185451a3235bc67f804f00d20014192821508463002027cd7f16c50026004800b8bfa3c5a004c069000a123433380090d063574860862b231e18c40018214801301a4002848d00460024027805303ca1a7c26184630015002660991e903ca002434f8063088a17dc1bc4063891a115447289ae801347a434c868506f207fc2ed800880a71a140318068809f001424688f3182901062108eab0bee1ffa01fd181024d00160348fb1000900562ed8734800b001400a403d8c3a196426a8d7701120c945868db3227100ee34c8664800b1a1c3ea803b00822b1c745804f012e0e3c1c18f1d000a0a3401f40058d0e1f5402084570076013c04b838f217a014c3568315041e0e7487487fd08d61a3c01e8d73150a098426480070f361e8400287030dba1edc5a188c5176d014e7628231184d00fe18a82010d0e021402982bd0172373201ec0411d161f54343803b009e025c1c78f1d04020e0c1e88315041e0e541ce90e90ffa11ac2ea9103007a023401f8c6718ca0f6c049403f807e01b4007887310ea218c0548870811b43a40208e8b0d0e00ec02780970faa0e741c78395062a083c78e820107060f4401e87fd08ae11ac2ea9103048a00fc036808d12de269c4d480a9135500fe5e78b2517a22f4c01f80b680db0fa40b28b4b18aa01b405b8c52807b11ac347803d00cb003c0f288d8807b071410b803d00ca02747dd8b58813b31b45e183d918dd01966568bf11961013e22b90e90faa1a1c785838f0752013c258404180823732031c0a10426083c10880651c66007c566404f805e404c10780a08083049c01d8041009e02c2020c06121d21f543438667060643046f2804103e6018c0598d2a809f049c01d9103019600e487487d50076008c09380cb0d0e199c18e830105fe3dbc7f79013028e013c1ce839507062f7407980551bb2095c04e81f7178e150c68d845f0a25013e8098dab096212cc331845f1d8e34b47ee8f3103ee095402783b5082e340466340cb8046018487487d50d0e07cc067831d014235d41ce80d11d8a032a068c00d03e6034460488310b2903467f981e303fe2862067d0e903e601843ea868701660b2c76280a1073a032e39684b28167198c15084b1073a0282030c2132052172a01dc7d50baa43a4881811300763c2c065405b860e2eca01dc7d50baa43a41a2803b06f247a40308c1280771a1c3ea838f07420ea488190e900b6044c333846b08ae441c83486ad09de45b401d82a5001d00ee54286670d1e00ec5af8b610166457a01dc03b09921e8436e8b7716b2034406f8cff18cd016e08985d52026032c22b805b1e15032e1bc91e916a2304c054800e81770b8c2ca40b9864a3eac66340b5a30612ca056c2e1112502ae8688832815307fc33f85791e4a2122053c14716ae3912048c44b1c6d023e130804f1025016e1c784b080972d5c1da4023801e42c4025805b1622222401188c08097016c0258345011e024468585fd014e016c5888023110d029e047805b0096342c2ea86a30cb219745888d0917fe17f405680a710a227fc055905d10121b4416a90e1154e02a451e40ab8a2a14742928ab9156a141c6d740a780b6023c0258345012329d43df8ceb0155023e02d8b11014e34240b5404b9a12023c0b58d0b0bfa023c02582e312ed012e047805b0d46196432e8b111a12024441f917f00960b5405489fa815b27f40488aae815745ec7ac408f9a161a8c32d80ad00b6023c2ea866d162234245ff8023016a1d6478e82e3126a02ac49240b585c624d4494878f124d02b602d8d0b0d462c446848bff0bfa008c05682e3125502b632d8f1f1bc633d41498d2705c624a4228807715be249412c8ff280b7342c2fe800f05c2003c16a805b0d462c4468489e31082196432e8a05015302b4893405b80b6003c35186590cba2c4468480a910a6291c8939033015b099c3258e591df102a65888d091232003c05c81e51a161754047822b100a428c0078b1117fe02a202dc0ad173a003c351865b015a3c7c685872500b6048c01791870a1a2c44667820f16b6247a056cd0b0bfa003c58880b52116003c0478d0b0baa1a8c5888bff01720b8c4de845105c2252c12c89a9104202b205cc00f1622428205ac00f16220b8c16a898a815b0d2487b8474811f02b40478b1106f102b668585ff015902c600782e310e502b608986a30cb6121c0478b111a123c5424286ad1cd2196443982d911960b945f1864b112502a617189bc811f023c58880a7804601a2047c89723ce023c6ca8896811f225c5888dad0d46196c0898f151cd21c94243846b112e42c4054866d1a162ffc04783451a12044c4bd85d501562aa4053834b0bfa2aaa055c429025e34e2054cd091185029e28e8517155a3c5455b40a58aa2051c5df901303e601a425f80a70bee02948088915117a244428e81ff1969029e0a38069001e12fc246869f0d0a029c72283451a5e0b8c3c8887310e21f142cc40a78d3e1a140f98e4b01de02fc060820d0c69029600784bf08d6123433385ff0bee1a6405284e7014e11a441540a78486) (ReplayFast.packedGroup 6 0x8400f803d0baa010c48b802303ca23ac46d8d49097e0d241718b9313be0f7a021c00f11ce2424483803b8cfa114424681e50eb60a4c6d04023807a007c2ea800b004200240348005091a008c00788e708a21d6c48389090d023ee2011c005091a008c004800b003e008402181db0832312419282e7007637347d58f67014900ee47688e911d645dc01d88f08087001424680090016007c6c081431996084401e8395010d00f600f8021001600240348005091a010c01e80a70431010e00f800b001200142468043007b00f41088ccb0771010e002848d0012002c00f8043166201a410c8d55180e3ba4722836b0b4607240258ccb0881012e246830b0771010e598801f001600240218ccb0a81010e30e869f0cb216941ad8005091a39741dc401f803e17e434f86591f8a18540268f170cba0014246835b0e82330421d8043001e0014034800b0042007c2fc8b310d3e19642468fc506b61d04660804b0716109c1a2866d231e015c10e858911e224644618451052607fc32885b1196d012e2468af90bf210ec7e2838b231e012c02740439bae010c6e6404f891a08742478493013e042c192404b891a449410e848f0926027a00fc021001201a4002848d0bfe029c00f8033009d007e00480210096001424685ff014e01a41b9801f009f083c10c404b800a1234004802100d217fc05383b7007a086201fc1cb039241f4696402180d200140108b2f1f62161c00782e310e221b44398be510c500f604286850b8e1a7a010c00b00421424002848d1ade151433386ad19fe00ee7d58dcc80430014246800b00421164677865b0d3e00ec80c820b007a0c54245403b800a1234005802108b2196c34f8d6f08b61174333803f1e3200ea01fc005091a01048d18069007a08546ea848a807b001424691a300d20ea41c78063042900ee0f98de90b42122a010c005091a468c005806918b212141008123062a449c7748485091a3ec4020820f042a37542968b3118c5006e7638c5920e61212005c069000a123438480550d5a143401d806f1aea135401e800b00362cc41ce8021011e001a010c12700d9006e02a86ad007a002c002848d007613546ba806f0a1a049c2838709001201a400d8561190206f43d480211d56460c0368127001e01940f28c131675006e02a86ad007a002c002848d007613546ba806f0a1a049c283870900d2006c2ff839d04c200fc025806c80371c2400d80c9035a15cc22385408097003c0f289150a4a240a00dc69f0cb20154356803b0a0e00240258447087211243d4801b00422ecc17d82ac80971a7c32c80550d5a008c01d8507001215cc18e81af1a1e02ac0de90810042294c413403d8076015428681270a0e1ab4002848d1c2e00f472581f3017a0304224806b190900ee02a850d0e120024002848d007643b40258079028e2efc5ab903b2282397402d83b4809700ec002848d0d061c2402a86670096397419f90c10606158c192404b807601a4002848d0d063574384918f042900ee01180550a1a049c28386ad0e1200240348005091a199c025803b00a615846408ac30d3217fc2fe804f00be37c41da8e1d00ee06647e040778d9a0254433887910ea21cc03b886880bf123402f8eaa80a700ec025870900d200142468573064a46343bc8215072a086201dc04b00aa141c2868709000a12340118667035e15ac029820f205202140e9815900764202029c005024e01a410c80a10bfa014c007404b80aa14343848009000a123402581af0ad602341dd9081014e0d6c72e408d8bfa051c5ab8e5d0769012e025832480f314343848561158617f40a38b5700820ed2025c055001200142468f87009615cc21c8449012d012e283850d0e1215840cf8ac30a9e17f421081470095015603c8575184611240468055177e0c9404bcbdd1b99021e10a806880ab025c0438079000a123402a870900d236f410a4097811a021c03c85750892001424680550e1201a4333806f199e392c1d784db012d024e72585a8811b447c6c5408780f215d4002848d0e1201a40438085072a0e5c04681470431023603c85750716021c88f8d550b5101e63848069000a123403c85fd223e024c0468087010a355410c408d80f2024c2fe869f223e04d4002848d00aa1c241db835b0119024e50a8e170b5102362fe8069000a123472285a3042a018416b40798e1201e48c7809280f301e40468e17142a19ec0378005091a015438480690cce025e0368f19000d024e0028069091a015403c8215224e07ca03cc08d001e1c240348005091a0dd404280870042051c2448d0f014208648f483791826175434081ff03ca01e479440878e1200142468086811b001424680550e1201a46678201062a1ff41078215043201048f0408780820e2421c856e810b0844066916a80db2fd48f48379182607fc00a40639f62463a004c00f0146002201fc12717ee00fc1f2405589f2468c2b840098012362a01fc88f050e2d42004c03f0c3e449c004803d09ce4604002848d0046199c03186990bfa17dc2db8147177e07dc7988055059a02141da843700da289c6008cff064901b6002848d00c617dc004912709ce199c8c080230d3216dc2fe90131e6207dc02a80850282411c01f861f007a01b2042c39518e901b6002848d0a8a0ed421388f317ee304c41c8b511776))) (q (q (ReplayFast.packedGroup 6 0xfe01680151a4a01a401f804d00ae017c34987f70f7601b403882f3155637745574071805a2b246ee8ad280db2b641798aba80bf01a42f48a0105e601b202bc02d1de63f342f48af6809b00540168a1315ae3f3201fc02d162a2b7457d8b0b08522e9a015c02310be0054315802d0b161a2c22f838700be174c2ea802b0a2a1fc448a402b8b161a2c22f805f070e070425d402380560054016875f0b1600440118037007e1a2c1c390d70baa18b4317804d19e21fc417385150a362b5c2698c2509661cec192404d802a00b43158c50807f0054315802d18a200540088621009a01dc292803f00da1fc201fc0150b5e0bcc16c803f1f9901360168015154e0b644bb40378c5e082a015c071002b183c58c858b20c217d401b80571b9a183c0269041178e00ac6eb80670029015e3079149163201e42fa90612082162c03d8b0d23da08d4310860f1632452403c8f83068a41042fa858b00f62c3483091ed000a1f6434a87ef0f1a015c45582d515aa2b3a02bc60f0d1e17d47c1805700d217a415b8cd3074e211a03dc60f22920014310868f163201e43ec85f500d201ec270868f056e01a466985e912c901ee570825d137501e654381c7040501de0168a8880e300b4506406d940e178c16f406b89ae001a00dc129044e088c3ef8b388017002c00d4067801631a2032c00b1aa1018e0058f9880bf002c332405d91922ae454c8b0a80b7002c3574041808225fa01dc2e7007501666a58c2880af183c03340558016099c5c84053801633e2008c01110d9014630e8279000d013e02580071bca187413c801e805f163c017823f053e006403d907c807f00b44e5892d0bd218844e6403b8bba0c42018c00b0c3e1abc28789c28053239c534800e803b1e64574400b8cd6049c35586670d52007415b800a803b19ac33486670039007e00f8028804f477c0074003800624f200cc29f14e50016002802d00062662002c0030c562b2c00280030c562b2c34782b50002026401f400585b61a3c15a904d05c6266c00c892280070144001868f208237240d782b7064218c4600400390be1a3c65e805100aa447c01880031992167c03e8ccd0a25000e02c80530062013c6e0831d0342015402881ef0c3a0c1c182911f0cd2161469091bf1a06015c5dc8c4b0006001428986090495000e028805500a600c402784b51b820c1c17380090cd21a3c3158ab11aba1a442a387f50fda1b443a98003131a297c01d822d05aa2fac45f802709c10166028805503da187414e8053009e19a425e858500b2073c1b88665054644a41b3848680b3013c02a868f000a048416c8c4480af2cdc52f4055809e0b5a029c6bb1b8100c60188051805a2624027c3031b8100c66c58e3500623732025c5f90096001c5c2404b8c2a17e40288644807f00fc4f540098bf60834193883d073e002201dc04b0a2e00ea025c8f914b627b414c8a4e80870b8c4c840418b0a47b4586403f9a6e293201dca51151e27bc14c8a5c806b463c00c4017802e003a015c031056100a611d80730be1008626f8006803f022404580c5018e3a3a00dcbe704b5001600283690042006c016801f2222048c08181011e0e0e0200fc01f0042006c016800506d20d64284802b005200d401f83808057008400d802d1fde0e02014c02f000a0d9c1b481f6803f00141b48367005600a400f401b800a0d9c267803b0a123c5459787c30036040c7838988807700141b3836906b23a2c01d885e807b267c019c02d1331008626780211f010016576800500b2133c78e8e8b0402048c07f87fd006600f425c80b4807b2bb480b8e3f0d5a01742678041076a0eec1c185fb0b3a00f2020c05d15da405c71f86ad1c9603043a08585007b290c13a4033800a2bb43fe901715da0fd462580051c7e017403f8585046e290c2a04005a02e1ab4745805d099e123412d826104263b340388033000a0adc03840339f020ae2011c0330c26163c011403b8c2607dc0e680238472005200fc12322221ab40fb825e802b2c5c305400b96361aba004c2b7000f3ec400f8d7500de0084034800f007a00240488dd5037a392c0208845000e252405685db002a322c6448c1703fe38c2004c03d1662007c010800b001201a4002848d0076148427880230096010405f8c630422010c28e804f122e23b40ff8f2a809f177c6a440439216177c4844023807a2cc4004800b0076003c00f802100d2001465f80410046010a020c1bd012500ee01e8b3100420014246801f09aa002c034803b009e014c66f8c410922124c6708cdd0082318c8574053874603bc049404f809e242447580811231013e2ef890b11da020448e403b80d200ec025c04b0bb6177c489404b9222179448b403b807a2cc40078021001600240348005008600ec48888eb11b607941a484bf191633640a38b56807700ec47483ff122900f6010800f000a123400f84d50016002403485d5075217fc1d7839d0bfa010c011803d097e23a401d88ea807b175461f8c9919b6237424a855b01061ee2011c0230076244c21488d88047352448b401f807a17f40078005001600840348009003e00f42ea80430096008c01dc03b210e234c47687c10c8d008e025800500d200240058021003e00f42ea8043004612343ad891311b223a40ff8429097e463c658404b9222001403480090016) (ReplayFast.packedGroup 5 0x4400080070d3a00541068ce6800b008c6e680030002005c331827100d6001c34e801100c20b3c164833d0016006c00280188037000c0008011024e01a4003869d0fbe00745a0801b1679005e0018021000e000434d80171ad6018a013c0030042004c4e3800e804b004c82f800e8047000c008802100d6000409380690026001c34e800f097a04a45a880290032188c025843f0d5a20e46098645084e162401283490232219a00ac0110046004e0098011004d004e0018013005a00bc007802b00d2004400a81190052219c60983490bca27cc3234013802600aa017cd8b001e187c0188da5005e08ec2754031800600b60278dcc8057362c0018001001e373403482e3000e1a7425e8011024e218c149874f15260144030859510e6177c60f400180d2007c000800e804b0044471400184ee02ec0004023936a003a00fc72f000500760378b410036089460540198006449c009c0110026223a008c0110005005e0328b628017043c00540158042000a008c4dd000d002e271846880130f2c008400589e60042001c017002a000c00c9041000a00242fd8040800b000c309800b002a001400f8dcc803300542c29041001e000c0058a570c4a0d8c2ea8073000a01d40088019157e0b5446485ed008500667f58015800600b40028f6f001e002c347803d13120b8c02a8039139e272c01d89cc800700b451a800312ca005449e90410bf61d040fc8a6f004a2f7416b40158c822594001c00300d2253c49e85e91b89002e005802d002a28d2005c015005a1a3c3af862b0046002c00c88b7013600ac0ee801d09861b546dd402b802a00ca00cc0230476390c00a858b028e374c11d80af0c2613ac00c84f500b5002e011823b0b1602bc3258613002a1a2c0158b73001500ae011875f013600442c58015005a18ac017803721ae17546dd87f10a3600c2011c62b002a00b40348023116e014c015804d00ae2b6c55e8b0b15d633443f787a5008e00fc00884e90292273a023c7a50f1a13141e9802d0a2a165c00885191b8e2c7c4e7804702921d1202bc015005a00ac034804d0bd2008c029862b1b721fb4675805723a21fc45a4851500220f2c282405780d201342f48310809b0054016802300a622dc310862b162a2c1c0368ae7098a33b2015c02300a6005401688b70c561884347801d00b21fb4675802b009a2c540368d4c809b0054016862b004622dc029868f003a016401587ed19d601743f787a500d217a401f80110fe22b6c57d8dcb139d00fe3af80c280570054016862b0046014c3af80c30985008e00a862b0c42184c0118067005600fc0168c510c26019c03b851d14bd)) (q (ReplayFast.packedGroup 3 0xd400088ce800b000445940038566000600782e3000600143118001002200840358007097a04ea002c01319d2003a000c00f0002002400582e30c46004c43a4001800600040038005075a0e6c6ba80210022049c009869d001e00a4013800d009608343c081f31822303417180448017000c0038005073600041d68d750022049c009869d10720094006804b087e083402481f31822303444a80448013000c009800f0012012c67440098006001c00283ad001635d41a28011002612f400a8b51002e0fec1de87a70011005e009801111b90056001800f0002001c00283ad00221a7421f820d05c20b8c7fe400b8006) (ReplayFast.packedGroup 0 0x6007c6a2800500d2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28169 : (runProg 6 (evenMask 217) (s28169,get4 s28169 0) p28169).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1.H3 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h12 h28 h30 h64 h76 h78 h84 h88 h90 h91 h100 h117 h119 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
  have u53 := (R u117 Z2719 117)
  have u55 := (R u119 Z2825 119)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s28169 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3880,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z935,(R (R Z5099 u84 84) u91 91),Z935,Z935⟩,⟨Z1975,Z7068,Z1975,Z1975⟩,(R u119 (R u117 Z2746 117) 119)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4754 u12 12) u76 76) u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1189,(R Z5379 u90 90),Z1189,Z1189⟩,⟨Z2180,(R (R Z7512 u28 28) u88 88),Z2180,Z2180⟩,(R u57 Z3034 57)⟩,⟨⟨(R u65 Z418 65),(R (R Z4876 u12 12) u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1582,Z5821,Z1582,Z1582⟩,(R Z2345 u125 125),Z3420⟩,⟨⟨(R u7 Z716 7),(R Z4969 u78 78),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u100 Z1794 100),(R Z6837 u88 88),(R u100 Z1794 100),(R u100 Z1794 100)⟩,(R u57 Z2522 57),Z3677⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z4008 u12 12) u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z982,(R Z5185 u84 84),Z982,Z982⟩,⟨(R u71 Z2021 71),Z7113,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u119 (R u117 Z2852 117) 119)⟩,⟨⟨(R Z294 u78 78),(R (R (R Z4790 u12 12) u76 76) u90 90),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u121 Z1280 121),(R Z5411 u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2224,(R Z7591 u28 28),Z2224,Z2224⟩,(R Z3119 u128 128)⟩,⟨⟨Z465,(R (R (R Z4905 u78 78) u84 84) u90 90),Z465,Z465⟩,⟨(R (R (R Z1654 u88 88) u94 94) u128 128),Z6715,(R (R (R Z1654 u88 88) u94 94) u128 128),(R (R (R Z1654 u88 88) u94 94) u128 128)⟩,Z2409,Z3472⟩,⟨⟨Z758,(R Z4990 u78 78),Z758,Z758⟩,⟨(R u100 Z1856 100),Z6889,(R u100 Z1856 100),(R u100 Z1856 100)⟩,Z2602,Z3729⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4172 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1070,Z5270,Z1070,Z1070⟩,⟨(R u100 Z2069 100),Z7285,(R u100 Z2069 100),(R u100 Z2069 100)⟩,(R u119 Z2905 119)⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4810 u12 12) u76 76) u91 91),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1484,Z5515,Z1484,Z1484⟩,⟨Z2245,(R Z7715 u88 88),Z2245,Z2245⟩,Z3317⟩,⟨⟨(R (R Z543 u76 76) u91 91),(R Z4927 u78 78),(R (R Z543 u76 76) u91 91),(R (R Z543 u76 76) u91 91)⟩,⟨(R u65 Z1703 65),Z6746,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2441,Z3545⟩,⟨⟨(R u1 Z823 1),(R Z5031 u78 78),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1893,Z6932,Z1893,Z1893⟩,(R u119 Z2645 119),Z3776⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R (R Z4735 u12 12) u76 76) u78 78) u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1128 u88 88) u94 94),(R Z5334 u90 90),(R (R Z1128 u88 88) u94 94),(R (R Z1128 u88 88) u94 94)⟩,⟨(R u121 Z2123 121),Z7398,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u7 Z342 7),(R (R Z4858 u12 12) u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u62 (R u30 Z1518 30) 62),Z5758,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R Z2291 u76 76),Z7846,(R Z2291 u76 76),(R Z2291 u76 76)⟩,Z3359⟩,⟨⟨Z651,(R (R Z4946 u78 78) u90 90),Z651,Z651⟩,⟨(R u100 Z1749 100),Z6800,(R u100 Z1749 100),(R u100 Z1749 100)⟩,Z2482,Z3632⟩,⟨⟨Z875,(R Z5067 u84 84),Z875,Z875⟩,⟨Z1951,(R Z6983 u88 88),Z1951,Z1951⟩,Z2675,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3884,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z943,(R Z5143 u84 84),Z943,Z943⟩,⟨(R u7 Z1984 7),Z7082,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u119 (R u117 Z2761 117) 119)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z4765 u12 12) u76 76) u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1200,(R Z5384 u90 90),Z1200,Z1200⟩,⟨Z2187,Z7544,Z2187,Z2187⟩,(R u121 Z3056 121)⟩,⟨⟨(R u65 Z427 65),(R (R Z4884 u12 12) u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1594,Z5841,Z1594,Z1594⟩,(R u126 Z2380 126),Z3427⟩,⟨⟨(R u7 Z723 7),(R Z4973 u78 78),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1817,Z6854,Z1817,Z1817⟩,(R u121 Z2542 121),Z3692⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4044 u12 12) u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z992 u28 28),(R Z5194 u90 90),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z2044,Z7147,Z2044,Z2044⟩,(R u119 Z2856 119)⟩,⟨⟨(R Z298 u78 78),(R (R (R Z4794 u12 12) u76 76) u90 90),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1358,(R Z5455 u91 91),Z1358,Z1358⟩,⟨Z2232,(R Z7595 u28 28),Z2232,Z2232⟩,(R u126 Z3204 126)⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z4912 u78 78) u84 84),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1659,(R Z6720 u88 88),Z1659,Z1659⟩,Z2423,Z3498⟩,⟨⟨Z782,(R Z5007 u78 78),Z782,Z782⟩,⟨(R u100 Z1860 100),Z6893,(R u100 Z1860 100),(R u100 Z1860 100)⟩,Z2610,Z3750⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4260 u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1079,Z5302,Z1079,Z1079⟩,⟨(R u100 Z2074 100),Z7295,(R u100 Z2074 100),(R u100 Z2074 100)⟩,(R u57 Z2940 57)⟩,⟨⟨(R u71 Z330 71),(R (R Z4819 u12 12) u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1495 u94 94) u125 125),Z5536,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R (R Z2266 u12 12) u36 36),(R Z7742 u28 28),(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,Z3322⟩,⟨⟨Z609,(R Z4931 u78 78),Z609,Z609⟩,⟨Z1729,Z6764,Z1729,Z1729⟩,Z2450,Z3550⟩,⟨⟨(R u65 Z843 65),(R Z5041 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u117 Z1903 117),Z6938,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u119 Z2651 119),Z3784⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z4741 u12 12) u76 76) u78 78),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1137 7),(R Z5342 u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2131,(R Z7412 u88 88),Z2131,Z2131⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u71 Z362 71),(R (R Z4862 u12 12) u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1554,Z5777,Z1554,Z1554⟩,(R (R Z2318 u46 46) u61 61),Z3376⟩,⟨⟨Z657,(R (R Z4951 u78 78) u90 90),Z657,Z657⟩,⟨(R u100 Z1753 100),(R Z6808 u28 28),(R u100 Z1753 100),(R u100 Z1753 100)⟩,Z2489,Z3641⟩,⟨⟨Z885,(R (R (R Z5073 u84 84) u90 90) u91 91),Z885,Z885⟩,⟨Z1955,(R Z6996 u28 28),Z1955,Z1955⟩,Z2684,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z3976 u12 12) u76 76) u78 78),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z968 u84 84) u91 91),(R Z5169 u84 84),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨(R u7 Z1995 7),Z7090,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u126 (R u117 Z2806 117) 126)⟩,⟨⟨Z268,(R (R Z4778 u12 12) u76 76),Z268,Z268⟩,⟨Z1235,(R Z5396 u90 90),Z1235,Z1235⟩,⟨Z2196,(R Z7579 u88 88),Z2196,Z2196⟩,(R (R Z3092 u58 58) u64 64)⟩,⟨⟨Z436,(R (R Z4889 u12 12) u76 76),Z436,Z436⟩,⟨(R Z1602 u91 91),Z5855,(R Z1602 u91 91),(R Z1602 u91 91)⟩,(R u126 Z2391 126),Z3443⟩,⟨⟨(R u71 Z739 71),(R Z4978 u78 78),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u100 Z1848 100),Z6869,(R u100 Z1848 100),(R u100 Z1848 100)⟩,Z2560,Z3712⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4060 u78 78) u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1044,(R Z5200 u90 90),Z1044,Z1044⟩,⟨(R Z2053 u36 36),Z7202,(R Z2053 u36 36),(R Z2053 u36 36)⟩,(R u119 (R u117 Z2865 117) 119)⟩,⟨⟨(R u7 Z309 7),(R (R (R Z4799 u12 12) u76 76) u91 91),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1366 u28 28),(R Z5476 u91 91),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2236,Z7623,Z2236,Z2236⟩,Z3211⟩,⟨⟨(R Z514 u12 12),(R (R Z4918 u78 78) u84 84),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u1 Z1675 1),Z6726,(R u1 Z1675 1),(R u1 Z1675 1)⟩,Z2428,Z3505⟩,⟨⟨(R (R Z805 u76 76) u78 78),(R Z5013 u78 78),(R (R Z805 u76 76) u78 78),(R (R Z805 u76 76) u78 78)⟩,⟨(R u100 Z1864 100),Z6897,(R u100 Z1864 100),(R u100 Z1864 100)⟩,Z2616,Z3756⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4348 u91 91),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u30 Z1090 30),(R (R Z5319 u90 90) u91 91),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R u57 Z2086 57),Z7312,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨Z334,(R (R Z4837 u12 12) u76 76),Z334,Z334⟩,⟨(R Z1499 u125 125),Z5552,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2271,(R Z7763 u28 28),Z2271,Z2271⟩,Z3335⟩,⟨⟨Z623,(R (R (R Z4937 u78 78) u90 90) u91 91),Z623,Z623⟩,⟨(R Z1734 u36 36),Z6780,(R Z1734 u36 36),(R Z1734 u36 36)⟩,Z2454,Z3569⟩,⟨⟨(R u65 Z851 65),(R Z5048 u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1919,Z6953,Z1919,Z1919⟩,(R u119 Z2658 119),Z3795⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R (R Z4745 u12 12) u76 76) u78 78),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u71 Z1167 71),(R Z5347 u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2157 u46 46) u58 58),Z7418,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u71 Z369 71),(R (R Z4867 u12 12) u76 76),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1560,Z5796,Z1560,Z1560⟩,Z2325,Z3385⟩,⟨⟨(R u30 Z664 30),(R (R Z4956 u78 78) u91 91),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨Z1758,Z6815,Z1758,Z1758⟩,(R Z2503 u128 128),Z3647⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5082 u84 84) u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1962,Z7023,Z1962,Z1962⟩,(R Z2692 u36 36),Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z3987 u12 12) u76 76) u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z974,(R Z5180 u84 84),Z974,Z974⟩,⟨(R u119 (R u71 Z2013 71) 119),(R Z7096 u88 88),(R u119 (R u71 Z2013 71) 119),(R u119 (R u71 Z2013 71) 119)⟩,(R u126 Z2813 126)⟩,⟨⟨Z285,(R (R (R Z4785 u12 12) u76 76) u90 90),Z285,Z285⟩,⟨(R u57 Z1248 57),(R Z5405 u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2212,(R Z7586 u88 88),Z2212,Z2212⟩,Z3106⟩,⟨⟨Z459,(R (R Z4897 u12 12) u76 76),Z459,Z459⟩,⟨Z1614,Z6030,Z1614,Z1614⟩,Z2403,Z3449⟩,⟨⟨(R u71 Z746 71),(R Z4985 u78 78),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u100 Z1852 100),Z6885,(R u100 Z1852 100),(R u100 Z1852 100)⟩,(R Z2584 u58 58),Z3722⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4112 u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u117 Z1056 117),(R Z5205 u90 90),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u100 Z2061 100),(R Z7241 u88 88),(R u100 Z2061 100),(R u100 Z2061 100)⟩,Z2897⟩,⟨⟨(R u7 Z317 7),(R (R (R Z4804 u12 12) u76 76) u91 91),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u91 91),(R Z5488 u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91)⟩,⟨Z2240,Z7630,Z2240,Z2240⟩,(R u119 Z3254 119)⟩,⟨⟨Z519,(R (R Z4922 u78 78) u91 91),Z519,Z519⟩,⟨(R u65 Z1695 65),Z6734,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2433,Z3517⟩,⟨⟨(R (R Z810 u76 76) u78 78),(R Z5021 u78 78),(R (R Z810 u76 76) u78 78),(R (R Z810 u76 76) u78 78)⟩,⟨(R u100 Z1869 100),Z6918,(R u100 Z1869 100),(R u100 Z1869 100)⟩,Z2637,Z3761⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4704,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1123 u88 88) u94 94),(R Z5330 u90 90),(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨(R u121 Z2115 121),Z7324,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u7 Z338 7),(R (R Z4853 u12 12) u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u62 (R u30 Z1510 30) 62),Z5574,(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R u100 Z2279 100),Z7813,(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3352⟩,⟨⟨Z644,(R (R Z4942 u78 78) u90 90),Z644,Z644⟩,⟨(R u100 Z1740 100),(R Z6795 u88 88),(R u100 Z1740 100),(R u100 Z1740 100)⟩,Z2472,Z3579⟩,⟨⟨Z859,(R (R Z5058 u84 84) u91 91),Z859,Z859⟩,⟨Z1931,(R Z6961 u28 28),Z1931,Z1931⟩,Z2668,Z3826⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),(R (R (R Z4750 u12 12) u76 76) u78 78),(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨(R u119 (R u71 Z1174 71) 119),(R Z5368 u90 90),(R u119 (R u71 Z1174 71) 119),(R u119 (R u71 Z1174 71) 119)⟩,⟨Z2166,(R Z7491 u28 28),Z2166,Z2166⟩,(R u57 Z3030 57)⟩,⟨⟨(R u1 Z392 1),(R (R Z4871 u12 12) u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1574,Z5805,Z1574,Z1574⟩,Z2334,Z3412⟩,⟨⟨(R u7 Z707 7),(R (R Z4961 u78 78) u91 91),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1788 u36 36),(R Z6830 u88 88),(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u57 Z2509 57),Z3663⟩,⟨⟨(R Z915 u90 90),(R (R Z5087 u84 84) u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1971,Z7054,Z1971,Z1971⟩,Z2703,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3881,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z938,(R Z5109 u84 84),Z938,Z938⟩,⟨Z1976,Z7069,Z1976,Z1976⟩,(R u119 (R u117 Z2748 117) 119)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4755 u12 12) u76 76) u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1191,(R Z5381 u90 90),Z1191,Z1191⟩,⟨Z2183,(R Z7515 u88 88),Z2183,Z2183⟩,(R u121 Z3045 121)⟩,⟨⟨(R u65 Z421 65),(R (R Z4877 u12 12) u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1583,Z5827,Z1583,Z1583⟩,(R Z2346 u125 125),Z3422⟩,⟨⟨(R u7 Z719 7),(R Z4970 u78 78),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u100 Z1796 100),(R Z6841 u28 28),(R u100 Z1796 100),(R u100 Z1796 100)⟩,(R u121 Z2535 121),Z3689⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z4012 u12 12) u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z983,(R Z5190 u84 84),Z983,Z983⟩,⟨(R u119 (R u71 Z2022 71) 119),(R Z7126 u88 88),(R u119 (R u71 Z2022 71) 119),(R u119 (R u71 Z2022 71) 119)⟩,(R u119 (R u117 Z2853 117) 119)⟩,⟨⟨(R Z295 u78 78),(R (R (R Z4791 u12 12) u76 76) u90 90),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R (R Z1282 u90 90) u91 91),(R Z5415 u90 90),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2226,(R Z7592 u28 28),Z2226,Z2226⟩,(R Z3120 u128 128)⟩,⟨⟨(R (R (R Z487 u76 76) u78 78) u90 90),(R (R Z4908 u78 78) u84 84),(R (R (R Z487 u76 76) u78 78) u90 90),(R (R (R Z487 u76 76) u78 78) u90 90)⟩,⟨(R (R Z1655 u94 94) u128 128),Z6716,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,Z2411,Z3475⟩,⟨⟨Z774,(R Z5002 u78 78),Z774,Z774⟩,⟨(R u100 Z1857 100),(R Z6890 u88 88),(R u100 Z1857 100),(R u100 Z1857 100)⟩,Z2605,Z3732⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4184 u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1076,Z5278,Z1076,Z1076⟩,⟨Z2070,Z7290,Z2070,Z2070⟩,(R u119 Z2910 119)⟩,⟨⟨(R u71 Z324 71),(R (R (R Z4812 u12 12) u76 76) u91 91),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1485,Z5533,Z1485,Z1485⟩,⟨Z2248,(R Z7716 u88 88),Z2248,Z2248⟩,Z3318⟩,⟨⟨(R (R Z544 u76 76) u91 91),(R Z4928 u78 78),(R (R Z544 u76 76) u91 91),(R (R Z544 u76 76) u91 91)⟩,⟨(R u65 Z1704 65),Z6750,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2443,Z3546⟩,⟨⟨(R u1 Z825 1),(R Z5036 u78 78),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1894 u53 53),Z6933,(R Z1894 u53 53),(R Z1894 u53 53)⟩,(R u119 Z2646 119),Z3778⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R (R Z4736 u12 12) u76 76) u78 78) u91 91),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1129,(R Z5335 u90 90),Z1129,Z1129⟩,⟨(R u121 Z2125 121),(R Z7400 u88 88),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u7 Z343 7),(R (R Z4859 u12 12) u76 76),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u62 (R u30 Z1519 30) 62),Z5768,(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,Z2295,Z3372⟩,⟨⟨Z653,(R (R Z4947 u78 78) u90 90),Z653,Z653⟩,⟨(R u100 Z1750 100),Z6802,(R u100 Z1750 100),(R u100 Z1750 100)⟩,Z2484,Z3633⟩,⟨⟨Z877,(R Z5068 u84 84),Z877,Z877⟩,⟨Z1952,(R Z6990 u88 88),Z1952,Z1952⟩,Z2677,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3885,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z964 u84 84) u91 91),(R Z5145 u84 84),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R u7 Z1986 7),(R Z7084 u88 88),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R (R u117 Z2770 117) u125 125)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z4768 u12 12) u76 76) u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1203,(R Z5389 u90 90),Z1203,Z1203⟩,⟨Z2188,Z7562,Z2188,Z2188⟩,(R u121 Z3058 121)⟩,⟨⟨(R u65 Z428 65),(R (R Z4886 u12 12) u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1595,Z5842,Z1595,Z1595⟩,(R u126 Z2382 126),Z3428⟩,⟨⟨(R u7 Z725 7),(R Z4974 u78 78),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u100 Z1845 100),Z6857,(R u100 Z1845 100),(R u100 Z1845 100)⟩,(R u121 (R u117 Z2544 117) 121),Z3696⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4056 u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z994 u28 28),(R Z5195 u90 90),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨Z2045,Z7155,Z2045,Z2045⟩,(R u119 (R u117 Z2862 117) 119)⟩,⟨⟨(R u7 Z304 7),(R (R (R Z4796 u12 12) u76 76) u90 90),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1362 u28 28),(R Z5458 u91 91),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2233,Z7603,Z2233,Z2233⟩,(R u126 Z3205 126)⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R (R Z4914 u78 78) u84 84),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨(R u1 Z1663 1),Z6722,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2425,Z3500⟩,⟨⟨(R Z783 u12 12),(R Z5009 u78 78),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u100 Z1861 100),Z6894,(R u100 Z1861 100),(R u100 Z1861 100)⟩,Z2611,Z3752⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4292 u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1082,(R (R Z5313 u90 90) u91 91),Z1082,Z1082⟩,⟨(R u100 Z2075 100),Z7298,(R u100 Z2075 100),(R u100 Z2075 100)⟩,(R u57 Z2941 57)⟩,⟨⟨(R u71 Z331 71),(R (R Z4821 u12 12) u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1496 u94 94) u125 125),Z5542,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R (R Z2268 u12 12) u36 36),(R Z7743 u28 28),(R (R Z2268 u12 12) u36 36),(R (R Z2268 u12 12) u36 36)⟩,Z3323⟩,⟨⟨Z615,(R Z4932 u78 78),Z615,Z615⟩,⟨Z1731,Z6765,Z1731,Z1731⟩,Z2451,Z3551⟩,⟨⟨(R u65 Z845 65),(R Z5042 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u117 Z1905 117),Z6940,(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u119 Z2652 119),Z3786⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z4742 u12 12) u76 76) u78 78),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1141 7),(R Z5344 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2136,(R Z7413 u28 28),Z2136,Z2136⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u71 Z364 71),(R (R Z4863 u12 12) u76 76),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1555,Z5778,Z1555,Z1555⟩,(R (R Z2319 u46 46) u61 61),Z3380⟩,⟨⟨(R u30 Z658 30),(R (R Z4952 u78 78) u91 91),(R u30 Z658 30),(R u30 Z658 30)⟩,⟨(R u100 Z1754 100),Z6809,(R u100 Z1754 100),(R u100 Z1754 100)⟩,Z2495,Z3642⟩,⟨⟨Z888,(R (R Z5075 u84 84) u90 90),Z888,Z888⟩,⟨Z1957,(R Z6997 u28 28),Z1957,Z1957⟩,(R Z2689 u36 36),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z3978 u12 12) u76 76) u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z969 u91 91),(R Z5172 u84 84),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u71 Z2007 71),Z7091,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u126 (R u117 Z2807 117) 126)⟩,⟨⟨Z269,(R (R Z4779 u12 12) u76 76),Z269,Z269⟩,⟨(R u57 Z1239 57),(R Z5397 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2198,(R Z7581 u88 88),Z2198,Z2198⟩,(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨⟨Z440,(R (R Z4891 u12 12) u76 76),Z440,Z440⟩,⟨(R Z1604 u91 91),Z5860,(R Z1604 u91 91),(R Z1604 u91 91)⟩,(R Z2396 u78 78),Z3445⟩,⟨⟨(R u71 Z740 71),(R Z4981 u78 78),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u100 Z1849 100),Z6874,(R u100 Z1849 100),(R u100 Z1849 100)⟩,Z2576,Z3713⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4068 u78 78),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1046 u53 53),(R Z5201 u90 90),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R Z2055 u36 36),(R Z7204 u88 88),(R Z2055 u36 36),(R Z2055 u36 36)⟩,(R u119 (R u117 Z2866 117) 119)⟩,⟨⟨(R u7 Z314 7),(R (R (R Z4800 u12 12) u76 76) u91 91),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R Z5480 u91 91),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91)⟩,⟨Z2237,Z7625,Z2237,Z2237⟩,(R (R (R Z3232 u55 55) u61 61) u64 64)⟩,⟨⟨(R Z515 u12 12),(R (R Z4919 u78 78) u84 84),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u65 Z1689 65),Z6729,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2429,Z3506⟩,⟨⟨(R (R Z806 u76 76) u78 78),(R Z5016 u78 78),(R (R Z806 u76 76) u78 78),(R (R Z806 u76 76) u78 78)⟩,⟨(R u100 Z1865 100),Z6898,(R u100 Z1865 100),(R u100 Z1865 100)⟩,Z2623,Z3757⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4656,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1108,(R (R Z5321 u90 90) u91 91),Z1108,Z1108⟩,⟨(R u57 Z2089 57),Z7314,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u121 Z2949 121)⟩,⟨⟨(R u7 Z335 7),(R (R Z4849 u12 12) u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u62 (R u30 Z1504 30) 62),Z5553,(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨(R u100 Z2273 100),(R Z7764 u28 28),(R u100 Z2273 100),(R u100 Z2273 100)⟩,Z3339⟩,⟨⟨Z625,(R (R Z4938 u78 78) u90 90),Z625,Z625⟩,⟨(R Z1735 u36 36),(R Z6782 u88 88),(R Z1735 u36 36),(R Z1735 u36 36)⟩,Z2459,Z3572⟩,⟨⟨(R u65 Z853 65),(R Z5049 u78 78),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1924,Z6954,Z1924,Z1924⟩,Z2663,Z3799⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R (R (R Z4746 u12 12) u76 76) u78 78),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R u71 Z1169 71),(R Z5349 u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2159 u46 46) u58 58),Z7421,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,(R u57 Z3021 57)⟩,⟨⟨(R Z386 u88 88),(R (R Z4868 u12 12) u76 76),(R Z386 u88 88),(R Z386 u88 88)⟩,⟨Z1566,Z5799,Z1566,Z1566⟩,Z2328,Z3386⟩,⟨⟨(R u30 Z666 30),(R (R Z4957 u78 78) u91 91),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨Z1763,Z6816,Z1763,Z1763⟩,(R Z2505 u128 128),Z3649⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5083 u84 84) u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1963,Z7031,Z1963,Z1963⟩,Z2694,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z3988 u12 12) u76 76) u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z976,(R Z5181 u84 84),Z976,Z976⟩,⟨(R u71 Z2016 71),(R Z7097 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u126 Z2815 126)⟩,⟨⟨Z286,(R (R (R Z4786 u12 12) u76 76) u90 90),Z286,Z286⟩,⟨(R u57 Z1250 57),(R Z5406 u90 90),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2220,(R Z7588 u28 28),Z2220,Z2220⟩,Z3107⟩,⟨⟨(R Z461 u12 12),(R (R Z4901 u12 12) u76 76),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u30 Z1620 30),(R Z6130 u28 28),(R u30 Z1620 30),(R u30 Z1620 30)⟩,Z2404,Z3469⟩,⟨⟨(R u71 Z748 71),(R Z4986 u78 78),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u100 Z1853 100),Z6886,(R u100 Z1853 100),(R u100 Z1853 100)⟩,(R (R Z2586 u54 54) u58 58),Z3725⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4128 u84 84) u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u117 Z1058 117),(R Z5207 u90 90),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u100 Z2062 100),(R Z7245 u88 88),(R u100 Z2062 100),(R u100 Z2062 100)⟩,(R (R (R Z2899 u54 54) u55 55) u64 64)⟩,⟨⟨(R u71 Z318 71),(R (R (R Z4806 u12 12) u76 76) u91 91),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1447,(R Z5496 u91 91),Z1447,Z1447⟩,⟨Z2241,Z7658,Z2241,Z2241⟩,(R u119 Z3255 119)⟩,⟨⟨Z532,(R Z4923 u78 78),Z532,Z532⟩,⟨(R u65 Z1698 65),Z6735,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2435,Z3519⟩,⟨⟨Z811,(R Z5022 u78 78),Z811,Z811⟩,⟨(R u100 Z1870 100),Z6919,(R u100 Z1870 100),(R u100 Z1870 100)⟩,(R u119 Z2640 119),Z3762⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4724,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1124 u88 88) u94 94),(R Z5331 u90 90),(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,⟨(R u121 Z2117 121),Z7328,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u7 Z339 7),(R (R Z4854 u12 12) u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u62 (R u30 Z1513 30) 62),Z5576,(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨Z2280,Z7823,Z2280,Z2280⟩,Z3353⟩,⟨⟨(R Z646 u78 78),(R (R Z4943 u78 78) u90 90),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u100 Z1741 100),(R Z6796 u28 28),(R u100 Z1741 100),(R u100 Z1741 100)⟩,(R (R Z2475 u46 46) u64 64),Z3610⟩,⟨⟨Z864,(R Z5059 u84 84),Z864,Z864⟩,⟨Z1937,Z6962,Z1937,Z1937⟩,Z2670,Z3827⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R (R Z4751 u12 12) u76 76) u84 84),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u119 (R u71 Z1175 71) 119),(R Z5373 u90 90),(R u119 (R u71 Z1175 71) 119),(R u119 (R u71 Z1175 71) 119)⟩,⟨Z2171,Z7494,Z2171,Z2171⟩,(R u57 Z3031 57)⟩,⟨⟨(R u1 Z398 1),(R (R Z4873 u12 12) u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1578,Z5806,Z1578,Z1578⟩,Z2336,Z3413⟩,⟨⟨(R u7 Z710 7),(R (R Z4963 u78 78) u91 91),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1789 u36 36),(R Z6832 u88 88),(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R u57 Z2515 57),Z3665⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z5088 u84 84) u91 91),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1972,Z7055,Z1972,Z1972⟩,(R u100 Z2704 100),Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3882,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z940,(R Z5110 u84 84),Z940,Z940⟩,⟨Z1977,Z7070,Z1977,Z1977⟩,(R u119 (R u117 Z2757 117) 119)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z4761 u12 12) u76 76) u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1193,(R Z5382 u90 90),Z1193,Z1193⟩,⟨Z2185,(R Z7518 u88 88),Z2185,Z2185⟩,(R u121 Z3046 121)⟩,⟨⟨(R u65 Z422 65),(R (R Z4882 u12 12) u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1588,Z5837,Z1588,Z1588⟩,(R Z2347 u125 125),Z3424⟩,⟨⟨(R u7 Z720 7),(R Z4971 u78 78),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u100 Z1797 100),(R Z6846 u28 28),(R u100 Z1797 100),(R u100 Z1797 100)⟩,(R u121 (R u117 Z2538 117) 121),Z3690⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4021 u12 12) u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z986,(R Z5191 u84 84),Z986,Z986⟩,⟨(R u119 (R u71 Z2023 71) 119),(R Z7133 u28 28),(R u119 (R u71 Z2023 71) 119),(R u119 (R u71 Z2023 71) 119)⟩,(R u119 (R u117 Z2854 117) 119)⟩,⟨⟨Z296,(R (R (R Z4792 u12 12) u76 76) u90 90),Z296,Z296⟩,⟨(R u30 Z1305 30),(R Z5416 u90 90),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2228,(R Z7593 u28 28),Z2228,Z2228⟩,Z3121⟩,⟨⟨(R (R Z488 u76 76) u78 78),(R (R Z4910 u78 78) u84 84),(R (R Z488 u76 76) u78 78),(R (R Z488 u76 76) u78 78)⟩,⟨(R (R (R Z1656 u88 88) u94 94) u128 128),Z6717,(R (R (R Z1656 u88 88) u94 94) u128 128),(R (R (R Z1656 u88 88) u94 94) u128 128)⟩,Z2413,Z3489⟩,⟨⟨(R Z779 u12 12),(R Z5005 u78 78),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u100 Z1858 100),(R Z6891 u28 28),(R u100 Z1858 100),(R u100 Z1858 100)⟩,Z2607,Z3735⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4212,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1077,Z5292,Z1077,Z1077⟩,⟨Z2072,Z7293,Z2072,Z2072⟩,(R (R Z2930 u88 88) u128 128)⟩,⟨⟨(R u71 Z325 71),(R (R Z4813 u12 12) u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1487,Z5534,Z1487,Z1487⟩,⟨Z2254,(R Z7727 u88 88),Z2254,Z2254⟩,Z3319⟩,⟨⟨(R Z545 u91 91),(R Z4929 u78 78),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1712,Z6751,Z1712,Z1712⟩,Z2448,Z3547⟩,⟨⟨(R u1 Z827 1),(R Z5037 u78 78),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1897 u53 53),Z6934,(R Z1897 u53 53),(R Z1897 u53 53)⟩,Z2647,Z3780⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4737 u12 12) u76 76) u78 78),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1132 7),(R Z5337 u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2126 121),Z7403,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨(R u7 Z344 7),(R (R Z4860 u12 12) u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u62 (R u30 Z1520 30) 62),Z5771,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,Z2310,Z3373⟩,⟨⟨Z654,(R (R Z4949 u78 78) u90 90),Z654,Z654⟩,⟨(R u100 Z1751 100),Z6804,(R u100 Z1751 100),(R u100 Z1751 100)⟩,Z2485,Z3635⟩,⟨⟨Z879,(R Z5070 u84 84),Z879,Z879⟩,⟨Z1953,(R Z6993 u28 28),Z1953,Z1953⟩,Z2679,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z3903 u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z966 u84 84),(R Z5154 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1990 7),Z7088,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u126 (R u117 Z2800 117) 126)⟩,⟨⟨Z247,(R (R Z4773 u12 12) u76 76),Z247,Z247⟩,⟨Z1205,(R Z5390 u90 90),Z1205,Z1205⟩,⟨Z2189,(R Z7568 u28 28),Z2189,Z2189⟩,(R Z3069 u91 91)⟩,⟨⟨(R u65 Z430 65),(R (R Z4887 u12 12) u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1600 u91 91),Z5852,(R Z1600 u91 91),(R Z1600 u91 91)⟩,(R u126 Z2386 126),Z3430⟩,⟨⟨(R u71 Z733 71),(R Z4976 u78 78),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u100 Z1846 100),Z6858,(R u100 Z1846 100),(R u100 Z1846 100)⟩,(R u121 (R u117 Z2550 117) 121),Z3708⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4057 u78 78) u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1023,(R Z5198 u90 90),Z1023,Z1023⟩,⟨Z2050,Z7158,Z2050,Z2050⟩,(R u119 (R u117 Z2863 117) 119)⟩,⟨⟨(R u7 Z305 7),(R (R (R Z4797 u12 12) u76 76) u90 90),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1363 u28 28),(R Z5472 u91 91),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2234,Z7608,Z2234,Z2234⟩,(R u126 Z3207 126)⟩,⟨⟨(R (R (R Z492 u76 76) u78 78) u90 90),(R (R Z4915 u78 78) u84 84),(R (R (R Z492 u76 76) u78 78) u90 90),(R (R (R Z492 u76 76) u78 78) u90 90)⟩,⟨(R u1 Z1666 1),Z6723,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2426,Z3501⟩,⟨⟨Z794,(R Z5011 u78 78),Z794,Z794⟩,⟨(R u100 Z1862 100),Z6895,(R u100 Z1862 100),(R u100 Z1862 100)⟩,Z2612,Z3753⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4296 u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u30 Z1087 30),(R (R Z5314 u90 90) u91 91),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z2076,Z7307,Z2076,Z2076⟩,(R u57 Z2945 57)⟩,⟨⟨(R u71 Z332 71),(R (R Z4825 u12 12) u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1497 u94 94) u125 125),Z5544,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2269,(R Z7750 u28 28),Z2269,Z2269⟩,Z3326⟩,⟨⟨Z620,(R Z4934 u78 78),Z620,Z620⟩,⟨Z1732,Z6771,Z1732,Z1732⟩,Z2452,Z3564⟩,⟨⟨(R u65 Z847 65),(R Z5044 u78 78),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u117 Z1911 117),Z6941,(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u119 Z2656 119),Z3787⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z4743 u12 12) u76 76) u78 78),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1143 7),(R Z5345 u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2145,Z7415,Z2145,Z2145⟩,Z3018⟩,⟨⟨(R u71 Z365 71),(R (R Z4865 u12 12) u76 76),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1557,Z5790,Z1557,Z1557⟩,(R (R Z2320 u46 46) u61 61),Z3382⟩,⟨⟨(R u30 Z660 30),(R (R Z4953 u78 78) u91 91),(R u30 Z660 30),(R u30 Z660 30)⟩,⟨Z1755,Z6811,Z1755,Z1755⟩,Z2498,Z3644⟩,⟨⟨Z897,(R (R Z5079 u84 84) u90 90),Z897,Z897⟩,⟨Z1959,Z7002,Z1959,Z1959⟩,(R Z2690 u36 36),Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z3985 u12 12) u76 76) u90 90),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z971,(R Z5175 u84 84),Z971,Z971⟩,⟨(R u71 Z2010 71),Z7092,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u126 Z2809 126)⟩,⟨⟨Z270,(R (R Z4783 u12 12) u76 76),Z270,Z270⟩,⟨(R u57 Z1242 57),(R Z5398 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2207,(R Z7584 u88 88),Z2207,Z2207⟩,(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨Z447,(R (R Z4893 u12 12) u76 76),Z447,Z447⟩,⟨(R Z1605 u91 91),Z5861,(R Z1605 u91 91),(R Z1605 u91 91)⟩,Z2401,Z3446⟩,⟨⟨(R u71 Z742 71),(R Z4983 u78 78),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u100 Z1850 100),Z6878,(R u100 Z1850 100),(R u100 Z1850 100)⟩,(R (R Z2581 u54 54) u58 58),Z3716⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4079 u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1049 u53 53),(R Z5202 u90 90),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R Z2056 u36 36),(R Z7216 u88 88),(R Z2056 u36 36),(R Z2056 u36 36)⟩,(R u119 Z2876 119)⟩,⟨⟨(R u7 Z315 7),(R (R (R Z4802 u12 12) u76 76) u91 91),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R Z5482 u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨Z2238,Z7627,Z2238,Z2238⟩,(R (R (R Z3233 u55 55) u61 61) u64 64)⟩,⟨⟨(R Z517 u12 12),(R (R Z4920 u78 78) u84 84),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u65 Z1692 65),Z6732,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2430,Z3509⟩,⟨⟨(R (R Z807 u76 76) u78 78),(R Z5018 u78 78),(R (R Z807 u76 76) u78 78),(R (R Z807 u76 76) u78 78)⟩,⟨(R u100 Z1866 100),Z6899,(R u100 Z1866 100),(R u100 Z1866 100)⟩,(R Z2634 u55 55),Z3759⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4667,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1109,(R (R Z5326 u90 90) u91 91),Z1109,Z1109⟩,⟨(R u57 Z2095 57),Z7315,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 Z2951 121)⟩,⟨⟨(R u7 Z336 7),(R (R Z4850 u12 12) u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u62 (R u30 Z1507 30) 62),Z5556,(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨Z2274,Z7808,Z2274,Z2274⟩,Z3341⟩,⟨⟨Z638,(R (R Z4939 u78 78) u90 90),Z638,Z638⟩,⟨(R Z1736 u36 36),Z6791,(R Z1736 u36 36),(R Z1736 u36 36)⟩,Z2461,Z3575⟩,⟨⟨(R u65 Z854 65),(R Z5050 u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1925,Z6957,Z1925,Z1925⟩,Z2666,Z3800⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R (R Z4748 u12 12) u76 76) u78 78),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u119 (R u71 Z1171 71) 119),(R Z5350 u90 90),(R u119 (R u71 Z1171 71) 119),(R u119 (R u71 Z1171 71) 119)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z7442 u88 88),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,(R u57 Z3022 57)⟩,⟨⟨Z387,(R (R Z4869 u12 12) u76 76),Z387,Z387⟩,⟨Z1571,Z5800,Z1571,Z1571⟩,Z2330,Z3388⟩,⟨⟨(R u30 Z669 30),(R (R Z4959 u78 78) u91 91),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨Z1765,Z6820,Z1765,Z1765⟩,(R Z2506 u128 128),Z3651⟩,⟨⟨(R Z913 u84 84),(R (R Z5085 u84 84) u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1965,Z7039,Z1965,Z1965⟩,(R u100 Z2695 100),Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3997 u12 12) u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z977,(R Z5182 u84 84),Z977,Z977⟩,⟨(R u71 Z2018 71),Z7104,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u126 Z2816 126)⟩,⟨⟨Z289,(R (R (R Z4788 u12 12) u76 76) u90 90),Z289,Z289⟩,⟨(R u57 Z1251 57),(R Z5407 u90 90),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2221,(R Z7589 u28 28),Z2221,Z2221⟩,Z3117⟩,⟨⟨(R Z462 u12 12),(R (R Z4902 u12 12) u76 76),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1638,(R Z6410 u28 28),Z1638,Z1638⟩,Z2407,Z3470⟩,⟨⟨(R u71 Z749 71),(R Z4988 u78 78),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u100 Z1854 100),Z6887,(R u100 Z1854 100),(R u100 Z1854 100)⟩,Z2590,Z3726⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4131 u84 84) u91 91),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u117 Z1064 117),(R Z5216 u91 91),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u100 Z2067 100),(R Z7253 u28 28),(R u100 Z2067 100),(R u100 Z2067 100)⟩,(R (R (R Z2900 u54 54) u55 55) u64 64)⟩,⟨⟨(R u71 Z320 71),(R (R (R Z4807 u12 12) u76 76) u91 91),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u30 Z1455 30),(R Z5498 u91 91),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨Z2242,(R (R Z7695 u28 28) u88 88),Z2242,Z2242⟩,(R u119 Z3257 119)⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R Z4924 u78 78),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨(R u65 Z1700 65),(R Z6737 u88 88),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2439,Z3521⟩,⟨⟨(R u1 Z814 1),(R Z5024 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1871,Z6920,Z1871,Z1871⟩,Z2642,Z3763⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R (R Z4733 u12 12) u76 76) u78 78) u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1126 u88 88) u94 94),(R Z5332 u90 90),(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨(R u121 Z2119 121),Z7330,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u7 Z340 7),(R (R Z4856 u12 12) u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u62 (R u30 Z1515 30) 62),Z5742,(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R u100 Z2282 100),Z7825,(R u100 Z2282 100),(R u100 Z2282 100)⟩,Z3355⟩,⟨⟨(R Z647 u78 78),(R (R Z4944 u78 78) u90 90),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1743,Z6798,Z1743,Z1743⟩,(R (R Z2477 u46 46) u64 64),Z3611⟩,⟨⟨Z871,(R Z5062 u84 84),Z871,Z871⟩,⟨(R (R Z1949 u46 46) u54 54),Z6969,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,Z2671,Z3828⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R (R Z4752 u12 12) u76 76) u84 84) u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1183,(R Z5375 u90 90),Z1183,Z1183⟩,⟨Z2175,Z7497,Z2175,Z2175⟩,(R u57 Z3032 57)⟩,⟨⟨(R u1 Z402 1),(R (R Z4874 u12 12) u76 76),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1579,Z5816,Z1579,Z1579⟩,(R Z2342 u125 125),Z3415⟩,⟨⟨(R u7 Z713 7),(R (R Z4965 u78 78) u91 91),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1790 u36 36),(R Z6835 u88 88),(R Z1790 u36 36),(R Z1790 u36 36)⟩,(R u57 Z2516 57),Z3670⟩,⟨⟨Z924,(R (R Z5093 u84 84) u91 91),Z924,Z924⟩,⟨Z1973,Z7056,Z1973,Z1973⟩,(R u100 Z2706 100),Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3883,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z942,(R Z5112 u84 84),Z942,Z942⟩,⟨(R u7 Z1981 7),Z7073,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u119 (R u117 Z2758 117) 119)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z4762 u12 12) u76 76) u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1195,(R Z5383 u90 90),Z1195,Z1195⟩,⟨Z2186,(R Z7520 u88 88),Z2186,Z2186⟩,(R u121 Z3047 121)⟩,⟨⟨(R u65 Z424 65),(R (R Z4883 u12 12) u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1589,Z5840,Z1589,Z1589⟩,(R u126 Z2377 126),Z3425⟩,⟨⟨(R u7 Z722 7),(R Z4972 u78 78),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u100 Z1799 100),Z6849,(R u100 Z1799 100),(R u100 Z1799 100)⟩,(R u121 Z2541 121),Z3691⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4031 u12 12) u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z989,(R (R Z5193 u90 90) u91 91),Z989,Z989⟩,⟨Z2030,Z7146,Z2030,Z2030⟩,(R u119 (R u117 Z2855 117) 119)⟩,⟨⟨(R Z297 u78 78),(R (R (R Z4793 u12 12) u76 76) u90 90),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5425 u91 91),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2230,(R Z7594 u28 28),Z2230,Z2230⟩,(R Z3123 u128 128)⟩,⟨⟨(R (R (R Z489 u76 76) u78 78) u90 90),(R (R Z4911 u78 78) u84 84),(R (R (R Z489 u76 76) u78 78) u90 90),(R (R (R Z489 u76 76) u78 78) u90 90)⟩,⟨(R (R (R Z1658 u88 88) u94 94) u128 128),Z6718,(R (R (R Z1658 u88 88) u94 94) u128 128),(R (R (R Z1658 u88 88) u94 94) u128 128)⟩,Z2422,Z3491⟩,⟨⟨(R Z780 u12 12),(R Z5006 u78 78),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u100 Z1859 100),Z6892,(R u100 Z1859 100),(R u100 Z1859 100)⟩,Z2608,Z3737⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4232,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u30 Z1078 30),Z5293,(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R u100 Z2073 100),Z7294,(R u100 Z2073 100),(R u100 Z2073 100)⟩,(R u57 Z2939 57)⟩,⟨⟨(R u71 Z326 71),(R (R Z4816 u12 12) u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1490,Z5535,Z1490,Z1490⟩,⟨(R (R Z2264 u12 12) u36 36),(R Z7737 u28 28),(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,Z3321⟩,⟨⟨Z599,(R Z4930 u78 78),Z599,Z599⟩,⟨Z1720,(R Z6753 u88 88),Z1720,Z1720⟩,Z2449,Z3548⟩,⟨⟨(R u65 Z840 65),(R Z5039 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1902,Z6937,Z1902,Z1902⟩,Z2649,Z3782⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z4740 u12 12) u76 76) u78 78),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1135 7),(R Z5338 u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2128 121),Z7406,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u71 Z361 71),(R (R Z4861 u12 12) u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1553,Z5776,Z1553,Z1553⟩,(R (R Z2316 u46 46) u61 61),Z3375⟩,⟨⟨(R u30 Z655 30),(R (R Z4950 u78 78) u90 90),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R u100 Z1752 100),(R Z6807 u88 88),(R u100 Z1752 100),(R u100 Z1752 100)⟩,Z2487,Z3637⟩,⟨⟨Z882,(R Z5072 u84 84),Z882,Z882⟩,⟨Z1954,(R Z6995 u28 28),Z1954,Z1954⟩,Z2681,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z3974 u12 12) u76 76) u78 78),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z967 u84 84) u91 91),(R Z5162 u84 84),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R u7 Z1992 7),Z7089,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u126 (R u117 Z2803 117) 126)⟩,⟨⟨Z267,(R (R Z4774 u12 12) u76 76),Z267,Z267⟩,⟨Z1207,(R Z5392 u90 90),Z1207,Z1207⟩,⟨Z2194,(R (R Z7578 u28 28) u88 88),Z2194,Z2194⟩,Z3071⟩,⟨⟨(R u65 Z431 65),(R (R Z4888 u12 12) u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1601 u91 91),Z5854,(R Z1601 u91 91),(R Z1601 u91 91)⟩,(R u126 Z2388 126),Z3441⟩,⟨⟨(R u71 Z736 71),(R Z4977 u78 78),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u100 Z1847 100),Z6867,(R u100 Z1847 100),(R u100 Z1847 100)⟩,(R u121 (R u117 Z2551 117) 121),Z3710⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4059 u78 78) u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1028,(R Z5199 u90 90),Z1028,Z1028⟩,⟨(R Z2052 u36 36),Z7167,(R Z2052 u36 36),(R Z2052 u36 36)⟩,(R u119 (R u117 Z2864 117) 119)⟩,⟨⟨(R u7 Z306 7),(R (R (R Z4798 u12 12) u76 76) u90 90),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1365 u28 28),(R Z5475 u91 91),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2235,Z7616,Z2235,Z2235⟩,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩,⟨⟨Z509,(R (R Z4916 u78 78) u84 84),Z509,Z509⟩,⟨(R u1 Z1672 1),Z6725,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2427,Z3503⟩,⟨⟨Z804,(R Z5012 u78 78),Z804,Z804⟩,⟨(R u100 Z1863 100),Z6896,(R u100 Z1863 100),(R u100 Z1863 100)⟩,Z2613,Z3754⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4304 u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1088,(R (R Z5318 u90 90) u91 91),Z1088,Z1088⟩,⟨Z2080,(R Z7309 u88 88),Z2080,Z2080⟩,(R u57 Z2946 57)⟩,⟨⟨(R u71 Z333 71),(R (R Z4833 u12 12) u76 76),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5548,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u100 Z2270 100),(R Z7754 u28 28),(R u100 Z2270 100),(R u100 Z2270 100)⟩,Z3328⟩,⟨⟨Z621,(R Z4936 u78 78),Z621,Z621⟩,⟨(R Z1733 u36 36),Z6779,(R Z1733 u36 36),(R Z1733 u36 36)⟩,Z2453,Z3568⟩,⟨⟨(R u65 Z849 65),(R Z5046 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u117 Z1914 117),Z6951,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u119 Z2657 119),Z3789⟩⟩,⟨⟨⟨Z141,(R (R (R Z4744 u12 12) u76 76) u78 78),Z141,Z141⟩,⟨(R u7 Z1146 7),(R Z5346 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2151,Z7417,Z2151,Z2151⟩,(R u57 Z3019 57)⟩,⟨⟨(R u71 Z367 71),(R (R Z4866 u12 12) u76 76),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1558,Z5794,Z1558,Z1558⟩,Z2323,Z3384⟩,⟨⟨Z663,(R (R Z4955 u78 78) u91 91),Z663,Z663⟩,⟨Z1757,Z6814,Z1757,Z1757⟩,(R Z2501 u128 128),Z3645⟩,⟨⟨Z909,(R (R Z5080 u84 84) u90 90),Z909,Z909⟩,⟨Z1960,Z7007,Z1960,Z1960⟩,(R Z2691 u36 36),Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z3986 u12 12) u76 76) u90 90),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z973,(R Z5178 u84 84),Z973,Z973⟩,⟨(R u71 Z2012 71),Z7093,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u126 Z2812 126)⟩,⟨⟨Z271,(R (R (R (R Z4784 u12 12) u76 76) u90 90) u91 91),Z271,Z271⟩,⟨(R u57 Z1244 57),(R Z5402 u90 90),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2210,(R Z7585 u88 88),Z2210,Z2210⟩,(R (R (R Z3097 u28 28) u58 58) u64 64)⟩,⟨⟨Z450,(R (R Z4895 u12 12) u76 76),Z450,Z450⟩,⟨Z1606,Z5866,Z1606,Z1606⟩,Z2402,Z3447⟩,⟨⟨(R u71 Z745 71),(R Z4984 u78 78),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u100 Z1851 100),Z6884,(R u100 Z1851 100),(R u100 Z1851 100)⟩,(R (R Z2582 u54 54) u58 58),Z3719⟩⟩,⟨⟨⟨Z35,(R Z4100 u78 78),Z35,Z35⟩,⟨(R u117 Z1053 117),(R Z5203 u90 90),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u100 Z2057 100),(R Z7217 u28 28),(R u100 Z2057 100),(R u100 Z2057 100)⟩,Z2878⟩,⟨⟨(R u7 Z316 7),(R (R (R Z4803 u12 12) u76 76) u91 91),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R Z5487 u91 91),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91)⟩,⟨Z2239,Z7628,Z2239,Z2239⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R Z518 u12 12),(R (R Z4921 u78 78) u90 90),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u65 Z1694 65),Z6733,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2431,Z3512⟩,⟨⟨(R Z809 u76 76),(R Z5020 u78 78),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u100 Z1868 100),Z6903,(R u100 Z1868 100),(R u100 Z1868 100)⟩,(R Z2635 u55 55),Z3760⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4688,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1121,(R Z5327 u90 90),Z1121,Z1121⟩,⟨(R u121 Z2112 121),(R Z7322 u28 28),(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u121 Z2953 121)⟩,⟨⟨(R u7 Z337 7),(R (R Z4852 u12 12) u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u62 (R u30 Z1509 30) 62),Z5566,(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R u100 Z2276 100),Z7812,(R u100 Z2276 100),(R u100 Z2276 100)⟩,Z3351⟩,⟨⟨Z641,(R (R Z4941 u78 78) u90 90),Z641,Z641⟩,⟨(R Z1738 u36 36),Z6793,(R Z1738 u36 36),(R Z1738 u36 36)⟩,Z2463,Z3577⟩,⟨⟨(R u65 Z856 65),(R Z5055 u78 78),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1928,(R Z6960 u88 88),Z1928,Z1928⟩,Z2667,Z3823⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),(R (R (R Z4749 u12 12) u76 76) u78 78),(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨(R u71 Z1172 71),(R Z5351 u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z7490 u88 88),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,(R u57 Z3029 57)⟩,⟨⟨(R u1 Z389 1),(R (R Z4870 u12 12) u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1572,Z5804,Z1572,Z1572⟩,Z2332,Z3390⟩,⟨⟨Z705,(R (R Z4960 u78 78) u91 91),Z705,Z705⟩,⟨(R Z1787 u36 36),(R (R Z6829 u28 28) u88 88),(R Z1787 u36 36),(R Z1787 u36 36)⟩,Z2507,Z3661⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5086 u84 84) u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1968,Z7050,Z1968,Z1968⟩,(R u100 Z2700 100),Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3998 u12 12) u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z980,(R Z5184 u84 84),Z980,Z980⟩,⟨(R u119 (R u71 Z2019 71) 119),Z7105,(R u119 (R u71 Z2019 71) 119),(R u119 (R u71 Z2019 71) 119)⟩,(R u126 Z2818 126)⟩,⟨⟨Z292,(R (R (R Z4789 u12 12) u76 76) u90 90),Z292,Z292⟩,⟨(R u121 Z1279 121),(R Z5409 u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2222,(R Z7590 u28 28),Z2222,Z2222⟩,(R Z3118 u128 128)⟩,⟨⟨(R Z464 u12 12),(R (R Z4904 u78 78) u84 84),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R (R Z1653 u88 88) u94 94),Z6713,(R (R Z1653 u88 88) u94 94),(R (R Z1653 u88 88) u94 94)⟩,Z2408,Z3471⟩,⟨⟨(R u71 Z751 71),(R Z4989 u78 78),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u100 Z1855 100),Z6888,(R u100 Z1855 100),(R u100 Z1855 100)⟩,Z2596,Z3727⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4132 u84 84) u91 91),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u117 Z1067 117),Z5268,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u100 Z2068 100),Z7283,(R u100 Z2068 100),(R u100 Z2068 100)⟩,(R (R Z2904 u54 54) u64 64)⟩,⟨⟨(R u71 Z321 71),(R (R (R Z4808 u12 12) u76 76) u91 91),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1461,(R Z5502 u91 91),Z1461,Z1461⟩,⟨Z2243,(R Z7703 u88 88),Z2243,Z2243⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨(R Z541 u76 76),(R Z4926 u78 78),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u65 Z1701 65),Z6745,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2440,Z3524⟩,⟨⟨(R u1 Z817 1),(R Z5029 u78 78),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1873,Z6923,Z1873,Z1873⟩,(R u119 Z2644 119),Z3775⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z4734 u12 12) u76 76) u78 78),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1127 u94 94),(R Z5333 u90 90),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u121 Z2121 121),(R Z7358 u28 28),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u7 Z341 7),(R (R Z4857 u12 12) u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u62 (R u30 Z1516 30) 62),Z5755,(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R u100 Z2285 100),Z7844,(R u100 Z2285 100),(R u100 Z2285 100)⟩,Z3357⟩,⟨⟨(R Z649 u78 78),(R (R Z4945 u78 78) u90 90),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1744,Z6799,Z1744,Z1744⟩,(R (R Z2480 u46 46) u64 64),Z3613⟩,⟨⟨Z873,(R Z5066 u84 84),Z873,Z873⟩,⟨(R (R Z1950 u46 46) u54 54),Z6973,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,Z2673,Z3829⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R (R Z4753 u12 12) u76 76) u84 84) u91 91),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1184,(R Z5377 u90 90),Z1184,Z1184⟩,⟨Z2177,Z7499,Z2177,Z2177⟩,(R u57 Z3033 57)⟩,⟨⟨(R u65 Z415 65),(R (R Z4875 u12 12) u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1581,Z5817,Z1581,Z1581⟩,(R Z2344 u125 125),Z3417⟩,⟨⟨(R u7 Z714 7),(R Z4966 u78 78),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u100 Z1792 100),(R Z6836 u88 88),(R u100 Z1792 100),(R u100 Z1792 100)⟩,(R u57 Z2521 57),Z3672⟩,⟨⟨Z926,(R (R Z5096 u84 84) u91 91),Z926,Z926⟩,⟨Z1974,Z7059,Z1974,Z1974⟩,(R u100 Z2709 100),Z3875⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28169 ok28169)
